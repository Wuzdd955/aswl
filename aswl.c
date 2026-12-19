/* ASWL for SSDsim.
 * When compiling this file separately, remove the wear_policy.h include from
 * flash.c to avoid duplicate definitions of wl_configure and wl_schedule.
 */
#include "ASWL/flash.h"
#include "ASWL/ssd.h"
#include <math.h>
#include <limits.h>

int wl_configure(struct ssd_info *s)
{
    const double limit = s->parameter->ers_limit;
    if (limit <= 1)
        return 0;
    s->wl_rate = log2(limit) / (2.0 * (limit - 1.0));
    return 1;
}

/* 1. Check host activity and compute the exponential threshold. SSDsim sets beta. */
static int wl_idle(struct ssd_info *s)
{
    if (s->request_queue || s->subs_w_head || s->gc_request)
        return 0;
    for (unsigned c = 0; c < s->parameter->channel_number; ++c)
    {
        struct channel_info *ch = &s->channel_head[c];
        if (ch->subs_r_head || ch->subs_w_head || ch->gc_command)
            return 0;
        /* Parallel maintenance alone does not make the host busy. */
        if (ch->wl_busy_until > s->current_time)
            continue;
        if (ch->next_state_predict_time > s->current_time)
            return 0;
        for (unsigned j = 0; j < s->parameter->chip_channel[c]; ++j)
            if (ch->chip_head[j].next_state_predict_time > s->current_time)
                return 0;
    }
    return 1;
}

static double wl_count_bound(const struct ssd_info *s)
{
    return fmin(s->parameter->ers_limit, exp(log(4.0) * s->block_erase_max * s->wl_rate));
}

static int wl_below(const struct ssd_info *s, int idle, unsigned wear)
{
    double lambda = (double)s->block_erase_max / s->parameter->ers_limit;
    if (lambda >= 1 || lambda <= 0.05 || lambda <= s->wl_beta ||
        wear >= s->block_erase_max)
        return 0;
    double required = idle ? wear * 95.0 / 100.0 : wear;
    return wl_count_bound(s) > required;
}

/* Find the target minimum erase count for this round. */
static unsigned wl_goal(const struct ssd_info *s, int idle)
{
    unsigned lo = s->block_erase_min, hi = s->block_erase_max;
    while (lo < hi)
    {
        unsigned mid = lo + (hi - lo) / 2;
        if (wl_below(s, idle, mid))
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}

struct wl_choice
{
    struct local loc;
    struct blk_info *blk;
    unsigned valid;
};

/* 2. Select a source with the global minimum erase count. Fill the open cold
 * block first, then choose the most worn eligible empty block. */
static struct wl_choice wl_pick_pass(struct ssd_info *s, const struct wl_choice *source,
                                     unsigned reserve, int local_only)
{
    struct blk_info *exclude = source ? source->blk : NULL;
    int destination = source != NULL;
    struct plane_info *local = NULL;
    if (source)
    {
        struct local a = source->loc;
        local = &s->channel_head[a.channel].chip_head[a.chip].die_head[a.die].plane_head[a.plane];
    }
    struct wl_choice fallback = {0};
    struct parameter_value *p = s->parameter;
    struct wl_choice best = {0};
    for (unsigned c = 0; c < p->channel_number; c++)
    {
        struct channel_info *channel = &s->channel_head[c];
        if (channel->wl_busy_until > s->current_time ||
            (channel->wl_hold && (!source || channel->wl_hold != (int)source->loc.channel + 1)))
            continue;
        for (unsigned j = 0; j < p->chip_channel[c]; j++)
            for (unsigned d = 0; d < p->die_chip; d++)
                for (unsigned m = 0; m < p->plane_die; m++)
                {
                    struct chip_info *cp = &s->channel_head[c].chip_head[j];
                    struct plane_info *pl = &cp->die_head[d].plane_head[m];
                    if (local_only && pl != local)
                        continue;
                    if (destination && (pl->free_page < 2 * p->page_block ||
                                        (pl != local && pl->free_page < reserve)))
                        continue;
                    struct blk_info *open = pl->cold_open;
                    if (open == exclude || (open && !open->free_page_num))
                        open = NULL;
                    if (destination && !open && pl != local &&
                        pl->free_page < (unsigned)ceil(p->gc_hard_threshold * p->block_plane * p->page_block) + p->page_block)
                        continue;
                    for (unsigned n = 0; n < p->block_plane; ++n)
                    {
                        struct blk_info *blk = &pl->blk_head[n];
                        if (blk->fast_erase || blk == exclude)
                            continue;
                        if (!destination && blk->erase_count != s->block_erase_min)
                            continue;
                        struct wl_choice x = {{c, j, d, m, n, 0, 0}, blk, 0};
                        if (destination)
                        {
                            if (!blk->free_page_num || blk->last_write_page + 1 >= (int)p->page_block)
                                continue;
                            if ((open ? blk != open : blk->free_page_num != p->page_block))
                                continue;
                            if (!best.blk || blk->erase_count > best.blk->erase_count)
                            {
                                if (blk->erase_count == s->block_erase_max)
                                    return x;
                                best = x;
                            }
                            continue;
                        }
                        if (blk->erase_count >= s->block_erase_max)
                            continue;
                        x.valid = p->page_block - blk->free_page_num - blk->invalid_page_num;
                        if (!blk->free_page_num && x.valid)
                        {
                            return x;
                        }
                        else if (!fallback.blk)
                        {
                            fallback = x;
                        }
                    }
                }
    }
    return destination ? best : fallback;
}

static struct wl_choice wl_pick(struct ssd_info *s, const struct wl_choice *source,
                                unsigned reserve)
{
    struct wl_choice pick = wl_pick_pass(s, source, reserve, source != NULL);
    if (source && !pick.blk)
        return wl_pick_pass(s, source, reserve, 0);
    return pick;
}

/* 3. Track channel occupancy, in-flight requests, and address mappings. */
static void wl_unlink_direct(struct plane_info *pl, unsigned block)
{
    struct direct_erase **link = &pl->erase_node;
    while (*link)
    {
        struct direct_erase *node = *link;
        if (node->block == block)
        {
            *link = node->next_node;
            free(node);
        }
        else
            link = &node->next_node;
    }
}

static int64_t wl_charge(struct ssd_info *s, struct local a, int64_t start, int64_t transfer, int64_t internal)
{
    struct channel_info *ch = &s->channel_head[a.channel];
    struct chip_info *cp = &ch->chip_head[a.chip];
    if (ch->next_state_predict_time > start)
        start = ch->next_state_predict_time;
    if (cp->next_state_predict_time > start)
        start = cp->next_state_predict_time;
    ch->current_state = CHANNEL_GC;
    ch->next_state = CHANNEL_IDLE;
    cp->current_state = transfer ? (internal ? CHIP_WRITE_BUSY : CHIP_READ_BUSY) : CHIP_ERASE_BUSY;
    cp->next_state = CHIP_IDLE;
    ch->current_time = cp->current_time = s->current_time;
    ch->next_state_predict_time = start + transfer;
    return cp->next_state_predict_time = ch->next_state_predict_time + internal;
}

static int wl_in_flight(struct ssd_info *s, unsigned c)
{
    struct channel_info *ch = &s->channel_head[c];
    if (ch->next_state_predict_time > s->current_time)
        return 1;
    for (unsigned j = 0; j < s->parameter->chip_channel[c]; j++)
        if (ch->chip_head[j].next_state_predict_time > s->current_time)
            return 1;
    for (struct sub_request *r = ch->subs_r_head; r; r = r->next_node)
        if (r->current_state != SR_WAIT)
            return 1;
    return 0;
}

static int wl_draining(struct ssd_info *s, int owner)
{
    for (unsigned c = 0; c < s->parameter->channel_number; c++)
        if (s->channel_head[c].wl_hold == owner && wl_in_flight(s, c))
            return 1;
    return 0;
}

static void wl_release(struct ssd_info *s, int owner, int64_t until)
{
    for (unsigned c = 0; c < s->parameter->channel_number; c++)
    {
        struct channel_info *ch = &s->channel_head[c];
        if (!ch->wl_hold || (owner && ch->wl_hold != owner))
            continue;
        ch->wl_hold = 0;
        if (!until)
            continue;
        ch->wl_busy_until = until;
        ch->current_state = CHANNEL_GC;
        ch->next_state = CHANNEL_IDLE;
        ch->next_state_predict_time = until;
    }
}

static void wl_remap_reads(struct ssd_info *s, struct local src)
{
    struct channel_info *ch = &s->channel_head[src.channel];
    struct sub_request **link = &ch->subs_r_head, *last = NULL;
    while (*link)
    {
        struct sub_request *r = *link;
        struct local *l = r->location;
        if (l->chip == src.chip && l->die == src.die && l->plane == src.plane &&
            l->block == src.block)
        {
            r->ppn = s->dram->map->map_entry[r->lpn].pn;
            free(l);
            r->location = find_location(s, r->ppn);
            struct channel_info *dst = &s->channel_head[r->location->channel];
            if (dst != ch)
            {
                *link = r->next_node;
                r->next_node = NULL;
                if (dst->subs_r_tail)
                    dst->subs_r_tail->next_node = r;
                else
                    dst->subs_r_head = r;
                dst->subs_r_tail = r;
                continue;
            }
        }
        last = r;
        link = &r->next_node;
    }
    ch->subs_r_tail = last;
}

/* 4. Plan the migration, copy valid pages, and erase the source block. */
static unsigned wl_plan(struct ssd_info *s, struct wl_choice src, struct wl_choice *plan)
{
    unsigned remaining = src.valid, used = 0;
    struct parameter_value *p = s->parameter;
    unsigned reserve = (unsigned)ceil(p->gc_hard_threshold * p->block_plane * p->page_block);
    /* A nonzero owner identifies this source and all its destinations. */
    int owner = src.loc.channel + 1;
    s->channel_head[src.loc.channel].wl_hold = owner;
    while (remaining)
    {
        struct wl_choice x = wl_pick(s, &src, reserve + remaining);
        if (!x.blk)
            break;
        struct local z = x.loc;
        struct channel_info *ch = &s->channel_head[z.channel];
        ch->wl_hold = owner;
        x.valid = x.blk->free_page_num < remaining ? x.blk->free_page_num : remaining;
        x.blk->free_page_num -= x.valid;
        ch->chip_head[z.chip].die_head[z.die].plane_head[z.plane].free_page -= x.valid;
        plan[used++] = x;
        remaining -= x.valid;
    }
    for (unsigned i = 0; i < used; i++)
    {
        struct local z = plan[i].loc;
        plan[i].blk->free_page_num += plan[i].valid;
        s->channel_head[z.channel].chip_head[z.chip].die_head[z.die].plane_head[z.plane].free_page += plan[i].valid;
    }
    if (remaining)
    {
        wl_release(s, owner, 0);
        return UINT_MAX;
    }
    return used;
}

enum wl_result
{
    WL_STARTED,
    WL_DRAINING,
    WL_NO_SPACE,
    WL_ERROR
};

static enum wl_result wl_migrate(struct ssd_info *s, struct wl_choice src)
{
    struct parameter_value *p = s->parameter;
    struct ac_time_characteristics *t = &p->time_characteristics;
    struct local a = src.loc;
    struct wl_choice dst = {0}, plan[p->page_block];
    unsigned leg = 0, legs = wl_plan(s, src, plan);
    if (legs == UINT_MAX)
        return WL_NO_SPACE;
    if (wl_draining(s, a.channel + 1))
        return WL_DRAINING;
    int64_t end = s->current_time;

    for (unsigned i = 0; i < p->page_block; i++)
    {
        struct page_info *old = &src.blk->page_head[i];
        if (!old->valid_state)
            continue;
        struct entry *map = &s->dram->map->map_entry[old->lpn];
        if (map->pn != find_ppn(s, a.channel, a.chip, a.die, a.plane, a.block, i))
            return WL_ERROR;
        if (!dst.blk || !dst.blk->free_page_num)
        {
            if (leg == legs)
                return WL_ERROR;
            dst = plan[leg++];
        }
        struct local z = dst.loc;
        unsigned ppn;
        if (write_page(s, z.channel, z.chip, z.die, z.plane, z.block, &ppn) != SUCCESS)
            return WL_ERROR;
        struct plane_info *target = &s->channel_head[z.channel].chip_head[z.chip].die_head[z.die].plane_head[z.plane];
        target->cold_open = dst.blk->free_page_num ? dst.blk : NULL;
        struct page_info *out = &dst.blk->page_head[dst.blk->last_write_page];
        out->valid_state = old->valid_state;
        out->free_state = old->free_state;
        out->lpn = old->lpn;
        map->pn = ppn;
        unsigned bytes = size(old->valid_state) * p->subpage_capacity;
        old->valid_state = old->free_state = 0;
        old->lpn = (unsigned)-1;
        src.blk->invalid_page_num++;
        if (i % 3 == 0)
            src.blk->invalid_lsb_num++;
        s->wl_page_move_count++;
        if (a.channel != z.channel || a.chip != z.chip || a.die != z.die || a.plane != z.plane)
            s->wl_remote_pages++;
        s->program_count++;
        s->channel_head[z.channel].program_count++;
        s->channel_head[z.channel].chip_head[z.chip].program_count++;
        end = wl_charge(s, a, end, 7LL * t->tWC + t->tR + bytes * t->tRC, 0);
        end = wl_charge(s, z, end, 7LL * t->tWC + bytes * t->tWC, t->tPROG);
    }
    if (erase_operation(s, a.channel, a.chip, a.die, a.plane, a.block) == SUCCESS)
    {
        struct plane_info *pl = &s->channel_head[a.channel].chip_head[a.chip].die_head[a.die].plane_head[a.plane];
        wl_unlink_direct(pl, a.block);
        s->wl_erase_count++;
        end = wl_charge(s, a, end, 0, t->tBERS);
        wl_remap_reads(s, a);
        wl_release(s, a.channel + 1, end);
        if (s->wl_until <= s->current_time || end < s->wl_until)
            s->wl_until = end;
        return WL_STARTED;
    }
    return WL_ERROR;
}

static int wl_ready(struct ssd_info *s)
{
    if (s->wl_until && s->current_time >= s->wl_until)
        return 1;
    int waiting = 0;
    for (unsigned c = 0; c < s->parameter->channel_number; c++)
    {
        if (s->channel_head[c].wl_hold != (int)c + 1)
            continue;
        if (!wl_draining(s, c + 1))
            return 1;
        waiting = 1;
    }
    return !waiting && !s->wl_until;
}

/* 5. Schedule parallel wear leveling across channels. */
void wl_schedule(struct ssd_info *s)
{
    if (!s->parameter->wear_leveling || s->block_erase_max >= s->parameter->ers_limit)
        return;
    if (s->wl_pending && !wl_ready(s))
        return;
    int idle = wl_idle(s);
    if (!s->wl_pending && s->wear_stats_valid && s->wear_stats_erase_count == s->erase_count &&
        s->wl_last_idle == idle)
        return;

    wl_release(s, 0, 0);
    s->wl_last_idle = idle;
    s->wear_stats_valid = 1;
    s->wear_stats_erase_count = s->erase_count;
    s->wl_pending = wl_below(s, idle, s->block_erase_min);
    if (!s->wl_pending)
        return;
    unsigned goal = wl_goal(s, idle);
    s->wl_until = 0;
    for (unsigned c = 0; c < s->parameter->channel_number; c++)
    {
        int64_t end = s->channel_head[c].wl_busy_until;
        if (end > s->current_time && (!s->wl_until || end < s->wl_until))
            s->wl_until = end;
    }
    int waiting = 0;
    while (s->block_erase_min < goal)
    {
        struct wl_choice src = wl_pick(s, NULL, 0);
        enum wl_result result = src.blk ? wl_migrate(s, src) : WL_NO_SPACE;
        if (result == WL_STARTED)
            continue;
        if (result == WL_DRAINING)
        {
            waiting = 1;
            continue;
        }
        if (result == WL_NO_SPACE && (waiting || s->wl_until > s->current_time))
            break;
        fprintf(stderr, "WL cannot safely progress at max/min %u/%u\n",
                s->block_erase_max, s->block_erase_min);
        exit(EXIT_FAILURE);
    }
    s->wl_pending = s->block_erase_min < goal;
    if (!s->wl_pending && waiting)
        wl_release(s, 0, 0);
    s->wear_stats_erase_count = s->erase_count;
}
