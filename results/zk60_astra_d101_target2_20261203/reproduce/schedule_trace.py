"""Reconstruct steady-wave cross-lane work from the candidate's native event stamps."""
from collections import defaultdict


def covered(intervals):
    right = 0.0
    total = 0.0
    for a, b in sorted(intervals):
        total += max(0.0, b - max(a, right))
        right = max(b, right)
    return total


def schedule_trace(events, release, slots):
    config, = [e for e in events if e["event"] == "config"]
    wave, = [e for e in events if e["event"] == "wave_end" and e["wave"] == "steady"]
    for record in (config, wave):
        assert record["d101_release_before_join"] == bool(release)
        assert record["d101_fork_slots"] == slots
        assert record["d101_turn_width"] == (2 if slots else 1)
        assert record["slots"] == 2 and record["workers"] == 6
    assert config["blocks"] == 32 and config["tokens"] == 128
    assert config["coins"] == "os" and config["hl_gpu"] == "1"
    assert config["warm_per_slot"] == 1 and config["measured_per_slot"] == 3

    stamps = defaultdict(dict)
    names = {"fork_turn_begin", "fork_turn_end", "prove_end"}
    for e in events:
        if e["wave"] == "steady" and e["event"] in names:
            request = stamps[e["request"], e["slot"]]
            assert e["event"] not in request
            request[e["event"]] = e["host_s"]
    assert len(stamps) == 6 and all(stamp.keys() == names for stamp in stamps.values())
    phase2 = {}
    released_joins = {}
    for key, record in stamps.items():
        enter, leave, done = (record[k] for k in ("fork_turn_begin", "fork_turn_end", "prove_end"))
        assert enter < leave
        if release:
            assert leave < done
            phase2[key] = (enter, leave)
            released_joins[key] = (leave, done)
        else:
            assert done <= leave
            phase2[key] = (enter, leave)

    # With early release off, the single exclusive turn covers both forks and join.
    # No released join can then overlap a turn on the other lane.
    intersections = []
    for (joining, slot), (a, b) in released_joins.items():
        for (forking, other), (c, d) in phase2.items():
            start, end = max(a, c), min(b, d)
            if slot != other and start < end:
                intersections.append(dict(join_request=joining, fork_request=forking,
                                          start=start, end=end, seconds=end-start))
    concurrent_turns = []
    for (req, slot), (a, b) in phase2.items():
        for (req2, other), (c, d) in phase2.items():
            if req < req2 and slot != other and max(a,c) < min(b,d):
                concurrent_turns.append((max(a,c), min(b,d)))
    stats = {k.removeprefix("d101_slot_"): v for k,v in wave.items() if k.startswith("d101_slot_")}
    if slots:
        assert 0 < stats["peak_active"] <= slots and 1 <= stats["peak_lanes"] <= 2
        assert stats["acquisitions"] >= 6*32
    else:
        assert not concurrent_turns
        assert all(value == 0 for value in stats.values())
    return dict(release_before_join=bool(release), slots=slots, slot_activity=stats,
                join_overlaps=intersections,
                released_join_other_lane_fork_wall_seconds=covered((r["start"],r["end"]) for r in intersections),
                cross_lane_prover_turn_wall_seconds=covered(concurrent_turns))
