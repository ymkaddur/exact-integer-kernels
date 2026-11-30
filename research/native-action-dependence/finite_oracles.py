"""Exact finite controls for paid observations and deterministic word separation."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path


def nonempty_subsets(values):
    return tuple(s for k in range(1, len(values) + 1) for s in combinations(values, k))


def common_success(masks, worlds):
    common = 7
    for w in worlds:
        common &= masks[w]
    return common


def incompatible_hyperedges(masks):
    critical = []
    for members in nonempty_subsets(tuple(range(len(masks)))):
        if not common_success(masks, members) and not any(set(e).issubset(members) for e in critical):
            critical.append(members)
    return tuple(critical)


def edge_cut(pages, edge):
    return any(len({page[w] for w in edge}) > 1 for page in pages)


def assignment_oracle(masks, pages):
    observations = list(zip(*pages, strict=True)) if pages else [()] * len(masks)
    distinct = sorted(set(observations))
    for assignment in product(range(3), repeat=len(distinct)):
        output = dict(zip(distinct, assignment, strict=True))
        if all(masks[w] & (1 << output[s]) for w, s in enumerate(observations)):
            return True
    return False


def optimum(masks, pages, prices):
    requested = tuple(range(len(pages)))
    worlds = tuple(range(len(masks)))
    static = min((sum(prices[i] for i in subset)
                  for subset in ((), *nonempty_subsets(requested))
                  if assignment_oracle(masks, [pages[i] for i in subset])), default=None)

    @lru_cache(maxsize=None)
    def adaptive(unresolved, remaining):
        if common_success(masks, unresolved):
            return 0
        candidates = []
        for i in remaining:
            page = pages[i]
            values = set(page[w] for w in unresolved)
            if len(values) <= 1:
                continue
            rest = tuple(j for j in remaining if j != i)
            parts = [tuple(w for w in unresolved if page[w] == value) for value in values]
            costs = [adaptive(part, rest) for part in parts]
            if all(cost is not None for cost in costs):
                candidates.append(prices[i] + max(costs))
        return min(candidates, default=None)

    return static, adaptive(worlds, requested)


def finite_coverage():
    checks = Counter()
    for masks in product(range(8), repeat=3):
        critical = incompatible_hyperedges(masks)
        for bits in product(range(2), repeat=6):
            pages = (bits[:3], bits[3:])
            claimed = all(edge_cut(pages, edge) for edge in critical)
            assert claimed == assignment_oracle(masks, pages), (masks, pages, critical)
            static, adaptive = optimum(masks, pages, (2, 5))
            assert (static is not None) == claimed and (adaptive is not None) == claimed
            if claimed:
                assert adaptive <= static
            checks["systems"] += 1
            checks["fixed_pages_feasible"] += int(claimed)
    triple = (6, 5, 3)
    assert incompatible_hyperedges(triple) == ((0, 1, 2),)
    assert not assignment_oracle(triple, [])
    assert assignment_oracle(triple, [(0, 1, 0)])

    # First test separates two pairs. Its result tells which remaining page to buy.
    masks = (1, 2, 4, 1)
    pages = ((0, 0, 1, 1), (0, 1, 0, 0), (0, 0, 0, 1))
    assert optimum(masks, pages, (1, 2, 2)) == (5, 3)
    return {**checks, "triple_pairwise_compatible": {"masks": triple, "entire_fiber_passes": False},
            "adaptive_example": {"masks": masks, "pages": pages, "prices": (1, 2, 2),
                                 "static_worst_case": 5, "adaptive_worst_case": 3}}


def dfa_universe(n, max_states):
    words = range(2**n)
    pending = set(combinations(words, 2))
    accepted = {}
    tables = Counter()
    for states in range(1, max_states + 1):
        for table in product(range(states), repeat=2 * states):
            tables[states] += 1
            reach = [0]
            for _ in range(n):
                reach = [table[2 * src + bit] for src in reach for bit in (0, 1)]
            separated = [pair for pair in pending if reach[pair[0]] != reach[pair[1]]]
            for pair in separated:
                accepted[pair] = (states, table, reach[pair[0]], reach[pair[1]])
            pending.difference_update(separated)
            if not pending:
                break
        if not pending:
            break
    return accepted, pending, dict(tables)


def follow(table, word):
    state = 0
    for char in word:
        state = table[state, int(char)]
    return state


def dfa_oracle(left, right, max_states):
    for states in range(1, max_states + 1):
        keys = tuple(product(range(states), range(2)))
        for dest in product(range(states), repeat=len(keys)):
            delta = dict(zip(keys, dest, strict=True))
            if follow(delta, left) != follow(delta, right):
                return states
    return None


def word_experiment():
    original = "https://erikdemaine.org/papers/WordSep_DFCS2011/"
    rows = []
    for n in range(1, 7):
        witnesses, unresolved, checked = dfa_universe(n, 4)
        histogram = Counter(x[0] for x in witnesses.values())
        assert len(witnesses) + len(unresolved) == (2**n) * (2**n - 1) // 2
        for (u, v), (states, table, a, b) in witnesses.items():
            left, right = f"{u:0{n}b}", f"{v:0{n}b}"
            delta = {(s, bit): table[2 * s + bit] for s in range(states) for bit in range(2)}
            assert a != b and follow(delta, left) == a and follow(delta, right) == b
            if n <= 3:
                assert dfa_oracle(left, right, 4) == states
        hardest = [(u, v) for (u, v), data in sorted(witnesses.items()) if data[0] == max(histogram)]
        examples = []
        for u, v in hardest[:3]:
            states, table, a, b = witnesses[u, v]
            left, right = f"{u:0{n}b}", f"{v:0{n}b}"
            if n > 3:
                assert dfa_oracle(left, right, 4) == states
            examples.append({"words": [left, right], "states": states, "transition_flat": table,
                             "accept_state": a, "reject_state": b})
        rows.append({"length": n, "minimum_state_histogram": dict(histogram), "tables_examined": checked,
                     "unresolved_above_4": sorted(unresolved), "hard_examples_verified": examples})
    return {"source": original, "hypothesis": "Equal-length binary words; complete deterministic tables; start state 0",
            "remaining": "No asymptotic improvement or validation on model histories is inferred.", "rows": rows}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    assert not a.out.exists()
    d = {"paid_observation": finite_coverage(), "separating_words": word_experiment()}
    with a.out.open("x", encoding="utf-8") as file:
        json.dump(d, file, indent=2)
    print(d["paid_observation"], [(x["length"], x["minimum_state_histogram"]) for x in d["separating_words"]["rows"]])


if __name__ == "__main__":
    main()
