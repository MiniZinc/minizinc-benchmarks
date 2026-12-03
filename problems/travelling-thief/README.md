# Travelling Thief Problem (MiniZinc model overview)

## What problem is this model solving?
This model encodes the **Travelling Thief Problem (TTP)**, a combination of:
- a tour-planning problem (visit cities and return home), and
- a knapsack-packing problem (choose items to carry).

You start in city 1, must visit every city exactly once (and then return to city 1), and can pick items from cities. Items increase profit, but also increase carried weight, which slows travel speed and increases rental cost over time.

So the model balances two competing goals:
- pick valuable items, and
- avoid carrying so much weight that travel becomes too slow/expensive.

---

## Inputs (data)
The model expects:
- `CITY`, `ITEM`: sets of cities and items.
- `knapsack_capacity`: maximum total carried weight.
- `min_speed`, `max_speed`: speed range.
- `renting_ratio`: cost factor applied to travel time.
- `distances[CITY, CITY]`: pairwise city distances.
- `items[ITEM]`: each item has `profit`, `weight`, and assigned `city`.

It computes `itemsPerCity` and asserts that the total number of items is divisible by the number of non-start cities. It does not directly assert equal counts at each city; the array construction assumes the corresponding data layout. In every supplied instance, city 1 has no items and each other city has exactly `itemsPerCity` items.

---

## Decision variables
The main decisions are:
- `chosen[i]` (boolean): whether item `i` is taken.
- `order[t]` (city at position `t`): visiting order of cities.

Additional derived decision variables track the dynamic effect of packing:
- `weight[t]`: cumulative knapsack weight when leaving city at time `t`.
- `velocity[t]`: speed at time `t`, decreasing with `weight[t]`.
- `time[c]`: inverse mapping from city to its visit time.

---

## Core constraints
Key rules in the model:
- `order` is all-different: each city appears once in the tour sequence.
- `order[1] = City(1)`: tour starts at city 1.
- Total selected item weight must not exceed `knapsack_capacity`.
- `weight[1] = 0` and later weights accumulate picked items from visited cities.
- A dominance rule removes clearly inferior choices: if item `i` is heavier and no more profitable than item `j`, then selecting `i` under certain route-order conditions implies selecting `j`.

---

## Objective
The model maximizes:

`objective = 100 * profit - rental`

where:
- `profit` is total profit of selected items,
- `rental` is renting cost proportional to travel time, and
- travel time depends on city distances and speed (`distance / velocity`) at each leg.

Interpretation: prefer item sets and tours that give high value but keep weighted travel-time cost low.

---

## Notes and uncertainty
- This README explains the optimization model, not solver-specific search behavior.
- The model uses integer arithmetic (including division), so rental/time is discretized.
- `nu = (max_speed - min_speed) div knapsack_capacity` assumes positive capacity and may flatten speed changes for some parameter scales. In four of the five supplied instances `nu = 0`, so velocity is always `max_speed` and carried weight does not affect rental. Only `n20_k20_c1000_l1000_u2000_r46` has `nu = 1`.
- The city-item mapping includes a placeholder for city 1; this appears consistent with the comment that city 1 has no items, but exact behavior depends on data consistency.
- The dominance constraint is justified by an exchange argument: swapping dominated item `i` for `j`, picked no earlier, never increases carried weight, so it keeps capacity and does not reduce the objective. Items with identical weight and profit in the same city would dominate each other, and the rule would then force both or neither; no supplied instance has such duplicates, and no two distinct cities are at distance 0. Removing the constraint gave the same proven optimum on three supplied instances (cp-sat; empirical evidence, not a proof). Its practical pruning effect depends on route timing and instance structure.

---

## Reference
- TTP context cited in the model comments: https://sites.google.com/view/ttp-gecco2023/home
