# Tower Assignment and Power Planning (MiniZinc)

This model describes a **mobile network planning** problem: decide which tower each handset connects to, and how much transmission power each tower uses, so that users meet the modeled signal threshold and as many as possible connect to towers that are not overloaded. Capacity overload is penalized in the objective, not forbidden.

## Problem in plain language

You are given:

- A set of towers and a set of handsets.
- The distance from each handset to each tower.
- A demand value for each handset (how much load it creates).
- A capacity for each tower (how much load it can serve).
- A minimum required signal strength.

The model chooses:

- Each handset connects to a tower attaining the maximum modeled signal strength; this is derived from the chosen powers.
- A power level for each tower.

The goal is to make as many handset connections “good” as possible, where a connection is considered good when its chosen tower is not overloaded.

## Key decision variables

- `power[t]`: transmission power level of tower `t` (bounded integer level).
- `tower[h]`: a tower attaining the maximum modeled signal for handset `h`, derived using `arg_max`.
- `overloaded[t]`: true if assigned handset demand at tower `t` exceeds `capacity[t]`.
- `connection_quality[h]`: 1 if handset `h` is connected to a non-overloaded tower, else 0.

## How signal is modeled

Signal loss is distance-based: attenuation is proportional to $1 / d^2$ (inverse-square style decay), scaled and rounded to integers for CP solving.

- `effective_power[p]` gives a nonlinear mapping from power level to emitted power.
- `signal_strength(t,h)` multiplies effective power at tower `t` by attenuation for handset `h`.
- For each tower/handset pair, a helper function computes the **minimum power level** needed to meet the minimum signal threshold.

Each handset is assigned to a maximum-signal tower and its power must reach the pair-specific threshold, which is computed from unrounded attenuation. Signal-strength comparisons use rounded attenuation.

## Constraints (high level)

- **Minimum signal constraint:** the chosen tower for each handset must satisfy the required minimum signal strength.
- **Capacity/overload logic:** overload is detected when total assigned demand at a tower exceeds capacity.
- **Assignment quality:** each handset gets quality 1 if its selected tower is not overloaded.

## Objective

The model maximizes:

- `objective = sum(connection_quality)`

So it tries to maximize the number of handsets connected through non-overloaded towers while still meeting signal requirements.

## Notes and uncertainty

- This explanation is based on the model structure in `tower.mzn` only; no external problem statement was found in this folder.
- `power` is declared over `0..maxpower`, but `effective_power` is indexed `1..10`. Because `signal_strength(t,h)` is evaluated for every tower when `tower` is defined, the out-of-range index removes 0: the compiled FlatZinc gives every `power[t]` the domain `1..10`. Level 1 has `effective_power = 0`, so in effect it switches the tower off.
- `tower[h]` uses the standard-library `arg_max` over variable signal strengths, which returns the least tower index on ties. For example, if every tower gives a handset zero signal, the handset is assigned to the first tower.
- The custom par `arg_max` over Booleans returns the first `true` index. `min_transmit_power` therefore returns the smallest power level that meets `min_signal_strength`, or 11 (unreachable, so the tower cannot serve that handset) if no level does. In all 15 supplied instances `min_signal_strength = 5`, all distances are positive, and every handset can be served by at least one tower at some power level.
- Some implementation details (e.g., scaling/rounding choices and nonlinear power curve) may represent modeling trade-offs rather than physical radio realism.

## References identifiable from the model

- MiniZinc global library include: `globals.mzn`
- MiniZinc cardinality include: `global_cardinality_low_up.mzn`
- The domain idea appears related to wireless tower assignment with power control and capacity constraints.