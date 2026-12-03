# Roster (MiniZinc) — Beginner-Friendly Explanation

## What problem is this model solving?

This model builds a **staff roster over several weeks**.  
Each day needs a required number of workers on each shift type, and a flattened multiweek roster is subject to work/rest rules through an auxiliary array.

The shift codes are:

- `1 = Rest`
- `2 = Morning`
- `3 = Day`
- `4 = Evening`
- `5 = Joker` (an extra shift category used in demand matching)

The goal is to satisfy all hard rules and make the schedule as “good” as possible under two soft penalties.

## Inputs

- `weeks`: number of weeks to schedule.
- `reqt[shift, day]`: required count for each shift type (`1..5`) on each weekday (`1..7`).
- `minobj`: lower bound used for the objective variable domain.

Derived value:

- `flatsize = 7 * weeks` (total number of day-slots in one worker line across all weeks).

## Decision variables

- `roster[week, day] in 1..5`: assigned shift code for each week/day position.
- `flatroster[1..flatsize]`: same assignments as `roster`, but flattened to one dimension.
- `longflatroster[1..flatsize+6]`: `flatroster` followed by its first six days again, so that windows wrapping around the end of the cyclic roster can be checked without modular indexing.
- Penalty counters:
  - `evemorn`: number of Evening shifts immediately followed by a Morning shift, using `flatroster[d]` and `longflatroster[d+1]`.
  - `isolated`: number of isolated Rest days, using `flatroster[d]` and its two neighbours in `longflatroster`.
- `objective = evemorn + isolated`.

## Hard constraints (must always hold)

1. **Linking arrays**: `roster` and `flatroster` represent exactly the same assignments.
2. **Demand satisfaction**: for each day and shift type, the number of workers assigned that shift equals `reqt`.
3. **At least one rest in any 7-day window**: avoids long continuous work stretches.
4. **No 4 rests in any 4-day window** (implemented via `at_most(3, ..., Rest)`): limits excessive consecutive rest.
5. **Wrap-around link**: `longflatroster` equals `flatroster` followed by its first six days, so the window rules apply cyclically to the displayed roster. The first part of this link was missing from the model as run in the MiniZinc Challenge. That left most of `longflatroster` unconstrained, so the rest rules and penalties did not apply to the displayed roster. The fix from commit `f4f34f3f` (January 2016) has been restored. On `chicroster_dataset_2` and `_5`, CP-SAT proves the same optimal objectives as before (0 and 6), and the rosters now satisfy both rest rules.

## Soft constraints and objective

The model computes two penalties over the cyclic roster:

- **Evening followed by Morning** (`evemorn`): each occurrence adds 1.
- **Isolated Rest day** (`isolated`): a Rest day whose neighbors are both non-Rest adds 1.

It then **minimizes**:

`objective = evemorn + isolated`

So the solver looks for feasible rosters with the smallest total penalty.

## Output

The model prints:

- the roster matrix,
- `evemorn`,
- `isolated`,
- `objective`,
- and a simple week/day formatted view.

## Notes on uncertainty / interpretation

- The role of `Joker` is not explicitly described beyond being a fifth shift category used in requirements.
- Comments include a heading “No sequence of three Rest days,” but the implemented rule is `at_most(3)` over a 4-day window, which forbids **four** Rest days in that window (not three).
- `minobj` is declared as input and used only as a lower bound for `objective`; expected values/rationale depend on the accompanying data file.

## Identifiable references

- In-file comments indicate this is an example solution for **FIT3022 Assignment 1** (dated 6 May 2008).
- In-file note mentions a **2009 MiniZinc Challenge** formulation in `roster_model.old`.
- Uses global predicates from MiniZinc’s `globals.mzn` (`exactly`, `at_least`, `at_most`).
