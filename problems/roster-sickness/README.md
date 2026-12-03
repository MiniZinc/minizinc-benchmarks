# Roster Re-Planning with Sickness (MiniZinc, Beginner-Friendly)

## What problem does this model solve?

This model repairs an employee roster after disruptions (for example, sickness-related absences) while trying to keep service coverage high and workload fair.

You start from an existing plan `is_assigned[e,s]` (employee `e` originally on shift `s`) and decide a new plan `assigned[e,s]`.

In plain terms, the model tries to:

- keep all existing assignments, including those that would otherwise violate expertise or overlap rules,
- avoid illegal assignments (wrong expertise or time overlap),
- fill as many shifts as possible,
- and keep each employee close to their contract hours.

## Main data (inputs)

- `n_shifts`, `n_employees`, `n_expertises`: problem sizes.
- `contract[e]`: contracted work time for employee `e`.
- `employee_expertises[e]`: skills/expertises employee `e` has.
- `req_expertise[s]`: expertise required by shift `s`.
- `start_time[s]`, `stop_time[s]`: shift time window.
- `is_assigned[e,s]`: original roster assignment matrix.

The model also checks that shift start times are sorted.

## Decision variables

- `assigned[e,s]` (bool): whether employee `e` is assigned to shift `s` in the repaired roster.
- `contract_diff[e]`: worked time minus contracted time for employee `e`.
- `number_assigned_shifts`: total number of filled shifts.
- `summed_abs_contract_diff`: total absolute contract deviation across employees.

## Core constraints (how feasibility is enforced)

- **Keep existing assignments:** if `is_assigned[e,s]` is true, then `assigned[e,s]` must also be true.
- **At most one employee per shift:** no double staffing of a single shift.
- **Overlap handling:** pairwise non-overlap applies only when neither assignment was pre-existing. A separate hard constraint limits the number of assignments overlapping each shift to the larger of one and the number of pre-existing assignments in that set; this can also forbid two mutually non-overlapping shifts that both overlap a third shift. According to the file header, this constraint was originally marked as redundant and was made hard by the MiniZinc Challenge organisers, but it is not implied by the pairwise rule. It changes results on every supplied instance: with CP-SAT, the proven optimal number of assigned shifts is 67/280/218/246/265 (`small-4`, `large-2`, `large-2-2`, `large-4`, `large-4-2`), compared with 70/284/225/254/268 when it is replaced by a pairwise rule forbidding overlapping assignments unless both were pre-assigned.
- **Skill matching:** newly assigned shifts require the employee to have the required expertise; pre-existing assignments are exempt.
- **Respect incumbent ownership logic:** if a shift is already assigned to someone else in the original plan, other employees are blocked from taking it.

## Objective

Yes, this model has an objective. It maximizes:

`objective = W * number_assigned_shifts - summed_abs_contract_diff`

where `W = 1 + max(max(contract), max(shift duration))`. This is the exact weighted score; the model comment calls it lexicographic, but the formula alone does not establish that every solution with more assignments has a higher score. On all five supplied instances, however, the weighted optimum (found with CP-SAT) has the maximum possible number of assigned shifts, so it coincides with the lexicographic optimum.

## Uncertainty and modeling assumptions

- The file name and context suggest sickness handling, but there is no explicit variable like `is_sick[e]`; sickness appears to be represented indirectly through the given input matrix `is_assigned` and reassignment restrictions.
- The model contains both a pairwise overlap rule and a stronger overlap-aggregation rule (see above).
- `time_units_per_hour` is provided but not directly used in this model file, so unit interpretation depends on the data convention.

## References (identifiable from repository)

- Model file: [bool-model-sickness.mzn](bool-model-sickness.mzn).
- Metadata indicates inclusion in **MiniZinc Challenge 2022** benchmark set: [metadata.json](metadata.json).
- Header comments mention modifications by **MiniZinc Challenge Organisers**.
