# TSPTW (Travelling Salesperson Problem with Time Windows)

## What problem is this model solving?
This MiniZinc model solves a **routing and scheduling** problem called the **Travelling Salesperson Problem with Time Windows (TSPTW)**.

- A vehicle starts at a **depot** (location `1`),
- must visit every location exactly once,
- and return to the depot,
- while respecting the model’s time-window constraints. For non-depot locations, departure after waiting must not exceed `late[l]`; the depot departure is fixed to zero.

If the vehicle arrives too early, it can wait. If it would leave after `late[l]`, the route is invalid.

---

## Inputs (data)
The model expects:

- `numLocations`: number of locations (including the depot),
- `early[l]`: earliest allowed departure after waiting at non-depot location `l`,
- `late[l]`: latest allowed departure; at the depot this bounds its fixed departure of zero, not return arrival,
- `duration[i,j]`: travel-time matrix; the model indexes it as `duration[l,pred[l]]` for the leg from `pred[l]` to `l`.

The depot is fixed as:

- `depot = 1`

---

## Decision variables (what the solver chooses)

- `pred[l]`: predecessor of location `l` in the tour (which location is visited right before `l`).
- `arrival[l]`: arrival time at location `l`.

Derived expressions/variables:

- `durToPred[l] = duration[l, pred[l]]` (travel time from predecessor to `l`, as encoded in this model),
- `departure[l] = max(arrival[l], early[l])` for non-depot nodes (you cannot depart before service can start),
- `departurePred[l] = departure[pred[l]]`.

---

## Core constraints

1. **Time propagation**
   - For each location `l`:  
     `arrival[l] = departure[pred[l]] + durToPred[l]`

2. **Single Hamiltonian circuit**
   - `circuit(pred)` forces one cycle through all locations (visit each exactly once, then return).

3. **Time window feasibility**
   - `departure[l] <= late[l]` for all locations. The depot departure is fixed to zero, so `late[depot]` does not directly bound the return time; all arrivals are only bounded by `max(late)`. In every supplied instance `late[depot] = max(late)` (and `early[depot] = 0`), so the `arrival` domain does enforce return to the depot by `late[depot]`, as in the standard TSPTW.

Together, these ensure a valid tour with feasible timing.

---

## Objective
The model minimizes:

- `objective = arrival[depot]`

So it tries to minimize the time when the tour gets back to the depot (equivalently, route completion time in this formulation).

---

## Notes on uncertainty and interpretation
- The model is deterministic: all travel times and time windows are fixed input values.
- Real-world uncertainty (traffic, delays, stochastic service times) is **not modeled**.
- `durToPred[l]` is written as `duration[l, pred[l]]`; many TSP formulations use `duration[pred[l], l]`. The `duration` matrix is symmetric in every supplied instance, so the orientation makes no difference for the benchmark data. It would matter for asymmetric data. The matrices do not satisfy the triangle inequality, which does not affect this model.

---

## References and provenance
- Problem family: **Travelling Salesperson Problem with Time Windows (TSPTW)**.
- Model file: `tsptw.mzn` in this folder.
- Header attribution in model: Copyright 2025 Frej Knutar Lewander (MIT-style license text included in-file).
- MiniZinc global used: `circuit` from `globals.mzn`.
