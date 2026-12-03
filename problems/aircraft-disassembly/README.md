# Aircraft Disassembly Scheduling

## Problem Description

When an aircraft reaches the end of its service life, it must be carefully dismantled so that parts can be recycled, reused, or safely disposed of. This process — called **aircraft disassembly** — involves many individual tasks, each requiring specialist workers with the right skills, performed in the right order, and completed as quickly and cheaply as possible.

This model schedules the disassembly of an aircraft by deciding:

- **When** each task should start, and
- **Which workers** should be assigned to each task.

The goal is to minimise a combined cost that combines the latest task start time with total labour cost.

This model is inspired by a CP Optimizer model for Aircraft Disassembly Scheduling and the Multi-Skill Project Scheduling Problem (MSPSP) literature. See the references section below.

---

## Parameters (Input Data)

| Parameter                                                               | Description                                                      |
| ----------------------------------------------------------------------- | ---------------------------------------------------------------- |
| `nActs`                                                                 | Number of disassembly tasks/activities                           |
| `nResources`                                                            | Number of available workers                                      |
| `nSkills`                                                               | Number of distinct skill types                                   |
| `nPrecs`                                                                | Number of precedence relationships between tasks                 |
| `maxt`                                                                  | Maximum task start time (task end times are not directly bounded by this parameter)       |
| `dur[a]`                                                                | Duration of task `a`                                             |
| `sreq[a,s]`                                                             | How many workers with skill `s` are needed for task `a`          |
| `mastery[r,s]`                                                          | Whether worker `r` has mastered skill `s`                        |
| `resource_cost[r]`                                                      | Cost per time unit of employing worker `r`                       |
| `pred[p]`, `succ[p]`                                                    | Predecessor and successor tasks for precedence `p`               |
| `loc[a]`                                                                | The physical location on the aircraft where task `a` takes place |
| `loc_cap[l]`                                                            | Maximum number of workers allowed at location `l` simultaneously |
| `occupancy[a]`                                                          | Number of worker-slots task `a` occupies at its location         |
| `mass[a]`                                                               | The mass removed from the aircraft by task `a`                   |
| `maxDiff[m]`                                                            | Maximum allowed imbalance for mass balance constraint `m`        |
| `unavailable_resource[i]`, `unavailable_start[i]`, `unavailable_end[i]` | A worker who is unavailable during a given time window           |

---

## Decision Variables

| Variable         | Description                                                                                  |
| ---------------- | -------------------------------------------------------------------------------------------- |
| `start[a]`       | The start time of task `a`                                                                   |
| `assign[a,r]`    | `true` if worker `r` is assigned to task `a`                                                 |
| `contrib[a,r,s]` | `true` if worker `r` contributes skill `s` to task `a`                                       |
| `overlap[u]`     | auxiliary ordering/overlap indicator for an input pair of unrelated tasks; its meaning depends on the resource-capacity branch |

---

## Constraints

1. **Precedence**: Certain tasks must be fully completed before dependent tasks can begin (e.g., you must remove a panel before accessing the components beneath it).

2. **Skill requirements**: Each task needs a specific number of workers with each required skill type. Workers can only contribute skills they have mastered, and each worker contributes at most one skill per task.

3. **Worker availability**: Some workers may be unavailable during certain time windows (e.g., due to shift patterns or other commitments). Tasks assigned to such workers must be scheduled outside those windows.

4. **Location capacity**: For each location `i`, the model applies `cumulative(start, dur, occupancy, loc_cap[i])` to **all** activities, without filtering them by `loc`. Thus every activity contributes to every location capacity constraint, and in effect only the smallest capacity matters. It is 2 in every supplied instance, so at most 2 occupancy units can be in use at any time across the whole aircraft.

5. **Mass balance**: At each relevant activity start, the model sums signed mass contributions from activities whose start times are no later, and bounds the sum by `±maxDiff`. Simultaneous starts are included together; the balance is computed from starts, not activity completion times.

6. **Non-overlap for resource-conflicting tasks**: For each supplied unrelated pair, the model forces an order if combined skill demand exceeds capacity; otherwise, it prevents overlap when both activities share an assigned useful resource.

---

## Objective

The model minimises a **weighted combination**:

$$\text{objective} = 100000 \times \max_a(\text{start}[a]) + \sum_{a, r} \text{resource\_cost}[r] \times \text{dur}[a] \times \text{assign}[a, r]$$

The first term is the latest **start**, not the latest completion time. The objective is a weighted sum. In any solution without unnecessary assignments, the labour term lies between 750 and 1250 times `sum(dur[a] * sum(sreq[a, ..]))`, because costs range from 750 to 1250 in all supplied instances. The width of that interval is below 100,000 for instances 01 and 02 (65,000 and 78,000), so there the first term has strict priority. For instances 04, 06 and 09 it is 127,500, 418,500 and 443,500, so this bound does not guarantee priority.

---

## References

- Thomas, C. F., & others. _Aircraft Disassembly Scheduling (CP Optimizer model)_. GitHub repository: [cftmthomas/AircraftDisassemblyScheduling](https://github.com/cftmthomas/AircraftDisassemblyScheduling)

- Young, K. D., & others. _Multi-Skill Project Scheduling Problem instance library (MiniZinc model)_. GitHub repository: [youngkd/MSPSP-InstLib](https://github.com/youngkd/MSPSP-InstLib)

- Zhong, A. (2022). _Aircraft Disassembly Scheduling — Constraint Programming model_ (this model's author attribution).

> **Note for reviewers**: The exact academic paper(s) that introduced this specific aircraft disassembly formulation were not conclusively identified. If you are aware of a direct publication, please add the full citation here.
