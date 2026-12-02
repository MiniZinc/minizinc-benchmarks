# ATP stage 2 — production sequencing

This model schedules production jobs on a single resource. Each job uses a program, takes time and produces quantities of one or more products. Demands are completed when enough of the required product has been produced. The schedule balances completion time with demand tardiness.

## Inputs

- `num_jobs`, `num_products`, `num_programs` and `num_demands` define the sets of jobs, products, programs and demands.
- `job_program`, `job_time` and `job_qty` give each job's program, duration and product quantities.
- `demand_product`, `total_demand_qty` and `demand_duedate` describe each demand's product, required cumulative quantity and due date.
- `program_setup_time` and `sequence_setup_time` are the gaps between jobs with different and identical programs, respectively. `reference_makespan` and `reference_tardiness` are input parameters but are not used in the objective or constraints.

## Decision variables

`job_successor` represents the job sequence, with node 0 closing the circuit. `job_start` and `job_end` give the schedule. `produced_qty` tracks cumulative production after each job. For each demand, `demand_end_job`, `demand_end` and `demand_tardiness` identify a fulfilling job, completion time and lateness. `makespan` and `tardiness` summarize the schedule.

## Constraints

- A circuit orders all jobs, which cannot overlap. The first job starts at zero; subsequent jobs start after the appropriate setup gap.
- Cumulative production is propagated along the job sequence.
- The selected completion job for a demand must produce its product and bring cumulative production to at least the demand quantity.
- Demand tardiness is at least its completion time minus its due date, and makespan is at least every job's end time.

## Objective

Minimize the sum of makespan and total demand tardiness. The two reference values do not scale this sum.
