# SAELING — flexible job-shop scheduling

This model schedules cutting jobs on machines with compatible workers and alternative cutting modes. Each cut is represented by a load–cut–unload unit (LCU). Jobs can contain multiple LCUs, and changing machines between units can require transport time.

## Inputs

- Counts such as `num_jobs`, `num_machines`, `num_workers`, `num_cuts`, `num_operations` and `num_modes` define the instance. `instance_seed` records the generation seed.
- `jobs`, `cuts` and `operations` identify jobs, deadlines, cuts, operation types and operation order within a job.
- `modes` gives eligible cut/machine combinations, processing times and processing energy; `machines` gives machine identifiers and idle power.
- `workers_machines` defines worker-machine compatibility; `setup_times` and `transport_times` provide load/unload and inter-operation transport durations.
- Horizon, tardiness and energy bounds, plus `factory_power_auxiliar_equipments_W`, set domains and support objective reporting.

## Decision variables

For each LCU, `StartLCU` and `DurLCU` describe its interval; `DurLoad`, `DurCut` and `DurUnload` describe its phases. `AllocLCUToMachine`, `AllocLoadingOpToWorker`, `AllocUnloadingOpToWorker` and `AllocCutOpToMode` select the machine, workers and cutting mode. Job completion times, machine makespans and processing times are derived variables.

## Constraints

- The selected mode must be eligible for the cut and match its assigned machine. Loading and unloading workers must be compatible with that machine.
- LCUs on the same machine do not overlap; load and unload operations assigned to the same worker do not overlap.
- LCUs of each job follow their prescribed order. Load and unload durations come from setup times; transport time is added to loading when the relevant LCUs use different machines. The LCU interval can include a gap before unloading.
- Job completion, machine activity, tardiness and makespan are calculated from the schedule and constrained by their declared bounds.

## Objective

Minimize makespan, the latest job completion time. Tardiness and processing, idle and auxiliary energy are reported, but energy is output-only and neither energy nor tardiness is minimized by the current solve statement. The model comments describe a lexicographic objective that is not active.
