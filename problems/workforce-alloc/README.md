# Workforce allocation and scheduling

This model assigns tasks to teams and schedules them within release and due dates. Teams have task compatibility and unavailable periods; some tasks must share a team or follow other tasks.

## Inputs

- `Team`, `Task` and `horizon` define teams, tasks and the time domain.
- `duration`, `released` and `due` give each task's duration, release time and deadline. `compatible[task,team]` indicates whether a team can perform a task.
- `same_allocation` contains groups of tasks that must use the same team.
- `calendars` lists team unavailable intervals by start and duration; `successors` lists task precedence relationships.
- `original_start` is provided as input but is unused in this scheduling variant.

## Decision variables

`Alloc[task]` chooses a team and `Start[task]` chooses a start time. `UsedTeams` and `TimeWorked` derive the teams used and their total assigned work.

## Constraints

Tasks in each same-allocation group share a team, and incompatible team-task assignments are forbidden. A team's tasks cannot overlap each other or its unavailable calendar intervals. Every task starts no earlier than its release time, finishes by its due date, and finishes before each listed successor starts.

## Objective

Minimize `sum(duration) * card(UsedTeams) + max(TimeWorked) - min(TimeWorked)`. This prioritizes fewer teams and then smaller workload dispersion among used teams, with the sum of task durations as the weight on team count. When every task has positive duration, a solution with at least two used teams has dispersion at most `sum(duration) - 1`, so the weight gives strict lexicographic priority to team count. Every supplied instance has all durations at least 15. With zero-duration tasks the priority can become a tie, and with zero total duration the team count is not optimized at all.
