# GCC benchmark — patient room assignment

This satisfaction model assigns each patient to one room for their entire stay. Rooms have day-dependent capacities, and some patient-room assignments or pairs of patients are incompatible.

## Inputs

- `nrDays`, `nrRooms`, `nrPatients` and `nrIncompatible` give the problem dimensions.
- `capacity[r,d]` is room `r`'s capacity on day `d`.
- `present[i,d]` indicates whether patient `i` is present on day `d`; `excluded[i,r]` marks rooms unavailable to that patient.
- `incompatible` lists pairs of patients that must be assigned different rooms.

## Decision variables

`x[i]` is the room assigned to patient `i`.

## Constraints

Excluded rooms cannot be assigned. For each day, a global cardinality constraint limits the number of present patients in each room to its capacity. Every incompatible pair receives different rooms, regardless of whether their stays overlap.

## Objective

There is no optimization objective: the model seeks any feasible assignment.
