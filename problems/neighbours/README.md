# Neighbours Problem

## Description

This problem is based on the IBM Research "Ponder This" challenge from December 2012. It involves assigning numbers to residents arranged in a rectangular grid, subject to a neighbourhood rule that limits which numbers can be assigned, with the goal of maximising the total sum of assigned numbers.

**Original challenge:** https://www.research.ibm.com/haifa/ponderthis/challenges/December2012.html

## Problem Setting

Imagine an `n × m` grid where each cell is occupied by exactly one resident. Two residents are **neighbours** if their cells share an edge (not just a corner). For example, in a 3×3 grid, the centre resident has four neighbours (above, below, left, right), while a corner resident has only two.

```
+---+---+---+
| A | B | C |
+---+---+---+
| D | E | F |
+---+---+---+
| G | H | J |
+---+---+---+
```

In the grid above, E's neighbours are B, D, F, and H.

## Assignment Rule

Each resident is assigned a natural number between 1 and 5, subject to the following rule:

> If a resident is assigned a number `N > 1`, then their neighbours must include every number `1, 2, …, N − 1`.

For example, a resident assigned 4 must have neighbours assigned 1, 2 and 3; those neighbours must themselves satisfy the same rule.

## Objective

The goal is to **maximise the total sum** of all numbers assigned across the entire grid.

## Parameters

| Parameter | Description                   |
| --------- | ----------------------------- |
| `n`       | Number of rows in the grid    |
| `m`       | Number of columns in the grid |

## Decision Variables

| Variable    | Domain         | Description                                                       |
| ----------- | -------------- | ----------------------------------------------------------------- |
| `x[i, j]`   | 1..5           | The number assigned to the resident in row `i`, column `j`        |
| `objective` | `n*m`..`5*n*m` | The total sum of all assigned numbers (the value being maximised) |

## Constraints

1. **Neighbourhood rule:** For every resident assigned a value `N > 1`, their neighbours must include each value from 1 through `N − 1`.
2. **Border restrictions (redundant):** Residents in the four corners of the grid can be assigned at most 3, since they have only two neighbours. Residents on the border edges (but not corners) can be assigned at most 4, since they have at most three neighbours. These are redundant constraints added to help the solver.
3. **Symmetry breaking:** To reduce the number of equivalent solutions the solver must explore, constraints are added that break the grid's geometric symmetries. For square grids, all 8 symmetries of the square (rotations and reflections) are eliminated. For rectangular grids, the 4 applicable symmetries (horizontal flip, vertical flip, and the identity) are eliminated.

## Notes

- The maximum assignable value is capped at 5. This is an inherent limit because a value of 6 would require five differently numbered neighbours, but a grid cell has at most four.
- The model was originally submitted by Peter J. Stuckey and subsequently modified by the MiniZinc team.

## Reference

IBM Research, _Ponder This Challenge — December 2012_.
https://www.research.ibm.com/haifa/ponderthis/challenges/December2012.html
