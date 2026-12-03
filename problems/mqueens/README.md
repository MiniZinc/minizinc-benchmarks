# Minimum Dominating Queens (mqueens)

## Problem Description

This model solves the **minimum dominating queens** problem on an $n \times n$ chessboard. The goal is to place the fewest possible non-attacking queens such that every square on the board is either occupied by a queen or attacked (threatened) by at least one queen.

A queen attacks all squares in the same row, column, and diagonals.

This is distinct from the classic $n$-Queens problem (which places exactly $n$ non-attacking queens, one per row). Here, we want to find the _smallest_ set of queens that collectively "covers" the entire board, while still ensuring no two queens attack each other.

This problem is equivalent to finding a **minimum independent dominating set** on the queens graph, where:

- **Independent**: No two queens attack each other.
- **Dominating**: Every square not occupied by a queen is attacked by at least one queen.

This is a well-studied combinatorics problem. Related work can be found in:

- Burger, A.P., Cockayne, E.J., & Mynhardt, C.M. (1997). _Domination and irredundance in the queens' graph_. Discrete Mathematics, 163(1–3), 47–66.
- Weakley, W.D. (2002). _Domination in the queen's graph_. Graph Theory, Combinatorics, and Algorithms.

## Parameters

| Name | Type  | Description                               |
| ---- | ----- | ----------------------------------------- |
| `n`  | `int` | The size of the chessboard ($n \times n$) |

## Variables

| Name          | Type              | Description                                                                       |
| ------------- | ----------------- | --------------------------------------------------------------------------------- |
| `filled[i,j]` | `bool` (per cell) | `true` if a queen is placed at row `i`, column `j`; `false` otherwise             |
| `f[i,j]`      | `0..1` (per cell) | Integer equivalent of `filled[i,j]` (0 or 1), used in sum expressions             |
| `q[i]`        | `0..n` (per row)  | The column position of the queen in row `i`, or `0` if row `i` has no queen       |
| `objective`   | `0..n`            | The number of rows that contain a queen (i.e., the total number of queens placed) |

## Constraints

### Domination and independence (main constraint)

The core constraint encodes both the independence and domination conditions simultaneously:

> A cell `(i,j)` is occupied by a queen **if and only if** no other filled cell exists in the same row, same column, or any diagonal through `(i,j)`.

This is a self-referential (fixed-point) constraint. It enforces:

- **Independence**: A queen at `(i,j)` means no other queen attacks it.
- **Domination**: An empty cell `(i,j)` means at least one queen exists that attacks it.

### Row queen position

`q[i]` is computed as the (weighted) sum of filled cells in row `i`. Because the independence constraint ensures at most one queen per row, `q[i]` equals the column of the queen in row `i`, or `0` if no queen is placed in row `i`.

### Symmetry breaking

A symmetry constraint (`rot_sqr_sym`) compares the flattened board with transformations derived from four permutations. Despite the name, the fourth permutation is a reflection rather than a 270° rotation; pairwise comparisons also involve compositions of the listed permutations.

The predicates `var_perm_sym` and `var_perm_sym_pairwise` require the flattened board to be lexicographically no greater than each view `p_j ∘ p_i⁻¹` for every ordered pair `i ≠ j`. The four permutations are the identity, 90° and 180° rotations and a horizontal reflection, so every such composition is a symmetry of the square (an element of the dihedral group D4). This means each constraint is a lex-leader constraint for a genuine board symmetry, and the lexicographically smallest member of every symmetry class satisfies all of them. The breaking is sound but not complete. Enumerating all optimal solutions for `n = 4..9` with and without the constraint confirmed that every D4 class keeps at least one solution (e.g. `n = 8`: 728 solutions in 91 classes reduce to 123 solutions covering all 91), and the optimum is unchanged.

## Objective

The model **minimises** `objective`, which counts the number of rows that contain a queen. Since the independence constraint allows at most one queen per row, this is equivalent to minimising the total number of queens placed on the board.

## Output

The model outputs:

- `q`: the column position of the queen in each row (0 if the row is empty).
- `objective`: the minimum number of queens needed to dominate the board.
