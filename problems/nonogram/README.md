# Nonogram

This model solves a nonogram: fill cells in a rectangular grid so that the runs of filled cells in every row and column match the supplied clues.

## Inputs

- `X` and `Y` are the numbers of columns and rows.
- `maxlen` is the padded length of each encoded clue.
- `rows[Y, maxlen]` and `cols[X, maxlen]` encode the row and column clues. Unlike the usual list of run lengths, a run of length `k` is represented by `k` consecutive `1` entries, and `0` entries separate runs. For example, `[1, 1, 1, 0, 1]` encodes runs of lengths 3 and 1. Negative entries are padding and are discarded. A clue beginning with `0` describes an empty line.

## Decision variables

`A[1..Y, 1..X]` is the grid: value `1` denotes an empty cell and `2` a filled cell.

## Constraints

Each row and column must be accepted by a `regular` constraint whose automaton is constructed from its encoded clue. The automaton enforces the specified filled runs in order, with at least one empty cell between runs and any number of empty cells at the ends.

## Objective and output

The model seeks any satisfying grid; it has no optimization objective. Its output uses `.` for empty cells and `x` for filled cells. The output loop indexes `A` as `A[r,c]` with `r in 1..X` and `c in 1..Y`, although the grid is declared with dimensions `Y × X`. Consequently, the output loop can access an invalid index for a rectangular instance; it is not merely a display transpose.
