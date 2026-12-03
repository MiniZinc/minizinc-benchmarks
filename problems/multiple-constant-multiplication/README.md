# Multiple Constant Multiplication

The model constructs a shared network of additions, subtractions and power-of-two shifts that produces a set of target constants from the initial constant 1. Such a network can implement multiplication by several constants while sharing intermediate results.

## Inputs

- `N` is the maximum number of operation slots.
- `w` bounds the bit width and the available shifts.
- `T` is the array of target constants.

## Decision variables

`ua[a]` indicates whether slot `a` is active, and `ca[a]` is its resulting constant (`ca[0]` is fixed to 1). `indai[a,i]` selects an earlier source for each of the two operands; `cai[a,i]` records its value. `kai`, `ka`, `caishsg` and `cansh` represent signed power-of-two factors and shifted intermediate values used in the arithmetic equations.

## Constraints

- Active slots precede inactive ones; active operations use earlier results and combine two signed, shifted operands to produce a shifted output.
- The model constrains allowed factors and signs, and requires each active result to be odd and nonzero. Inactive slots have zero values.
- Nonzero results are distinct, every target appears as a result, and an active result that is not used as an operand must itself be a target.

## Objective

Minimize `count(ua, 1)`, the number of active operation slots.
