# Constrained Community Detection (2021 Model)

This model partitions graph nodes into at most `max_communities` communities, respecting pairs that must be together or apart, while maximizing an integer modularity-derived score.

## Inputs and derived values

- `A` is the integer adjacency matrix. Its two index sets must be equal; those indices form `NODE`.
- `max_communities` limits the available community labels.
- `same_community` and `diff_community` list node pairs that must share, or must not share, a label.
- The model derives `l = sum(A)`, node degrees `k[i] = sum_j A[i,j]`, and `B[i,j] = l*A[i,j] - k[i]*k[j]`.

## Decision variables and constraints

`x[i]` assigns a label in `1..max_communities` to each node. Same-community and different-community pairs must have equal and unequal labels respectively. `seq_precede_chain` breaks label symmetry; a global cardinality constraint permits each community to contain between zero and `N` nodes.

## Objective

Maximize `sum(i,j in NODE where i < j and x[i] = x[j])(B[i,j])`. The diagonal is not part of the optimized score. A commented-out output expression would recover a scaled modularity value as `(2*objective + sum_i B[i,i]) / l / l`, provided `l` is nonzero.
