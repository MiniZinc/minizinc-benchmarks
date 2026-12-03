# Surface-Based Travelling Salesperson Problem

This model selects triangles from a preprocessed triangulation. The selected triangles form a tree in their dual adjacency graph and satisfy local incidence constraints at every city. The boundary of the selected surface is intended to represent a tour; the search is restricted to the supplied candidate triangulation, so it need not produce the globally optimal unconstrained TSP tour.

## Inputs

- `N`, `P`, `T`, `E`: numbers of cities, primal edges, triangles and dual triangle-adjacency edges.
- `u_dual_edges`, `v_dual_edges`: endpoints of each dual edge.
- `subtree_node_indices`, `subtree_edge_indices` and their start/length arrays: flattened local triangle and dual-edge incidence lists for each city. Local endpoint arrays are also supplied.
- `pe_triangle_incidence_indices` and start/length arrays: triangles incident to each primal edge.
- `triangle_perimeters`, `dual_edge_costs`: costs used in the boundary objective.

## Decision variables

`x[t]` selects triangles, `y[e]` selects dual edges, and `root_node` selects a root among triangles incident to a minimum-degree city.

## Constraints

A dual edge is active exactly when both incident triangles are selected. Active triangles and dual edges must form a rooted tree with `N-2` nodes and `N-3` edges. Every city has at least one selected incident triangle, and its selected local node and edge counts differ by one. For primal edges with more than two incident triangles, at most two of them may be selected. In all five supplied instances every primal edge has at most two incident triangles, so that constraint is vacuous, and the triangulations are disks (`N - P + T = 1`). Each city's local dual graph is a fan: a path for a hull city and a cycle for an interior city. The local equality "selected nodes minus selected edges = 1" therefore requires the selected triangles around each city to form exactly one contiguous wedge that is not a full cycle, which puts every city on the boundary exactly once. Together with the `N-2`-triangle tree, this makes the boundary a Hamiltonian cycle. Optimal solutions for `burma14` (3323) and `ulysses16` (6900) were checked to have a 14- and 16-edge Hamiltonian boundary.

## Objective

Minimize `sum(x[t] * triangle_perimeters[t]) - 2 * sum(y[e] * dual_edge_costs[e])`. Under the intended planar interpretation this is the boundary length. The model prints the objective value.

The 2026 challenge model is [dual_surface_tsp_cp_combined.mzn](dual_surface_tsp_cp_combined.mzn); its preprocessed instances are JSON files in `data/`. The formulation is described in [A Surface-Based Formulation of the Traveling Salesman Problem](https://arxiv.org/abs/2603.00075) by Yılmaz Arslanoğlu.
