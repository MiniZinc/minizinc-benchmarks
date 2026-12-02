# Warehouse — capacitated facility location with incompatibilities

This model decides which warehouses serve store demand. A store's demand can be split among warehouses, but incompatible stores cannot be supplied by the same warehouse.

## Inputs

- `Warehouses` and `Stores` give the number of facilities and customers.
- `Capacity[j]` and `FixedCost[j]` give each warehouse's capacity and opening cost.
- `Goods[i]` is store `i`'s demand; `SupplyCost[i,j]` is the unit cost of supplying it from warehouse `j`.
- `Incompatibilities` and `IncompatiblePairs` describe the pairs of stores that cannot share a warehouse.

## Decision variables

Each unit of demand is represented by a token. `token_facility[t]` assigns a warehouse to each token, and `open_facility[j]` counts tokens assigned there. `is_open[j]` indicates whether a warehouse is open, while `incomp_fac[i]` is a set containing the warehouses supplying store `i`.

## Constraints

A global cardinality constraint counts assigned tokens and limits them to warehouse capacities. A warehouse serving tokens must be open. The warehouse sets for incompatible stores are disjoint. Token assignments for each store are ordered to break symmetry; redundant bounds strengthen the capacity and shipping-cost constraints.

## Objective

Minimize the sum of warehouse opening costs and per-token supply costs.
