# Maximum Directed Acyclic Graph (Maximum DAG)

## Problem Description

Given a directed graph $G = (V, E)$, this model is intended to find a largest directed acyclic subgraph. Its root-node exception means the encoded solution could contain cycles on inputs with edges into node 1; none of the supplied instances has such an edge, as described below.

A **DAG** is a directed graph that contains no directed cycles — you cannot follow a sequence of directed edges and return to the starting node. The task is to select as many edges from the original graph as possible while keeping this acyclicity property. Equivalently, this problem is the complement of the **Minimum Feedback Arc Set** problem: removing the fewest edges to eliminate all directed cycles.

This is a classic combinatorial optimisation problem and is known to be NP-hard in general. The instance files are named `xx_yy.dzn`, where `xx` is the number of nodes and `yy` is the benchmark index.

## Parameters (Input Data)

| Parameter        | Description                                                  |
| ---------------- | ------------------------------------------------------------ |
| `nbV`            | Number of nodes in the graph                                 |
| `nbE`            | Number of directed edges in the graph                        |
| `tails[e]`       | The source (tail) node of edge `e`                           |
| `heads[e]`       | The destination (head) node of edge `e`                      |
| `incident[n, e]` | `true` if node `n` is the **head** (destination) of edge `e` |
| `outgoing[n, e]` | `true` if node `n` is the **tail** (source) of edge `e`      |

## Decision Variables

| Variable      | Type              | Description                                                                                                                |
| ------------- | ----------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `chosen[e]`   | `bool` per edge   | Whether edge `e` is included in the selected DAG subgraph                                                                  |
| `distance[n]` | `0..nbE` per node | A recursively defined level for node `n`; node 1 is fixed at zero and each non-root node uses the maximum level of its chosen incoming edges |
| `objective`   | `0..nbE`          | Total number of chosen edges (the value being maximised)                                                                   |

## How Acyclicity is Enforced

The model uses a **distance/topological-level** encoding to ensure no cycles exist among the chosen edges:

- Node 1 is designated the **root** and assigned distance 0. The comment in the model states that node 1 is assumed to be connected to all other nodes — this is an assumption about the input data.
- For every other node `a`, its distance is set to the maximum over all chosen incoming edges `b`: `distance[a] = max((distance[tail(b)] + 1) × chosen[b])`.
- For each non-root head `a`, a chosen incoming edge forces `distance[a] > distance[u]`. No corresponding constraint is applied to edges whose head is the root. Thus a chosen edge into the root could close a cycle, so this formulation does not guarantee a DAG on arbitrary directed input. In all five supplied instances no edge has node 1 as its head and node 1 has an edge to every other node, so the encoding is sound on the benchmark data.

## Objective

**Maximise** the total number of chosen edges:

$$\text{objective} = \sum_{e \in E} \texttt{chosen}[e]$$

## Notes and Uncertainties

- The `outgoing` array is declared as a parameter but does not appear to be used in any constraint. It may be present for reference or for use in alternative model variants.
- Node 1 has distance zero but edges into node 1 are not constrained by the recurrence. None of the supplied instances contains an edge into node 1, so the selected graph is always acyclic on the benchmark data.
- For non-root nodes with no incoming edges in the input graph, the `max` expression has an empty list. Nodes with incoming edges but none selected get distance zero. The model implicitly assumes every non-root node has at least one incoming edge in the graph; this holds in every supplied instance (each has an edge from node 1).

## References

The Maximum Acyclic Subgraph / Minimum Feedback Arc Set problem is well studied:

- Karp, R. M. (1972). _Reducibility among combinatorial problems_. In R. E. Miller & J. W. Thatcher (Eds.), _Complexity of Computer Computations_ (pp. 85–103). Plenum Press. — Established NP-hardness of the Feedback Arc Set problem.
- Ailon, N., Charikar, M., & Newman, A. (2008). _Aggregating inconsistent information: ranking and clustering_. Journal of the ACM, 55(5), 23:1–23:27. — Approximation algorithms for the problem.

> **Note:** The specific origin or publication associated with this MiniZinc model is not known to the author of this README. If you are aware of the source, please update this section.
