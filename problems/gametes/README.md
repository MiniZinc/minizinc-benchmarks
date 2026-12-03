# Gamete Breeding Optimisation

## Problem Description

This model addresses a problem from **plant breeding**: given a collection of starting gametes (haploid genetic sequences), find the minimum number of crossing operations needed to produce a desired target gamete.

In genetics, a **gamete** is a haploid cell (carrying one copy of each chromosome). Each gamete is represented here as a binary string over a fixed number of **loci** (positions on a chromosome). A value of `1` at a locus means the "favourable" allele is present; a `0` means it is absent. The **target gamete** is the ideal plant, which has the favourable allele (`1`) at every locus.

Gametes can be bred together through **crossing (recombination)**: two parent gametes are combined by taking segments from each parent, switching between them at most `maxCrossovers` times along the chromosome. The result is a new gamete that inherits pieces of both parents.

The question is: starting from a given set of donor gametes, what is the fewest number of crossings required to breed the target gamete?

## Model Structure

The model calls its structure a binary tree, with two child references for each node:

- **Leaves** correspond to donor gametes from the available pool.
- **Internal nodes** represent a single crossing event between two child gametes, producing a new gamete at that node.
- The **root** (cell 1) must yield the all-`1`s target gamete.

The tree is stored as a flat array of `nTreeCells` cells. Each cell can be one of three types:

| Type   | Meaning                                              |
| ------ | ---------------------------------------------------- |
| `Leaf` | A starting donor gamete, assigned from the input set |
| `Node` | An internal crossing between two child cells         |
| `Null` | An unused (empty) slot in the tree                   |

Children always have larger indices than their parent and the root must produce the target. The model does not require each non-root cell to have exactly one parent, so child cells may be shared and disconnected non-null cells are not explicitly forbidden. On the supplied instances this does not change the optimum. Each has `maxCrossovers >= nLoci - 1`, so a crossing can take any locus-wise combination of its parents, including their union. A binary DAG reaching `L` leaves needs at least `L - 1` internal nodes. The optimum is therefore the minimum number of donors covering every locus, minus one, and a plain tree attains it. Those trees also satisfy the dominance constraints, because each donor in a minimum cover contributes a locus that no other donor in the cover has. CP-SAT reached this value on the three smaller instances (3, 5 and 3).

## Parameters

| Parameter       | Description                                                                     |
| --------------- | ------------------------------------------------------------------------------- |
| `nLoci`         | Number of genetic loci (length of each gamete sequence)                         |
| `nGametes`      | Number of available donor gametes                                               |
| `gametes`       | A 2-D binary array giving the allele values for each donor gamete at each locus |
| `maxCrossovers` | Maximum number of crossover points allowed in a single crossing event           |
| `nTreeCells`    | Size of the tree (an upper bound on the breeding plan depth/width)              |

## Decision Variables

| Variable                      | Description                                                                       |
| ----------------------------- | --------------------------------------------------------------------------------- |
| `treeType[i]`                 | Type of tree cell `i` — `Node`, `Leaf`, or `Null`                                 |
| `treeLeft[i]`, `treeRight[i]` | Indices of the left and right children of cell `i` (0 if not a node)              |
| `xs[i, j]`                    | Allele value (0 or 1) at locus `j` produced at tree cell `i`                      |
| `index[i]`                    | For leaf cells: which donor gamete is assigned to cell `i` (0 if not a leaf)      |
| `source[i, j]`                | For cell `i` at locus `j`: which parent (1 = left, 2 = right) provides the allele |
| `swap[i, j]`                  | Whether a crossover occurs between loci `j-1` and `j` at cell `i`                 |

## Constraints

- **Tree validity**: Parent cells have smaller indices than their children; every internal node has two non-null children.
- **Leaf assignment**: Each leaf is assigned a unique donor gamete, and its allele values match that gamete exactly. All-zero `xs` is equivalent to `Null`, so a leaf or node cannot be all-zero.
- **Crossing rule**: At each internal node, the offspring gamete is assembled from the two parent gametes by selecting alleles locus by locus, with the number of switches between parents limited to `maxCrossovers`.
- **Target**: The gamete at the root (cell 1) must be all `1`s.
- **Dominance constraints**: Each internal node must have a 1 where each child has 0, and each child must have a 1 where the other has 0. These componentwise relations are marked as symmetry breaking in the model.

## Objective

**Minimise** the number of internal `Node` cells in the breeding tree — i.e., find the breeding plan that achieves the target gamete using as few crossing operations as possible.

## Notes

This model appears to have been written by Kelvin Davis (2023). The problem is related to the field of **marker-assisted gene pyramiding** in plant breeding, which seeks efficient strategies for combining multiple favourable alleles into a single variety. Relevant background can be found in:

- Servin, B., Martin, O. C., Mézard, M., & Hospital, F. (2004). "Toward a Theory of Optimal Marker-Assisted Gene Pyramiding." _Genetics_, 168(1), 513–523.

If you are aware of a more specific publication associated with this exact formulation, please update this reference.
