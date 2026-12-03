# Service Function Chaining (SDN-Chain)

## Problem Description

Modern networks often virtualise their services as **Virtual Network Functions (VNFs)** — software implementations of things like firewalls, VPN tunnels, traffic shapers, and deep-packet inspectors. A **Service Function Chain (SFC)** is an ordered sequence of such functions that network traffic must traverse, for example: `ENDPOINT → DPI → NAT → VPN → ENDPOINT`.

In this problem the network is divided into multiple **domains** (administrative regions), each containing a set of VNF nodes interconnected by links. The challenge is to find a valid deployment of a given SFC — that is, to assign each required VNF in the chain to a physical node in the network and select the inter-domain links that connect them — while minimising the total cost of crossing domain boundaries.

This is an **optimisation** problem from Software-Defined Networking (SDN) research.

## Input Data

| Parameter | Description |
|---|---|
| `n_nodes`, `n_domains` | Total VNF nodes and administrative domains |
| `nodes` | Attributes of each node (type, domain, state flags, etc.) |
| `node_links` | Directed links between nodes |
| `domain_link_weights` | Cost matrix for inter-domain gateway links |
| `vnflist` | The ordered sequence of VNF types the chain must visit |
| `vnf_arcs` | Arcs between consecutive entries in the VNF list |
| `start_domain`, `target_domain` | Source and destination domains for the chain |
| `domain_constraints` | Per-domain limits on how many VNFs of each type may be used |
| `proximity_to_source/destination` | Flags requiring certain VNFs to be placed in the source or target domain |

Instance files are stored as JSON in `data/`. The model does not define an ordering of instance difficulty by filename.

## Decision Variables

| Variable | Meaning |
|---|---|
| `vnf_match[i]` | Which physical node hosts the *i*-th VNF in the chain |
| `link_selection[i]` | Whether link *i* is active (1) or not (0) in the solution |
| `selected_nodes[i]` | Whether node *i* is part of the solution |
| `selected_domain[i]` | Whether domain *i* is traversed by the chain |
| `domain_path[i,j]` | Whether domain *i* is reachable from domain *j* via selected links |
| `n_fun_nodes` | Count of functional (non-gateway) nodes selected |

## Key Constraints

- **Type matching**: each position after the first must be assigned to a node whose type matches the required service (DPI, NAT, VPN, WAN accelerator, shaper, etc.).
- **Endpoint anchoring**: the chain starts and ends at designated `ENDPOINT` nodes in the source and target domains.
- **Domain reachability**: the model constrains reachability via `domain_path`, forbids reverse gateway-link pairs, requires incoming inter-domain gateway links for selected domains other than the start, and disallows two incoming links from different domains. A `domain_rank` array, with the start domain ranked 0, requires each selected inter-domain gateway link to lead to a domain of strictly higher rank. Together with the incoming-link requirement, this guarantees that every selected domain is reached from the start domain. The version run in the MiniZinc Challenge lacked this: its CP-SAT optimal solutions for `d24n600-3`, `d26n600-5` and `d28n600-6` used gateway-link cycles disconnected from the start domain (objectives 12, 12, 21). With the fix, the proven optima are 13, 16 and 30. `domain_path` entries below the diagonal are still not defined by the propagation constraint, and the order of VNFs along the domain path is not enforced.
- **Domain-level quotas**: `domain_constraints` limits how many VNFs of a given type may be deployed within each domain.
- **Proximity**: certain VNFs may be required to be placed in the source or destination domain.
- **Consistency**: a selected link implies selection of its endpoint nodes and domains; the converse is not generally enforced.

## Objective

Minimise the **total weighted cost of selected inter-domain gateway links**:

$$\text{objective} = \sum_{\text{selected gateway-to-gateway links}} \text{domain\_link\_weights}[d_1, d_2]$$

Lower cost means the SFC is deployed along cheaper (e.g., shorter or less congested) inter-domain paths.

## Notes on Uncertainty

The model is parameterised; the actual network topology, VNF placements, service chain specification, and domain constraints all come from the data file. The relationship between filename components and instance difficulty is not specified in the model.

## Reference

Liu, Tong, et al. "Constraint programming for flexible Service Function Chaining deployment." *arXiv preprint* [arXiv:1812.05534](https://arxiv.org/abs/1812.05534) (2018).
