# Rectangular Euler diagram layout

This model lays out rectangular elements and containers to represent set membership as a rectangular Euler diagram. Container membership, element sizes, label sizes, and designated container non-overlap groups are given as data.

## Inputs

- `n_elements`, `w`, `h`: element count and dimensions.
- `n_container`, `w_container_name`, `h_container_name`: container count and label dimensions.
- `in_container[c,e]`: whether element `e` belongs in container `c`.
- `n_group`, `element_group`: partition of elements into groups for non-overlap.
- `n_non_overlap_container_groups`, `non_overlap_container_member`: groups of containers to be separated.

## Decision variables

`x` and `y` locate elements. `cx_min`, `cy_min`, `cx_max` and `cy_max` describe container bounds; widths, heights, `mx`, `my` and `d` are derived from them.

## Constraints

Elements within each group do not overlap. A member element lies inside its container with a five-unit margin and avoids the label area; a nonmember lies outside with the same margin. Container labels do not overlap and fit inside their containers. Among container pairs sharing at least one element, strict subset membership implies nesting with margins; the other such pairs have separated boundary coordinates. A strict subset with no shared elements, such as an empty membership set, does not trigger this relation. Specified non-overlap groups are separated by `diffn`. Minimum container x and y coordinates are anchored at zero.

## Objective

Minimize the sum of `c_width + c_height` over containers plus `mx + my + abs(mx-my)`, where `mx` and `my` are the largest individual container width and height. They are not the width and height of the bounding box of the entire drawing.

The model is adapted from [RectEuler: Visualizing Intersecting Sets using Rectangles](https://doi.org/10.1111/cgf.14814).
