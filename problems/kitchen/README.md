# Kitchen Layout

This model places kitchen fixtures into segments of upper and lower kitchen parts. It chooses fixture widths and positions while respecting available space and placement rules, and scores the resulting layout using width and appearance preferences.

## Inputs

- `Parts`, `Segments`, `Fixtures` and `Rules` are the index sets for the corresponding records.
- `parts` describes each part's width, upper/lower position, group and offset, exposed edges and segments. `segments` identifies the part, position and previous segment.
- `fixtures` gives width limits, upper/lower placement, worktop and tall attributes, edge permissions, and links to complementary or older sibling fixtures.
- `rules` specifies fixture inclusion or exclusion for the kitchen, a group or a section of a group.
- `constants` bounds fixture widths and canvas size; `preferences` supplies weights and options for the layout score. The two alternative flags in `preferences` are declared but not used by the current model.

## Decision variables

`pairs[s,f]` selects a fixture for a segment, `widths[s]` gives the segment width, and `paddings[p]` gives the starting padding of a part. Fixture positions and widths are derived from these variables.

## Constraints

- Each segment contains at most one fixture, and each fixture appears at most once. Used segments precede unused ones within a part; used segments meet minimum width requirements.
- Assigned fixtures respect their width bounds and upper/lower placement. Padding and segment widths must fit within the part.
- Sibling ordering, complementary fixture relationships, placement rules and exposed-edge permissions restrict assignments and positions.

## Objective

Maximize a weighted score: total segment width earns a bonus, while fixture count, changes in worktop or tall status, vertical misalignment between upper and lower parts, and adjacent unequal widths incur penalties. The model applies fixed multipliers to the corresponding preference weights.
