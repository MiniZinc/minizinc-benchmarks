# Orthorio: Factorio Conveyor Belt Routing

Hobby project to solve complex multi-agent pathfinding problems using Factorio's conveyor belts.

Meant to be used with MiniZinc and works best when compiled for and ran with Google OR-Tools. See `problems` directory for problem intances.

# Solutions
Level 1.1 (OPTIMAL):
```
─═┌┐═┐  ┌──
─┐║└═│  │═─
 └──═│  │═┐
─═║  │═┐│ └
──┘  └═└┘═─         
43
==========
```
Level 1.2 (Lower Bound = 78)
```
       ┌┐  
──┐  ┌═│║═─
─═│ ┌┘═┘┌──
─═│═┘┌─═│═─
─┐└┐ ║┌═│═─
 └┐└═┌┘┌┘═┐
─═║  │═┘║ └
─═┌──┘═┐└──
──┘┌═║ └┐═─
─═║│═┘  └──
  └┘       
92
----------
```
Level 2.1 (Lower Bound = 131)
```
       ╳╳╳╳╳╳╳╳╳╳╳╳        
       ╳╳╳╳╳╳╳╳╳╳╳╳        
       ╳╳╳╳╳╳╳╳╳╳╳╳        
──┐┌────═┌──┐══┌──┐══┌──┐═─
─═║│══┌──┘══└──┘══└──┘═┐║┌─
─═┌┘═─┘╳╳╳╳╳╳╳╳╳╳╳╳ ┌─═║═┘┌
  │    ╳╳╳╳╳╳╳╳╳╳╳╳ ║  ┌──┘
──┘    ╳╳╳╳╳╳╳╳╳╳╳╳┌─═┌┘║═─
─═║══┌──┐══┌──┐══┌─┘║═┘║└──
─═└──┘══└──┘══└──┘═─┘  └───
       ╳╳╳╳╳╳╳╳╳╳╳╳        
       ╳╳╳╳╳╳╳╳╳╳╳╳        
       ╳╳╳╳╳╳╳╳╳╳╳╳        
137
----------
```

Made with help and insights from:
- Peter Stuckey <<peter.james.stuckey@gmail.com>> 
- [Jonathan Brouwer](https://github.com/JonathanBrouwer) <<jonathantbrouwer@gmail.com>>

# MiniZinc model

The model places conveyor belts and optional tunnels on a rectangular grid to connect each agent's start to its end. It minimizes the number of nonempty, nonwall surface cells. Agent paths are linked into a single `subcircuit` by artificial successor edges from each agent's end to the next agent's start.

## Inputs

- `HEIGHT`, `WIDTH`, and `AGENTS` give the grid dimensions and number of agents.
- `walls` marks wall cells; `path[a, Start]` and `path[a, End]` give the linearized start and end nodes for agent `a`.
- `TUNNEL_4` and `TUNNEL_6` enable the corresponding tunnel lengths.

## Decisions and constraints

`sb` selects a belt, tunnel or empty/wall type for each node, `sba` assigns an agent label, and `next` gives its successor. Wall and endpoint positions are fixed from the input. Belt direction and transition constraints connect valid neighboring surface types; the tunnel constraints restrict nesting and require appropriate entrance and exit neighbors. Agent labels propagate along each path except at ends. The model also forbids specific 2×2 belt patterns (the two "o shapes" are closed 4-cycles, which `subcircuit` already excludes; the "u shapes" are U-turn detours through a 2×2 block that could be shortcut by a straight belt, so they act as dominance constraints) and uses the artificial end-to-start edges to combine all routes into one subcircuit.

## Objective

Minimize `objective`, the count of cells whose surface type is neither empty nor wall. Tunnel segments and endpoints count according to their surface cell types; the objective is not a sum of agent travel distances.
