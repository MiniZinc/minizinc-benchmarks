# Depot Placement

## Problem Description

Two warehouses, **A** and **B**, each have their own truck and their own set of customers to serve. Normally, each truck only delivers to its own warehouse's customers. However, either truck is permitted to deliver to a customer belonging to the _other_ warehouse if it first visits a special intermediate location called the **depot**, where it either drops off or picks up goods on behalf of the other truck.

The key question the model answers is: **where should the depot be placed?** The depot can be located at any customer location or warehouse location, and its placement is itself a decision variable.

Each truck starts at its own warehouse and makes a round tour — visiting some customers (possibly including a customer from the other warehouse's territory via the depot) before returning home. Each tour has one more location slot than needed to visit all its own customers; this limits tour size but does not explicitly cap foreign customers at one.

The goal is to find depot placement and routing decisions that **minimise the maximum total distance** travelled by either truck (i.e., make the worst-off truck travel as little as possible).

## Locations

Locations are numbered 1 to `TSize`, where `TSize = 2 × (PSize + 1)`:

| Location range     | Meaning                  |
| ------------------ | ------------------------ |
| `1`                | Warehouse A              |
| `2 .. PSize+1`     | Customers of warehouse A |
| `PSize+2`          | Warehouse B              |
| `PSize+3 .. TSize` | Customers of warehouse B |

`PSize` is the number of customers per warehouse and is given in the data file.

## Parameters

| Parameter | Meaning                                         |
| --------- | ----------------------------------------------- |
| `PSize`   | Number of customers belonging to each warehouse |
| `AllDist` | Distance table between every pair of locations  |

## Decision Variables

| Variable    | Meaning                                                        |
| ----------- | -------------------------------------------------------------- |
| `Depot`     | The chosen depot location (any location 1..`TSize`)            |
| `TourALoc`  | Ordered sequence of locations visited by truck A               |
| `TourBLoc`  | Ordered sequence of locations visited by truck B               |
| `ALegDist`  | Distance for each leg of truck A's tour                        |
| `BLegDist`  | Distance for each leg of truck B's tour                        |
| `ADist`     | Total distance travelled by truck A                            |
| `BDist`     | Total distance travelled by truck B                            |
| `objective` | The maximum of `ADist` and `BDist` — the value being minimised |

## Constraints

- Every customer (from both warehouses) must be visited by at least one of the two trucks.
- Each truck's tour visits distinct locations (no repeated visits to non-warehouse locations).
- Each truck starts its tour at its own warehouse.
- A foreign customer must be preceded by the depot unless that customer is itself the depot. The model does not explicitly require both trucks to visit the depot or model the timing of goods transfer. For example, with the depot at warehouse A, truck A could serve B's customers without truck B ever dropping goods off. Adding the rule "if a truck visits any foreign customer, the other truck visits the depot" did not change the proven optimal objective on any of the 18 supplied instances (cp-sat). The optimal solutions found never use this loophole.
- Neither truck is permitted to visit the other warehouse location directly.

## Objective

Minimise `objective = max(ADist, BDist)` — the total distance of the longer of the two truck tours.

## Instances

The data files in this benchmark are derived from well-known **TSPLIB** instances (e.g., `ulysses22`, `att48`, `rat99`, `st70`, `ts225`, `a280`, `u159`), with a numeric suffix indicating the value of `PSize`. This problem appeared in the **MiniZinc Challenges** of 2010, 2011, and 2016.

## Notes

- Each truck has `PSize+2` tour positions including its starting warehouse; the model does not explicitly impose a one-foreign-customer limit. A truck may stay at its warehouse in position 2 and then visit `PSize` distinct locations, or visit `PSize+1`. Coverage only requires that the two tours together visit all `2*PSize` customers, so a truck can serve several foreign customers, and some optimal solutions do. For example, truck A serves B's customers 10–12 in the st70_5 solution found.
- The second symmetry-breaking constraint, `TourBLoc[BSize] != BWHouse`, stops tour B from ending with a redundant return to its warehouse. The version run in the MiniZinc Challenge had a typo (`TourALoc[BSize]`), which made the constraint redundant. Proven optima on `att48_5` and `a280_4` are unchanged by the fix.
- The `AllDist` array is fixed at 14×14. The model indexes it up to `TSize = 2*(PSize+1)`, so it requires `PSize <= 6`; the supplied instances use values 4–6.
