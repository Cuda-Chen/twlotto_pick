--------------------------- MODULE Pick3FiveRingSpec ---------------------------
(*
 * Pick-3 (49, 6, 3) Constructions Specification (2,679 bets each):
 *   1. Sidorenko's 5-ring on Z_5 with part sizes (10, 10, 10, 10, 9):
 *        Bets = all triples inside each part V_i
 *             U all triples with 2 balls in V_i and 1 in V_{(i+1) mod 5}.
 *      Total = 4*C(10,3) + C(9,3) + 3*C(10,2)*10 + C(10,2)*9 + C(9,2)*10 = 2679.
 *   2. 4-part union (30, 4, 3) ⊔ K_19 with sizes a=(10, 10, 10), b=19:
 *        Bets = all triples inside K_19
 *             U all triples inside each A_i (i in Z_3)
 *             U all triples with 2 balls in A_i and 1 in A_{(i+1) mod 3}.
 *      Total = C(19,3) + 3*C(10,3) + 3*C(10,2)*10 = 969 + 360 + 1350 = 2679.
 *
 * Exhaustively verifies:
 *   - InvFiveRingCovers6: ALL 210 compositions of 6 balls across Z_5 are covered.
 *   - InvUnionCovers6: ALL 84 compositions (a0,a1,a2,b) of 6 balls are covered.
 *   - InvBetCounts: Exact bet counts = 2679 for both constructions.
 *   - InvTightness: Removing any directed edge (i, (i+1)%m) allows an uncovered
 *     6-draw, and p=5 balls have uncovered draws in both constructions.
 *)
EXTENDS Integers, Sequences

Choose2(n) == IF n < 2 THEN 0 ELSE (n * (n - 1)) \div 2
Choose3(n) == IF n < 3 THEN 0 ELSE (n * (n - 1) * (n - 2)) \div 6

RingSizes == [i \in 0..4 |-> IF i = 4 THEN 9 ELSE 10]

RingBetCount ==
    LET inside == Choose3(RingSizes[0]) + Choose3(RingSizes[1])
                + Choose3(RingSizes[2]) + Choose3(RingSizes[3])
                + Choose3(RingSizes[4])
        cross  == Choose2(RingSizes[0]) * RingSizes[1]
                + Choose2(RingSizes[1]) * RingSizes[2]
                + Choose2(RingSizes[2]) * RingSizes[3]
                + Choose2(RingSizes[3]) * RingSizes[4]
                + Choose2(RingSizes[4]) * RingSizes[0]
    IN inside + cross

UnionBetCount ==
    Choose3(19) + 3 * Choose3(10) + 3 * Choose2(10) * 10

Sum5(c) == c[0] + c[1] + c[2] + c[3] + c[4]
Sum4(u) == u[0] + u[1] + u[2] + u[3]

(* Weak compositions of 6 into 5 parts (0..4): C(10,4) = 210 *)
Comps5of6 ==
    { c \in [0..4 -> 0..6] : Sum5(c) = 6 }

(* Weak compositions of 6 into 4 parts (0..3, where 3 is K_19): C(9,3) = 84 *)
Comps4of6 ==
    { u \in [0..3 -> 0..6] : Sum4(u) = 6 }

RingCovers(c) ==
    \/ \E i \in 0..4 : c[i] >= 3
    \/ \E i \in 0..4 : c[i] >= 2 /\ c[(i + 1) % 5] >= 1

RingCoversMinusEdge(c, dropIdx) ==
    \/ \E i \in 0..4 : c[i] >= 3
    \/ \E i \in 0..4 : i # dropIdx /\ c[i] >= 2 /\ c[(i + 1) % 5] >= 1

UnionCovers(u) ==
    \/ u[3] >= 3
    \/ \E i \in 0..2 : u[i] >= 3
    \/ \E i \in 0..2 : u[i] >= 2 /\ u[(i + 1) % 3] >= 1

UnionCoversMinusEdge(u, dropIdx) ==
    \/ u[3] >= 3
    \/ \E i \in 0..2 : u[i] >= 3
    \/ \E i \in 0..2 : i # dropIdx /\ u[i] >= 2 /\ u[(i + 1) % 3] >= 1

VARIABLES mode, vec5, vec4, dropEdge

vars == <<mode, vec5, vec4, dropEdge>>

Init ==
    \/ /\ mode = "five_ring"
       /\ vec5 \in Comps5of6
       /\ vec4 = [i \in 0..3 |-> 0]
       /\ dropEdge = -1
    \/ /\ mode = "union4"
       /\ vec5 = [i \in 0..4 |-> 0]
       /\ vec4 \in Comps4of6
       /\ dropEdge = -1
    \/ /\ mode = "ring_edge_del"
       /\ dropEdge \in 0..4
       /\ vec5 = [i \in 0..4 |-> IF i = dropEdge THEN 2 ELSE 1]
       /\ vec4 = [i \in 0..3 |-> 0]
    \/ /\ mode = "union_edge_del"
       /\ dropEdge \in 0..2
       /\ vec5 = [i \in 0..4 |-> 0]
       /\ vec4 = [i \in 0..3 |-> IF i = 3 THEN 2 ELSE IF i = dropEdge THEN 2 ELSE 1]
    \/ /\ mode = "tight_p5"
       /\ dropEdge = -1
       /\ vec5 = [i \in 0..4 |-> 1]
       /\ vec4 = [i \in 0..3 |-> IF i = 3 THEN 2 ELSE 1]

Next == UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ mode \in {"five_ring", "union4", "ring_edge_del",
                 "union_edge_del", "tight_p5"}
    /\ dropEdge \in -1..4

InvFiveRingCovers6 ==
    (mode = "five_ring") => RingCovers(vec5)

InvUnionCovers6 ==
    (mode = "union4") => UnionCovers(vec4)

ASSUME BetCountsAssumption ==
    /\ RingSizes[0] + RingSizes[1] + RingSizes[2] + RingSizes[3] + RingSizes[4] = 49
    /\ RingBetCount = 2679
    /\ 10 + 10 + 10 + 19 = 49
    /\ UnionBetCount = 2679

InvBetCounts ==
    (mode \in {"five_ring", "union4"}) =>
        (/\ RingSizes[0] + RingSizes[1] + RingSizes[2] + RingSizes[3] + RingSizes[4] = 49
         /\ RingBetCount = 2679
         /\ 10 + 10 + 10 + 19 = 49
         /\ UnionBetCount = 2679)

InvTightness ==
    /\ (mode = "ring_edge_del") =>
        (Sum5(vec5) = 6 /\ ~RingCoversMinusEdge(vec5, dropEdge))
    /\ (mode = "union_edge_del") =>
        (Sum4(vec4) = 6 /\ ~UnionCoversMinusEdge(vec4, dropEdge))
    /\ (mode = "tight_p5") =>
        (/\ Sum5(vec5) = 5 /\ ~RingCovers(vec5)
         /\ Sum4(vec4) = 5 /\ ~UnionCovers(vec4))

=============================================================================
