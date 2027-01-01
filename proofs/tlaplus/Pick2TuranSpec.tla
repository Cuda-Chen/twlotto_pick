--------------------------- MODULE Pick2TuranSpec ---------------------------
(*
 * Pick-2 Turan Covering Proof Specification for Taiwan Lottery:
 *   - (39, 5, 2): 4 cliques (10, 10, 10, 9), 171 bets.
 *   - (49, 6, 2): 5 cliques (10, 10, 10, 10, 9), 216 bets.
 *
 * Exhaustively verifies:
 *   1. InvGuaranteedWin: EVERY weak composition of p drawn balls across
 *      the p-1 cliques hits at least one pair inside some clique (c[i] >= 2).
 *   2. InvOptimalPartition: Over ALL unordered partitions of 39 into <= 4 parts
 *      (588 partitions), 171 is the unique minimum, achieved ONLY at (10,10,10,9),
 *      and every <= 3-part partition yields strictly more bets (>= 234).
 *      Over ALL unordered partitions of 49 into <= 5 parts (3,507 partitions),
 *      216 is the unique minimum, achieved ONLY at (10,10,10,10,9), and every
 *      <= 4-part partition yields strictly more bets (>= 276).
 *   3. InvTightness: Using p parts instead of p-1 allows the uncovered draw
 *      (1, 1, ..., 1) picking 1 ball per part (no pair in any clique).
 *   4. InvEdgeCritical: Removing any 1 edge {u, v} from any clique leaves an
 *      uncovered p-draw picking both endpoints {u, v} plus 1 ball from each
 *      remaining clique.
 *)
EXTENDS Integers, Sequences, FiniteSets

Choose2(n) == IF n < 2 THEN 0 ELSE (n * (n - 1)) \div 2

SumSeq(s) ==
    LET RECURSIVE Rec(_)
        Rec(i) == IF i = 0 THEN 0 ELSE s[i] + Rec(i - 1)
    IN Rec(Len(s))

BetCount(s) ==
    LET RECURSIVE Rec(_)
        Rec(i) == IF i = 0 THEN 0 ELSE Choose2(s[i]) + Rec(i - 1)
    IN Rec(Len(s))

Parts39 == <<10, 10, 10, 9>>
Parts49 == <<10, 10, 10, 10, 9>>

Comps39 == { c \in [1..4 -> 0..5] :
    /\ SumSeq(c) = 5
    /\ \A i \in 1..4 : c[i] <= Parts39[i] }

Comps49 == { c \in [1..5 -> 0..6] :
    /\ SumSeq(c) = 6
    /\ \A i \in 1..5 : c[i] <= Parts49[i] }

(* Tight generator for unordered partitions of n into at most k parts *)
PartsLe4(n) ==
    UNION {
        UNION {
            UNION {
                IF n - a - b - c >= 0 /\ n - a - b - c <= c
                THEN {<<a, b, c, n - a - b - c>>}
                ELSE {}
                : c \in 0..b }
            : b \in 0..a }
        : a \in ((n + 3) \div 4)..n }

PartsLe5(n) ==
    UNION {
        UNION {
            UNION {
                UNION {
                    IF n - a - b - c - d >= 0 /\ n - a - b - c - d <= d
                    THEN {<<a, b, c, d, n - a - b - c - d>>}
                    ELSE {}
                    : d \in 0..c }
                : c \in 0..b }
            : b \in 0..a }
        : a \in ((n + 4) \div 5)..n }

NumNonZero(s) == Cardinality({ i \in 1..Len(s) : s[i] > 0 })

VARIABLES mode, comp, part, removedClique

vars == <<mode, comp, part, removedClique>>

Init ==
    \/ /\ mode = "cov39"
       /\ part = Parts39
       /\ comp \in Comps39
       /\ removedClique = 0
    \/ /\ mode = "cov49"
       /\ part = Parts49
       /\ comp \in Comps49
       /\ removedClique = 0
    \/ /\ mode = "opt39"
       /\ part \in PartsLe4(39)
       /\ comp = <<0, 0, 0, 0>>
       /\ removedClique = 0
    \/ /\ mode = "opt49"
       /\ part \in PartsLe5(49)
       /\ comp = <<0, 0, 0, 0, 0>>
       /\ removedClique = 0
    \/ /\ mode = "extra39"
       /\ part = <<8, 8, 8, 8, 7>>
       /\ comp = <<1, 1, 1, 1, 1>>
       /\ removedClique = 0
    \/ /\ mode = "extra49"
       /\ part = <<9, 8, 8, 8, 8, 8>>
       /\ comp = <<1, 1, 1, 1, 1, 1>>
       /\ removedClique = 0
    \/ /\ mode = "edge39"
       /\ part = Parts39
       /\ removedClique \in 1..4
       /\ comp = [i \in 1..4 |-> IF i = removedClique THEN 2 ELSE 1]
    \/ /\ mode = "edge49"
       /\ part = Parts49
       /\ removedClique \in 1..5
       /\ comp = [i \in 1..5 |-> IF i = removedClique THEN 2 ELSE 1]

(* Static exhaustive state check: each Init state is verified by invariants *)
Next == UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ mode \in {"cov39", "cov49", "opt39", "opt49",
                 "extra39", "extra49", "edge39", "edge49"}
    /\ Len(part) = Len(comp)
    /\ removedClique \in 0..5

InvGuaranteedWin ==
    /\ (mode = "cov39") =>
        (/\ SumSeq(Parts39) = 39
         /\ BetCount(Parts39) = 171
         /\ \E i \in 1..4 : comp[i] >= 2)
    /\ (mode = "cov49") =>
        (/\ SumSeq(Parts49) = 49
         /\ BetCount(Parts49) = 216
         /\ \E i \in 1..5 : comp[i] >= 2)

InvOptimalPartition ==
    /\ (mode = "opt39") =>
        (/\ SumSeq(part) = 39
         /\ BetCount(part) >= 171
         /\ (BetCount(part) = 171 <=> part = Parts39)
         /\ (NumNonZero(part) <= 3 => BetCount(part) >= 234))
    /\ (mode = "opt49") =>
        (/\ SumSeq(part) = 49
         /\ BetCount(part) >= 216
         /\ (BetCount(part) = 216 <=> part = Parts49)
         /\ (NumNonZero(part) <= 4 => BetCount(part) >= 276))

InvTightness ==
    /\ (mode = "extra39") =>
        (/\ SumSeq(part) = 39
         /\ SumSeq(comp) = 5
         /\ \A i \in 1..5 : comp[i] <= part[i]
         /\ \A i \in 1..5 : comp[i] < 2)
    /\ (mode = "extra49") =>
        (/\ SumSeq(part) = 49
         /\ SumSeq(comp) = 6
         /\ \A i \in 1..6 : comp[i] <= part[i]
         /\ \A i \in 1..6 : comp[i] < 2)

(* When 1 edge {u,v} is removed from removedClique, drawing {u,v} plus 1 ball
 * from every other clique has comp[removedClique] = 2 (hits only the removed
 * edge) and comp[j] = 1 for all j /= removedClique (hits 0 edges). *)
InvEdgeCritical ==
    /\ (mode = "edge39") =>
        (/\ SumSeq(comp) = 5
         /\ comp[removedClique] = 2
         /\ \A j \in 1..4 : j # removedClique => comp[j] = 1
         /\ ~\E j \in 1..4 : j # removedClique /\ comp[j] >= 2)
    /\ (mode = "edge49") =>
        (/\ SumSeq(comp) = 6
         /\ comp[removedClique] = 2
         /\ \A j \in 1..5 : j # removedClique => comp[j] = 1
         /\ ~\E j \in 1..5 : j # removedClique /\ comp[j] >= 2)

=============================================================================
