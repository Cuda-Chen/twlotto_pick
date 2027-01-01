--------------------------- MODULE Pick4AG32Spec ---------------------------
(*
 * Pick-4 AG(3,2) = F_2^3 Expansion Proof Specification:
 *   8 vertices V = {0..7} representing 3-bit vectors over GF(2).
 *   The 14 affine planes are { v in F_2^3 : a . v = b } for nonzero a in 1..7
 *   and b in {0, 1}. Equivalently, a 4-subset S is a plane iff XOR(S) = 0.
 *
 * Exhaustively verifies:
 *   1. InvPlanesAG32: Exactly 14 affine planes, each of size 4, matching XOR=0.
 *   2. InvExpansionCoversAll6Draws: ALL C(6+8-1, 7) = 1716 weak compositions
 *      (c_0..c_7) of 6 balls across AG(3,2) are covered:
 *        - gamma = 1 (8): (6) covered by E_4.
 *        - gamma = 2 (140): (5,1),(4,2) by E_4; (3,3) by E_{22} (or E_{31}^opp).
 *        - gamma = 3 (560): ALL covered by E_4 U E_{31}^opp U E_{22}^same
 *          (exact parity check with par(v) = popcount(v) mod 2).
 *        - gamma = 4 (700):
 *            * 140 plane supports -> covered by the 14 affine planes E_{planes}
 *            * 224 non-plane (3,1,1,1) -> covered by E_{31}^opp (exact parity:
 *              the 3 singletons cannot all share parity with the 3-ball vertex,
 *              else the 4 points would form a parallel plane!)
 *            * 336 non-plane (2,2,1,1) -> covered by E_{22} (144 same-parity
 *              + 192 opposite-parity).
 *        - gamma = 5 (280): EVERY 5-subset contains EXACTLY 1 affine plane.
 *        - gamma = 6 (28): EVERY 6-subset contains EXACTLY 3 affine planes.
 *   3. InvEwParity: For ALL 7 nonzero linear functionals a in 1..7 and ALL 56
 *      non-edge (non-plane) 4-sets S with w = XOR(S) /= 0:
 *        - When a . w = 0 (24 non-edge 4-sets in E_w per a, 168 pairs total):
 *          S splits strictly 2+2 across H_0={v: a.v=0} and H_1={v: a.v=1},
 *          and contains BOTH an even triple (2) and an odd triple (2).
 *        - When a . w = 1 (32 non-edge 4-sets per a, 224 pairs total):
 *          S splits 3+1 or 1+3, and still contains both even and odd triples.
 *   4. InvPlanePairs: Over ALL C(14,2) = 91 unordered pairs of distinct planes:
 *        - Parallel pairs (7): |P \cap Q| = 0, |P \cup Q| = 8.
 *        - Non-parallel intersecting pairs (84): |P \cap Q| = 2, |P \cup Q| = 6
 *          (covers 6 of 8 points).
 *   5. InvSummary: Exact cardinalities across all combinatorial objects.
 *)
EXTENDS Integers, FiniteSets

V == 0..7

Bit(x, k) == (x \div (2^k)) % 2
Xor(a, b) ==
    ((Bit(a, 0) + Bit(b, 0)) % 2)
  + 2 * ((Bit(a, 1) + Bit(b, 1)) % 2)
  + 4 * ((Bit(a, 2) + Bit(b, 2)) % 2)

Dot(a, b) ==
    (Bit(a, 0) * Bit(b, 0)
   + Bit(a, 1) * Bit(b, 1)
   + Bit(a, 2) * Bit(b, 2)) % 2

(* Standard parity: a = 7 = (1,1,1), i.e., popcount(v) mod 2 *)
Par(v) == Dot(7, v)

(* XOR of all elements in a finite subset S of V *)
RECURSIVE XorSet(_)
XorSet(S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE v \in S : TRUE
         IN Xor(x, XorSet(S \ {x}))

RECURSIVE SumFunc(_, _)
SumFunc(f, k) == IF k < 0 THEN 0 ELSE f[k] + SumFunc(f, k - 1)

Planes == { { v \in V : Dot(a, v) = b } : a \in 1..7, b \in {0, 1} }

Subsets4 == { S \in SUBSET V : Cardinality(S) = 4 }
NonPlanes4 == Subsets4 \ Planes

PlanePairs == { P \in SUBSET Planes : Cardinality(P) = 2 }

(* Weak compositions of 6 across 8 vertices (0..7): C(13, 7) = 1716 *)
Comps6of8 ==
    UNION {
        UNION {
            UNION {
                UNION {
                    UNION {
                        UNION {
                            UNION {
                                IF 6 - c0 - c1 - c2 - c3 - c4 - c5 - c6 >= 0
                                THEN { [i \in V |->
                                        IF i = 0 THEN c0
                                        ELSE IF i = 1 THEN c1
                                        ELSE IF i = 2 THEN c2
                                        ELSE IF i = 3 THEN c3
                                        ELSE IF i = 4 THEN c4
                                        ELSE IF i = 5 THEN c5
                                        ELSE IF i = 6 THEN c6
                                        ELSE 6 - c0 - c1 - c2 - c3 - c4 - c5 - c6] }
                                ELSE {}
                                : c6 \in 0..(6 - c0 - c1 - c2 - c3 - c4 - c5) }
                            : c5 \in 0..(6 - c0 - c1 - c2 - c3 - c4) }
                        : c4 \in 0..(6 - c0 - c1 - c2 - c3) }
                    : c3 \in 0..(6 - c0 - c1 - c2) }
                : c2 \in 0..(6 - c0 - c1) }
            : c1 \in 0..(6 - c0) }
        : c0 \in 0..6 }

Supp(c) == { v \in V : c[v] > 0 }
PlanesInside(S) == { P \in Planes : P \subseteq S }
TriplesIn(S) == { T \in SUBSET S : Cardinality(T) = 3 }

ZeroComp == [v \in V |-> 0]

VARIABLES mode, comp, planePair, funcA, nonPlane

vars == <<mode, comp, planePair, funcA, nonPlane>>

Init ==
    \/ /\ mode = "comp6"
       /\ comp \in Comps6of8
       /\ planePair = {}
       /\ funcA = 7
       /\ nonPlane = {}
    \/ /\ mode = "plane_pairs"
       /\ comp = ZeroComp
       /\ planePair \in PlanePairs
       /\ funcA = 7
       /\ nonPlane = {}
    \/ /\ mode = "ew_parity"
       /\ comp = ZeroComp
       /\ planePair = {}
       /\ funcA \in 1..7
       /\ nonPlane \in NonPlanes4
    \/ /\ mode = "summary"
       /\ comp = ZeroComp
       /\ planePair = {}
       /\ funcA = 7
       /\ nonPlane = {}

Next == UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ mode \in {"comp6", "plane_pairs", "ew_parity", "summary"}
    /\ funcA \in 1..7
    /\ planePair \subseteq Planes
    /\ nonPlane \subseteq V

InvPlanesAG32 ==
    (mode = "summary") =>
        (/\ Cardinality(Planes) = 14
         /\ \A P \in Planes : Cardinality(P) = 4
         /\ Planes = { S \in Subsets4 : XorSet(S) = 0 }
         /\ Cardinality(NonPlanes4) = 56)

InvExpansionCoversAll6Draws ==
    (mode = "comp6") =>
        LET S == Supp(comp)
            g == Cardinality(S)
            hasE4 == \E u \in S : comp[u] >= 4
            hasE31Opp == \E u, v \in S : comp[u] >= 3 /\ comp[v] >= 1 /\ Par(u) # Par(v)
            hasE22Same == \E u, v \in S : u < v /\ comp[u] >= 2 /\ comp[v] >= 2 /\ Par(u) = Par(v)
            hasE22Any == \E u, v \in S : u < v /\ comp[u] >= 2 /\ comp[v] >= 2
            nPlanes == Cardinality(PlanesInside(S))
        IN /\ SumFunc(comp, 7) = 6
           /\ CASE g = 1 -> hasE4
                [] g = 2 -> (hasE4 \/ hasE22Any)
                [] g = 3 -> (hasE4 \/ hasE31Opp \/ hasE22Same)
                [] g = 4 ->
                    IF S \in Planes
                    THEN nPlanes = 1
                    ELSE IF \E u \in S : comp[u] = 3
                         THEN hasE31Opp
                         ELSE hasE22Any
                [] g = 5 -> nPlanes = 1
                [] g = 6 -> nPlanes = 3

InvEwParity ==
    (mode = "ew_parity") =>
        LET w == XorSet(nonPlane)
            c0 == Cardinality({ v \in nonPlane : Dot(funcA, v) = 0 })
            c1 == Cardinality({ v \in nonPlane : Dot(funcA, v) = 1 })
            evenTriples == Cardinality({ T \in TriplesIn(nonPlane) : Dot(funcA, XorSet(T)) = 0 })
            oddTriples == Cardinality({ T \in TriplesIn(nonPlane) : Dot(funcA, XorSet(T)) = 1 })
        IN /\ w # 0
           /\ c0 + c1 = 4
           /\ evenTriples + oddTriples = 4
           /\ (Dot(funcA, w) = 0 =>
                (c0 = 2 /\ c1 = 2 /\ evenTriples = 2 /\ oddTriples = 2))
           /\ (Dot(funcA, w) = 1 =>
                (((c0 = 3 /\ c1 = 1) \/ (c0 = 1 /\ c1 = 3))
                 /\ evenTriples >= 1 /\ oddTriples >= 1))

InvPlanePairs ==
    (mode = "plane_pairs") =>
        LET P == CHOOSE x \in planePair : TRUE
            Q == CHOOSE y \in planePair : y # P
            inter == Cardinality(P \cap Q)
            uni == Cardinality(P \cup Q)
        IN \/ (inter = 0 /\ uni = 8)   \* parallel pair (7 total)
           \/ (inter = 2 /\ uni = 6)   \* distinct non-parallel pair (84 total)

InvSummary ==
    (mode = "summary") =>
        LET parPairs == { pair \in PlanePairs :
                LET P == CHOOSE x \in pair : TRUE
                    Q == CHOOSE y \in pair : y # P
                IN (P \cap Q) = {} }
            intPairs == PlanePairs \ parPairs
            ewSet(a) == { S \in NonPlanes4 : Dot(a, XorSet(S)) = 0 }
        IN /\ Cardinality(PlanePairs) = 91
           /\ Cardinality(parPairs) = 7
           /\ Cardinality(intPairs) = 84
           /\ \A a \in 1..7 : Cardinality(ewSet(a)) = 24
           /\ Cardinality(Comps6of8) = 1716

=============================================================================
