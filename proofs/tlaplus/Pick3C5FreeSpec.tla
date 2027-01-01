--------------------------- MODULE Pick3C5FreeSpec ---------------------------
(*
 * Pick-3 C5-Free Graph Ramsey Specification:
 *   For any simple graph G on V, placing bets on all triangles K_3 and
 *   anti-triangles \overline{K_3} (monochromatic triangles in (G, \overline{G}))
 *   covers every 5-vertex draw iff G has no induced C_5.
 *
 * Exhaustively verifies:
 *   1. InvRamseyC5: Over ALL 2^10 = 1024 labelled simple graphs on 5 vertices,
 *      G has neither K_3 nor \overline{K_3} <=> G is isomorphic to C_5
 *      <=> every vertex of G has degree 2.
 *   2. InvC5Count: Exactly 12 of the 1024 labelled 5-vertex graphs are C_5.
 *   3. InvC5Prime: C_5 has NO nontrivial module of size 2, 3, or 4 (so any
 *      blow-up/substitution of C5-free graphs can only form an induced C_5
 *      from 5 vertices in 1 single cell or 5 distinct cells).
 *   4. InvGrid3x3C5Free: All C(9,5) = 126 5-cell subsets of the 3x3 Rook's
 *      grid graph (K_3 □ K_3) AND its complement contain NO induced C_5.
 *   5. InvCellTypeNoC5: All C(5+9-1, 8) = 1287 5-vertex cell-multiplicity
 *      vectors on the 3x3 grid cells introduce NO induced C_5 under
 *      composition of arbitrary C5-free cell graphs.
 *)
EXTENDS Integers, Sequences, FiniteSets

V == 1..5
Edges5 == { e \in SUBSET V : Cardinality(e) = 2 }
AllGraphs5 == SUBSET Edges5

Adj(G, u, v) == {u, v} \in G

HasK3(G) ==
    \E a, b, c \in V :
        /\ a < b /\ b < c
        /\ Adj(G, a, b) /\ Adj(G, b, c) /\ Adj(G, a, c)

HasInd3(G) ==
    \E a, b, c \in V :
        /\ a < b /\ b < c
        /\ ~Adj(G, a, b) /\ ~Adj(G, b, c) /\ ~Adj(G, a, c)

Deg(G, v) == Cardinality({ u \in V : u # v /\ Adj(G, u, v) })

IsEveryDeg2(G) == \A v \in V : Deg(G, v) = 2

CanonicalC5 == { {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 1} }

(* Bijections 1..5 -> 1..5 *)
Perms5 == { f \in [V -> V] : \A u, v \in V : u # v => f[u] # f[v] }

(* Explicit graph isomorphism to C_5 via a permutation of 1..5 *)
IsIsomorphicToC5(G) ==
    /\ Cardinality(G) = 5
    /\ \E f \in Perms5 :
        \A u, v \in V : u < v => (Adj(G, u, v) <=> {f[u], f[v]} \in CanonicalC5)

(* A subset M is a module of CanonicalC5 iff all vertices in M have identical
 * adjacency to every vertex outside M. *)
IsModuleInC5(M) ==
    \A x \in (V \ M) :
        (\A u \in M : {u, x} \in CanonicalC5) \/
        (\A u \in M : {u, x} \notin CanonicalC5)

NontrivialSubsets5 == { M \in SUBSET V : Cardinality(M) \in {2, 3, 4} }

(* 3x3 Rook's grid graph K_3 □ K_3 on cells 1..9:
 * row(i) = (i - 1) \div 3, col(i) = (i - 1) % 3 *)
Cells == 1..9
CellRow(i) == (i - 1) \div 3
CellCol(i) == (i - 1) % 3
RookAdj(i, j) == i # j /\ (CellRow(i) = CellRow(j) \/ CellCol(i) = CellCol(j))
CompRookAdj(i, j) == i # j /\ ~RookAdj(i, j)

Subsets5Of9 == { S \in SUBSET Cells : Cardinality(S) = 5 }

HasInducedC5On5(S, IsAdj(_,_)) ==
    \A u \in S : Cardinality({ v \in S : v # u /\ IsAdj(u, v) }) = 2

(* Weak compositions of 5 into 9 cells: C(13, 8) = 1287 *)
Comps5In9 ==
    LET RECURSIVE Gen(_, _)
        Gen(rem, k) ==
            IF k = 1 THEN { <<rem>> }
            ELSE UNION {
                { <<x>> \o tail : tail \in Gen(rem - x, k - 1) }
                : x \in 0..rem }
    IN Gen(5, 9)

SuppCells(c) == { i \in Cells : c[i] > 0 }

VARIABLES mode, graph5, modSet, cellSet, cellComp

vars == <<mode, graph5, modSet, cellSet, cellComp>>

Init ==
    \/ /\ mode = "ramsey"
       /\ graph5 \in AllGraphs5
       /\ modSet = {}
       /\ cellSet = {}
       /\ cellComp = <<>>
    \/ /\ mode = "summary"
       /\ graph5 = CanonicalC5
       /\ modSet = {}
       /\ cellSet = {}
       /\ cellComp = <<>>
    \/ /\ mode = "c5_prime"
       /\ graph5 = CanonicalC5
       /\ modSet \in NontrivialSubsets5
       /\ cellSet = {}
       /\ cellComp = <<>>
    \/ /\ mode = "grid3x3_rook"
       /\ graph5 = {}
       /\ modSet = {}
       /\ cellSet \in Subsets5Of9
       /\ cellComp = <<>>
    \/ /\ mode = "grid3x3_comp"
       /\ graph5 = {}
       /\ modSet = {}
       /\ cellSet \in Subsets5Of9
       /\ cellComp = <<>>
    \/ /\ mode = "cell_type"
       /\ graph5 = {}
       /\ modSet = {}
       /\ cellSet = {}
       /\ cellComp \in Comps5In9

Next == UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ mode \in {"ramsey", "summary", "c5_prime",
                 "grid3x3_rook", "grid3x3_comp", "cell_type"}
    /\ graph5 \subseteq Edges5
    /\ modSet \subseteq V
    /\ cellSet \subseteq Cells

InvRamseyC5 ==
    (mode = "ramsey") =>
        LET r33Free == ~HasK3(graph5) /\ ~HasInd3(graph5)
        IN /\ (r33Free <=> IsIsomorphicToC5(graph5))
           /\ (r33Free <=> IsEveryDeg2(graph5))

InvC5Count ==
    (mode = "summary") =>
        (/\ Cardinality(Edges5) = 10
         /\ Cardinality(AllGraphs5) = 1024
         /\ Cardinality({ g \in AllGraphs5 : ~HasK3(g) /\ ~HasInd3(g) }) = 12
         /\ Cardinality({ g \in AllGraphs5 : IsEveryDeg2(g) }) = 12
         /\ Cardinality({ g \in AllGraphs5 : IsIsomorphicToC5(g) }) = 12)

InvC5Prime ==
    (mode = "c5_prime") => ~IsModuleInC5(modSet)

InvGrid3x3C5Free ==
    /\ (mode = "grid3x3_rook") => ~HasInducedC5On5(cellSet, RookAdj)
    /\ (mode = "grid3x3_comp") => ~HasInducedC5On5(cellSet, CompRookAdj)

(* Every 5-vertex selection across 3x3 grid cells falls into one of 3 cases:
 *  - 1 cell (mult 5): lies inside one C5-free cell graph => no induced C5
 *  - 2..4 cells (some mult in {2,3,4}): cell is a nontrivial module, impossible
 *    in C5 because C5 is prime (verified by InvC5Prime)
 *  - 5 distinct cells (all mult = 1): induced subgraph of K_3 □ K_3 (or comp),
 *    neither of which contains an induced C5 (verified by InvGrid3x3C5Free). *)
InvCellTypeNoC5 ==
    (mode = "cell_type") =>
        LET s == SuppCells(cellComp)
            k == Cardinality(s)
        IN \/ (k = 1 /\ \E i \in s : cellComp[i] = 5)
           \/ (k \in {2, 3, 4} /\ \E i \in s : cellComp[i] \in {2, 3, 4})
           \/ (k = 5 /\ (\A i \in s : cellComp[i] = 1)
                     /\ ~HasInducedC5On5(s, RookAdj)
                     /\ ~HasInducedC5On5(s, CompRookAdj))

=============================================================================
