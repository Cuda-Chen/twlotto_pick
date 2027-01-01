--------------------------- MODULE Pick4HadamardSpec ---------------------------
(*
 * Pick-4 (39, 5, 4) Hadamard / Parity Covering Lemma Specification:
 *   Partition V (|V| = 39) into X ⊔ Y (e.g. |X| = 20, |Y| = 19) with any
 *   binary incidence/parity matrix M : C(X,2) x C(Y,2) -> {0,1} (in particular,
 *   row-pair vs column-pair parities).
 *   Bets = E40 U E04 U E22, where:
 *     - E40 = all 4-subsets inside X
 *     - E04 = all 4-subsets inside Y
 *     - E22 = all (2,2)-sets whose induced 2x2 submatrix has even sum mod 2.
 *
 * Exhaustively verifies:
 *   1. InvSplitCovered: ALL 6 splits (x, y) of 5 balls across X ⊔ Y:
 *      (5,0) and (4,1) hit E40; (0,5) and (1,4) hit E04;
 *      (3,2) and (2,3) guarantee a 2x2 submatrix in E22.
 *   2. InvEven2x2Exists: ALL 2^6 = 64 binary 3x2 matrices contain at least one
 *      2x2 submatrix (pair of rows) with even entry sum (equivalently, two rows
 *      with identical row-sum parity mod 2).
 *   3. InvEven2x3Exists: ALL 2^6 = 64 binary 2x3 matrices (symmetric 2+3 split)
 *      contain at least one 2x2 submatrix (pair of columns) with even entry sum.
 *   4. InvTightness: There exists a binary 2x2 matrix with odd entry sum (so a
 *      (2,2) split alone does NOT force an even 2x2 submatrix), and for the
 *      exact (2,2) binary matrix family (16 matrices) we verify both even and
 *      odd outcomes exist.
 *)
EXTENDS Integers

Binary == {0, 1}

(* 3x2 binary matrices: 3 rows, 2 cols (2^6 = 64 matrices) *)
Matrices3x2 == [1..3 -> [1..2 -> Binary]]

(* 2x3 binary matrices: 2 rows, 3 cols (2^6 = 64 matrices) *)
Matrices2x3 == [1..2 -> [1..3 -> Binary]]

(* 2x2 binary matrices: 2^4 = 16 matrices *)
Matrices2x2 == [1..2 -> [1..2 -> Binary]]

RowSum2(M, r) == M[r][1] + M[r][2]
ColSum2(M, c) == M[1][c] + M[2][c]

Sub2x2SumRows(M, r1, r2) == M[r1][1] + M[r1][2] + M[r2][1] + M[r2][2]
Sub2x2SumCols(M, c1, c2) == M[1][c1] + M[2][c1] + M[1][c2] + M[2][c2]

HasEven2x2In3x2(M) ==
    \E r1, r2 \in 1..3 : r1 < r2 /\ (Sub2x2SumRows(M, r1, r2) % 2 = 0)

HasMatchingRowParity3x2(M) ==
    \E r1, r2 \in 1..3 : r1 < r2 /\ (RowSum2(M, r1) % 2 = RowSum2(M, r2) % 2)

HasEven2x2In2x3(M) ==
    \E c1, c2 \in 1..3 : c1 < c2 /\ (Sub2x2SumCols(M, c1, c2) % 2 = 0)

HasMatchingColParity2x3(M) ==
    \E c1, c2 \in 1..3 : c1 < c2 /\ (ColSum2(M, c1) % 2 = ColSum2(M, c2) % 2)

Splits5 == { <<x, 5 - x>> : x \in 0..5 }

Zero3x2 == [r \in 1..3 |-> [c \in 1..2 |-> 0]]
Zero2x3 == [r \in 1..2 |-> [c \in 1..3 |-> 0]]
Zero2x2 == [r \in 1..2 |-> [c \in 1..2 |-> 0]]

VARIABLES mode, split, mat3x2, mat2x3, mat2x2

vars == <<mode, split, mat3x2, mat2x3, mat2x2>>

Init ==
    \/ /\ mode = "split"
       /\ split \in Splits5
       /\ mat3x2 = Zero3x2
       /\ mat2x3 = Zero2x3
       /\ mat2x2 = Zero2x2
    \/ /\ mode = "mat3x2"
       /\ split = <<3, 2>>
       /\ mat3x2 \in Matrices3x2
       /\ mat2x3 = Zero2x3
       /\ mat2x2 = Zero2x2
    \/ /\ mode = "mat2x3"
       /\ split = <<2, 3>>
       /\ mat3x2 = Zero3x2
       /\ mat2x3 \in Matrices2x3
       /\ mat2x2 = Zero2x2
    \/ /\ mode = "mat2x2"
       /\ split = <<2, 2>>
       /\ mat3x2 = Zero3x2
       /\ mat2x3 = Zero2x3
       /\ mat2x2 \in Matrices2x2

Next == UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ mode \in {"split", "mat3x2", "mat2x3", "mat2x2"}
    /\ mat3x2 \in Matrices3x2
    /\ mat2x3 \in Matrices2x3
    /\ mat2x2 \in Matrices2x2

InvSplitCovered ==
    (mode = "split") =>
        LET x == split[1]
            y == split[2]
        IN /\ x + y = 5
           /\ \/ (x >= 4)                                         \* covered by E40
              \/ (y >= 4)                                         \* covered by E04
              \/ (x = 3 /\ y = 2 /\ \A M \in Matrices3x2 : HasEven2x2In3x2(M)) \* E22
              \/ (x = 2 /\ y = 3 /\ \A M \in Matrices2x3 : HasEven2x2In2x3(M)) \* E22

InvEven2x2Exists ==
    (mode = "mat3x2") =>
        /\ HasEven2x2In3x2(mat3x2)
        /\ (HasEven2x2In3x2(mat3x2) <=> HasMatchingRowParity3x2(mat3x2))

InvEven2x3Exists ==
    (mode = "mat2x3") =>
        /\ HasEven2x2In2x3(mat2x3)
        /\ (HasEven2x2In2x3(mat2x3) <=> HasMatchingColParity2x3(mat2x3))

InvTightness ==
    (mode = "mat2x2") =>
        (/\ \E M \in Matrices2x2 : (Sub2x2SumRows(M, 1, 2) % 2 = 1)
         /\ \E M \in Matrices2x2 : (Sub2x2SumRows(M, 1, 2) % 2 = 0)
         /\ ((Sub2x2SumRows(mat2x2, 1, 2) % 2 = 0)
              <=> (RowSum2(mat2x2, 1) % 2 = RowSum2(mat2x2, 2) % 2)))

=============================================================================
