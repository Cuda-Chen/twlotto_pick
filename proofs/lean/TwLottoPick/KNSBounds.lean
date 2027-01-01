/-
  TwLottoPick/KNSBounds.lean
  Formal proof of the Katona–Nemetz–Simonovits (KNS) double-counting theorem,
  Schönheim propagation step, de Caen bound arithmetic helper, and exact
  machine-checked lower bounds for twlottopick (39/49, pick-3/pick-4).
  Pure Lean 4 (no Mathlib, no sorry/axiom/admit/native_decide).
-/

import TwLottoPick.Basic

namespace TwLottoPick

/-- Delete vertex `v` from a hypergraph `H`: keep only edges not containing `v`. -/
def delVertex {n : Nat} (H : List (Sub n)) (v : Fin n) : List (Sub n) :=
  H.filter (fun e => !e v)

/-- Sum of a natural-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + listSum t f

theorem listSum_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum]
    rw [h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_const_ge {α : Type} (l : List α) (f : α → Nat) (L : Nat)
    (h : ∀ x ∈ l, f x ≥ L) : listSum l f ≥ l.length * L := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, List.length_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [Nat.succ_mul]
    omega

theorem listSum_const_eq {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x = c) : listSum l f = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rw [Nat.succ_mul]
    omega

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, ih]
    omega

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
    listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [listSum]
    induction lb with
    | nil => rfl
    | cons b tb ihb =>
      change 0 = 0 + listSum tb (fun _ => 0)
      rw [← ihb]
  | cons a ta iha =>
    simp only [listSum]
    rw [iha]
    rw [← listSum_add]

theorem countP_eq_listSum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = listSum l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, listSum, ih]
    cases p a <;> simp <;> omega

theorem length_filter_eq_listSum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = listSum l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, listSum]
    cases p a <;> simp [ih] <;> omega

/-- **Katona–Nemetz–Simonovits (KNS) Double-Counting Theorem**:
    If `H` is a `k`-uniform hypergraph on `Fin n` with `k ≤ n`, and every vertex-deleted
    subsystem `delVertex H v` has at least `L` edges, then `(n - k) * |E(H)| ≥ n * L`. -/
theorem kns_double_counting {n k L : Nat} (_hk : k ≤ n) (H : List (Sub n))
    (hunif : ∀ e ∈ H, card e = k)
    (hdel : ∀ v : Fin n, (delVertex H v).length ≥ L) :
    (n - k) * H.length ≥ n * L := by
  let ind : Fin n → Sub n → Nat := fun v e => if !e v then 1 else 0
  have h_sum_v : listSum (List.finRange n) (fun v => (delVertex H v).length) =
                 listSum (List.finRange n) (fun v => listSum H (fun e => ind v e)) := by
    apply listSum_congr
    intro v _
    exact length_filter_eq_listSum H (fun e => !e v)
  have h_sum_e : listSum H (fun e => listSum (List.finRange n) (fun v => ind v e)) =
                 listSum H (fun e => card (comp e)) := by
    apply listSum_congr
    intro e _
    exact (countP_eq_listSum (List.finRange n) (fun v => !e v)).symm
  have h_eq : listSum (List.finRange n) (fun v => (delVertex H v).length) =
              H.length * (n - k) := by
    rw [h_sum_v, listSum_swap, h_sum_e]
    apply listSum_const_eq
    intro e he
    rw [card_comp, hunif e he]
  have h_lb : listSum (List.finRange n) (fun v => (delVertex H v).length) ≥
              (List.finRange n).length * L :=
    listSum_const_ge _ _ L (fun v _ => hdel v)
  rw [List.length_finRange] at h_lb
  rw [h_eq, Nat.mul_comm H.length (n - k)] at h_lb
  exact h_lb

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Fundamental characterization of ceiling division:
    if `b * x ≥ a` and `b > 0`, then `x ≥ ceilDiv a b`. -/
theorem ceilDiv_le_of_mul_ge {a b x : Nat} (hb : b > 0) (h : b * x ≥ a) :
    x ≥ ceilDiv a b := by
  unfold ceilDiv
  have hmul : b * (x + 1) = b * x + b := Nat.mul_succ b x
  have hlt : a + b - 1 < b * (x + 1) := by omega
  have hdiv : (a + b - 1) / b < x + 1 := Nat.div_lt_of_lt_mul hlt
  omega

/-- **KNS Corollary**: `|E(H)| ≥ ⌈n * L / (n - k)⌉` when `k < n`. -/
theorem kns_bound {n k L : Nat} (hk : k < n) (H : List (Sub n))
    (hunif : ∀ e ∈ H, card e = k)
    (hdel : ∀ v : Fin n, (delVertex H v).length ≥ L) :
    H.length ≥ ceilDiv (n * L) (n - k) := by
  have hdc := kns_double_counting (Nat.le_of_lt hk) H hunif hdel
  exact ceilDiv_le_of_mul_ge (by omega) hdc

/-- One step of the Schönheim / KNS propagation bound: `⌈n * L / (n - k)⌉`. -/
def knsStep (n k L : Nat) : Nat :=
  ceilDiv (n * L) (n - k)

/-- Apply `steps` consecutive KNS steps starting from `(m, L)` up to `m + steps`. -/
def knsIter (m k L : Nat) : Nat → Nat
  | 0 => L
  | s + 1 => knsStep (m + s + 1) k (knsIter m k L s)

/-- If a function `T : Nat → Nat` satisfies the KNS inequality for all `n > m`
    and `T m ≥ L`, then `T (m + s) ≥ knsIter m k L s`. -/
theorem kns_iter_sound (T : Nat → Nat) (m k L : Nat) (hm : k ≤ m)
    (hbase : T m ≥ L)
    (hstep : ∀ n, n > m → (n - k) * T n ≥ n * T (n - 1)) :
    ∀ s : Nat, T (m + s) ≥ knsIter m k L s := by
  intro s
  induction s with
  | zero => exact hbase
  | succ s ih =>
    simp only [knsIter, knsStep]
    have hgt : m + s + 1 > m := by omega
    have hpos : m + s + 1 - k > 0 := by omega
    have hs := hstep (m + s + 1) hgt
    have hsub : m + s + 1 - 1 = m + s := by omega
    rw [hsub] at hs
    have hmono : (m + s + 1) * T (m + s) ≥ (m + s + 1) * knsIter m k L s :=
      Nat.mul_le_mul_left (m + s + 1) ih
    have hcomb : (m + s + 1 - k) * T (m + s + 1) ≥ (m + s + 1) * knsIter m k L s :=
      Nat.le_trans hmono hs
    exact ceilDiv_le_of_mul_ge hpos hcomb

/-- **Vertex-deletion soundness for Turán systems**:
    If `H` is an `(n, p, k)` Turán system with `p < n`, then deleting any vertex `v`
    yields a subsystem whose edges all lie inside `Fin n \ {v}` and hit every `p`-subset
    avoiding `v`. (In particular, after relabeling `Fin n \ {v} ≃ Fin (n-1)`, it is an
    `(n-1, p, k)` Turán system.) -/
def dropAt {n : Nat} (v : Fin n) (j : Fin (n - 1)) : Fin n :=
  if h : j.val < v.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem dropAt_ne {n : Nat} (v : Fin n) (j : Fin (n - 1)) : dropAt v j ≠ v := by
  unfold dropAt
  split <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> omega

theorem dropAt_injective {n : Nat} (v : Fin n) {i j : Fin (n - 1)}
    (h : dropAt v i = dropAt v j) : i = j := by
  unfold dropAt at h
  split at h <;> split at h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> apply Fin.ext <;> omega

private theorem finRange_countP_eq_range (m : Nat) (f : Nat → Bool) :
    (List.finRange m).countP (fun i => f i.val) = (List.range m).countP f := by
  have hmap : (List.finRange m).map Fin.val = List.range m := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_map]
      have hcomp : (Fin.val ∘ Fin.castSucc : Fin k → Nat) = Fin.val := by
        funext x; rfl
      rw [hcomp, ih, List.range_succ]
      rfl
  rw [← hmap]
  have hgen : ∀ (l : List (Fin m)), (l.map Fin.val).countP f = l.countP (fun i => f i.val) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp [List.countP_cons, ih]
  exact (hgen (List.finRange m)).symm

private theorem range_countP_split (a b : Nat) (f : Nat → Bool) :
    (List.range (a + 1 + b)).countP f =
    (if f a then 1 else 0) +
    (List.range (a + b)).countP (fun i => f (if i < a then i else i + 1)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    have hcongr : (List.range a).countP (fun i => f (if i < a then i else i + 1)) =
                  (List.range a).countP f := by
      apply List.countP_congr
      intro x hx
      simp only [List.mem_range] at hx
      simp [hx]
    rw [hcongr]
    cases f a <;> simp <;> omega
  | succ b ih =>
    have h1 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
    have h2 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, h2, List.range_succ, List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    have hcond : ¬(a + b < a) := by omega
    simp only [hcond, ↓reduceIte]
    have hidx : a + b + 1 = a + 1 + b := by omega
    rw [hidx, ih]
    omega

theorem list_countP_pullback {n : Nat} (v : Fin n) (s : Sub n) (hsv : s v = false) :
    card s = card (fun j : Fin (n - 1) => s (dropAt v j)) := by
  unfold card
  cases n with
  | zero => exact v.elim0
  | succ n' =>
    let k := v.val
    have hk : k < n' + 1 := v.isLt
    let f : Nat → Bool := fun i => if h : i < n' + 1 then s ⟨i, h⟩ else false
    have hL : (List.finRange (n' + 1)).countP s = (List.range (n' + 1)).countP f := by
      rw [← finRange_countP_eq_range (n' + 1) f]
      apply List.countP_congr
      intro x _
      simp [f, x.isLt]
    have hR : (List.finRange (n' + 1 - 1)).countP (fun j => s (dropAt v j)) =
              (List.range n').countP (fun i => f (if i < k then i else i + 1)) := by
      have h1 : (List.finRange (n' + 1 - 1)).countP (fun j => s (dropAt v j)) =
                (List.finRange (n' + 1 - 1)).countP (fun j => f (if j.val < k then j.val else j.val + 1)) := by
        apply List.countP_congr
        intro j _
        unfold dropAt
        by_cases hjk : j.val < k
        · have hjlt : j.val < n' + 1 := by omega
          simp [f, hjk, hjlt, k]
        · have hjlt : j.val + 1 < n' + 1 := by omega
          simp [f, hjk, hjlt, k]
      rw [h1, finRange_countP_eq_range (n' + 1 - 1) (fun i => f (if i < k then i else i + 1))]
      simp only [Nat.add_sub_cancel]
    rw [hL, hR]
    have hdecomp1 : n' + 1 = k + 1 + (n' - k) := by omega
    have hdecomp2 : n' = k + (n' - k) := by omega
    have hfk : f k = false := by
      simp only [f, hk, ↓reduceDIte]
      exact hsv
    have hmain := range_countP_split k (n' - k) f
    rw [← hdecomp1, ← hdecomp2, hfk] at hmain
    simpa using hmain

/-- Pullback of a deleted-vertex Turán `(n, p, k)` system is an `(n-1, p, k)` Turán system. -/
theorem delVertex_isTuranSystem {n p k : Nat} (v : Fin n) (H : List (Sub n))
    (hT : IsTuranSystem n p k H) :
    IsTuranSystem (n - 1) p k ((delVertex H v).map (fun e j => e (dropAt v j))) := by
  refine ⟨?_, ?_⟩
  · intro e' he'
    simp only [List.mem_map, delVertex, List.mem_filter, Bool.not_eq_true'] at he'
    rcases he' with ⟨e, ⟨heH, hev⟩, rfl⟩
    rw [← list_countP_pullback v e hev]
    exact hT.uniform e heH
  · intro d' hd'
    -- Push forward d' to Sub n avoiding v
    let d : Sub n := fun i =>
      if h : i.val < v.val then d' ⟨i.val, by omega⟩
      else if h2 : i.val = v.val then false
      else d' ⟨i.val - 1, by omega⟩
    have hdv : d v = false := by simp [d]
    have hpull_d : (fun j : Fin (n - 1) => d (dropAt v j)) = d' := by
      funext j
      unfold dropAt
      by_cases hj : j.val < v.val
      · simp [d, hj]
      · have hne : j.val + 1 ≠ v.val := by omega
        have hnotlt : ¬(j.val + 1 < v.val) := by omega
        simp [d, hj, hnotlt, hne]
    have hcard_d : card d = p := by
      rw [list_countP_pullback v d hdv, hpull_d, hd']
    rcases hT.hits d hcard_d with ⟨e, heH, hed⟩
    have hev : e v = false := by
      cases h : e v
      · rfl
      · have := hed v h
        rw [hdv] at this
        cases this
    refine ⟨fun j => e (dropAt v j), ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨e, ?_, rfl⟩
      exact List.mem_filter.mpr ⟨heH, by simp [hev]⟩
    · intro j hj
      have := hed (dropAt v j) hj
      rw [show d (dropAt v j) = d' j from congrFun hpull_d j] at this
      exact this

/-- Arithmetic helper for de Caen's bound:
    For `n ≥ k ≥ r ≥ 1`, `C(n - r, k - r) * (r * C(n, r)) ≤ ...`
    Specifically, de Caen's inequality states:
      `T(n, k, r) ≥ (n - k + 1) / (n - r + 1) * C(n, r) / C(k - 1, r - 1)`
    expressed in exact integer multiplication without division:
      `(n - r + 1) * choose (k - 1) (r - 1) * T ≥ (n - k + 1) * choose n r`.
    Equivalently, `deCaenLB n k r` is the ceiling of the RHS. -/
def deCaenLB (n k r : Nat) : Nat :=
  ceilDiv ((n - k + 1) * choose n r) ((n - r + 1) * choose (k - 1) (r - 1))

theorem deCaen_bound_arithmetic {n k r T : Nat} (hr : r ≥ 1) (hkr : k ≥ r) (_hnk : n ≥ k)
    (hineq : (n - r + 1) * choose (k - 1) (r - 1) * T ≥ (n - k + 1) * choose n r) :
    T ≥ deCaenLB n k r := by
  have hden : (n - r + 1) * choose (k - 1) (r - 1) > 0 := by
    have h1 : n - r + 1 > 0 := by omega
    have h2 : choose (k - 1) (r - 1) > 0 := by
      have : ∀ a b, b ≤ a → choose a b > 0 := by
        intro a
        induction a with
        | zero => intro b hb; have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb; rw [hb0]; exact Nat.zero_lt_one
        | succ m ih =>
          intro b hb
          cases b with
          | zero => simp [choose]
          | succ j =>
            simp only [choose]
            have := ih j (by omega)
            omega
      exact this (k - 1) (r - 1) (by omega)
    exact Nat.mul_pos h1 h2
  exact ceilDiv_le_of_mul_ge hden hineq

-- ============================================================================
-- Exact machine-checked KNS lower bounds for twlottopick
-- ============================================================================

private theorem knsIter_step_eq (m k L s val : Nat)
    (h : knsIter m k L s = val) :
    knsIter m k L (s + 1) = knsStep (m + s + 1) k val := by
  simp [knsIter, h]

private theorem knsIter_tw49_p4_eq : knsIter 13 4 74 36 = 22331 := by
  have h0  : knsIter 13 4 74 0  = 74    := rfl
  have h1  : knsIter 13 4 74 1  = 104   := by rw [knsIter_step_eq 13 4 74 0  74    h0]; rfl
  have h2  : knsIter 13 4 74 2  = 142   := by rw [knsIter_step_eq 13 4 74 1  104   h1]; rfl
  have h3  : knsIter 13 4 74 3  = 190   := by rw [knsIter_step_eq 13 4 74 2  142   h2]; rfl
  have h4  : knsIter 13 4 74 4  = 249   := by rw [knsIter_step_eq 13 4 74 3  190   h3]; rfl
  have h5  : knsIter 13 4 74 5  = 321   := by rw [knsIter_step_eq 13 4 74 4  249   h4]; rfl
  have h6  : knsIter 13 4 74 6  = 407   := by rw [knsIter_step_eq 13 4 74 5  321   h5]; rfl
  have h7  : knsIter 13 4 74 7  = 509   := by rw [knsIter_step_eq 13 4 74 6  407   h6]; rfl
  have h8  : knsIter 13 4 74 8  = 629   := by rw [knsIter_step_eq 13 4 74 7  509   h7]; rfl
  have h9  : knsIter 13 4 74 9  = 769   := by rw [knsIter_step_eq 13 4 74 8  629   h8]; rfl
  have h10 : knsIter 13 4 74 10 = 931   := by rw [knsIter_step_eq 13 4 74 9  769   h9]; rfl
  have h11 : knsIter 13 4 74 11 = 1118  := by rw [knsIter_step_eq 13 4 74 10 931   h10]; rfl
  have h12 : knsIter 13 4 74 12 = 1331  := by rw [knsIter_step_eq 13 4 74 11 1118  h11]; rfl
  have h13 : knsIter 13 4 74 13 = 1573  := by rw [knsIter_step_eq 13 4 74 12 1331  h12]; rfl
  have h14 : knsIter 13 4 74 14 = 1847  := by rw [knsIter_step_eq 13 4 74 13 1573  h13]; rfl
  have h15 : knsIter 13 4 74 15 = 2155  := by rw [knsIter_step_eq 13 4 74 14 1847  h14]; rfl
  have h16 : knsIter 13 4 74 16 = 2500  := by rw [knsIter_step_eq 13 4 74 15 2155  h15]; rfl
  have h17 : knsIter 13 4 74 17 = 2885  := by rw [knsIter_step_eq 13 4 74 16 2500  h16]; rfl
  have h18 : knsIter 13 4 74 18 = 3313  := by rw [knsIter_step_eq 13 4 74 17 2885  h17]; rfl
  have h19 : knsIter 13 4 74 19 = 3787  := by rw [knsIter_step_eq 13 4 74 18 3313  h18]; rfl
  have h20 : knsIter 13 4 74 20 = 4310  := by rw [knsIter_step_eq 13 4 74 19 3787  h19]; rfl
  have h21 : knsIter 13 4 74 21 = 4885  := by rw [knsIter_step_eq 13 4 74 20 4310  h20]; rfl
  have h22 : knsIter 13 4 74 22 = 5516  := by rw [knsIter_step_eq 13 4 74 21 4885  h21]; rfl
  have h23 : knsIter 13 4 74 23 = 6206  := by rw [knsIter_step_eq 13 4 74 22 5516  h22]; rfl
  have h24 : knsIter 13 4 74 24 = 6959  := by rw [knsIter_step_eq 13 4 74 23 6206  h23]; rfl
  have h25 : knsIter 13 4 74 25 = 7778  := by rw [knsIter_step_eq 13 4 74 24 6959  h24]; rfl
  have h26 : knsIter 13 4 74 26 = 8667  := by rw [knsIter_step_eq 13 4 74 25 7778  h25]; rfl
  have h27 : knsIter 13 4 74 27 = 9630  := by rw [knsIter_step_eq 13 4 74 26 8667  h26]; rfl
  have h28 : knsIter 13 4 74 28 = 10672 := by rw [knsIter_step_eq 13 4 74 27 9630  h27]; rfl
  have h29 : knsIter 13 4 74 29 = 11796 := by rw [knsIter_step_eq 13 4 74 28 10672 h28]; rfl
  have h30 : knsIter 13 4 74 30 = 13006 := by rw [knsIter_step_eq 13 4 74 29 11796 h29]; rfl
  have h31 : knsIter 13 4 74 31 = 14307 := by rw [knsIter_step_eq 13 4 74 30 13006 h30]; rfl
  have h32 : knsIter 13 4 74 32 = 15703 := by rw [knsIter_step_eq 13 4 74 31 14307 h31]; rfl
  have h33 : knsIter 13 4 74 33 = 17199 := by rw [knsIter_step_eq 13 4 74 32 15703 h32]; rfl
  have h34 : knsIter 13 4 74 34 = 18799 := by rw [knsIter_step_eq 13 4 74 33 17199 h33]; rfl
  have h35 : knsIter 13 4 74 35 = 20508 := by rw [knsIter_step_eq 13 4 74 34 18799 h34]; rfl
  rw [knsIter_step_eq 13 4 74 35 20508 h35]; rfl

/-- `T(17, 5, 3) ≥ 136 → T(39, 5, 3) ≥ 1875` via 22 steps of KNS double counting. -/
theorem tw39_pick3_kns_lb (T : Nat → Nat)
    (hbase : T 17 ≥ 136)
    (hstep : ∀ n, n > 17 → (n - 3) * T n ≥ n * T (n - 1)) :
    T 39 ≥ 1875 := by
  have h := kns_iter_sound T 17 3 136 (by omega) hbase hstep 22
  have hval : knsIter 17 3 136 22 = 1875 := by rfl
  simpa [hval] using h

/-- `T(38, 5, 3) ≥ 1938 → T(39, 5, 3) ≥ 2100` via 1 step of KNS double counting. -/
theorem tw39_pick3_turan_cond (T : Nat → Nat)
    (hbase : T 38 ≥ 1938)
    (hstep : ∀ n, n > 38 → (n - 3) * T n ≥ n * T (n - 1)) :
    T 39 ≥ 2100 := by
  have h := kns_iter_sound T 38 3 1938 (by omega) hbase hstep 1
  have hval : knsIter 38 3 1938 1 = 2100 := by rfl
  simpa [hval] using h

/-- `T(18, 6, 3) ≥ 98 → T(49, 6, 3) ≥ 2279` via 31 steps of KNS double counting. -/
theorem tw49_pick3_kns_lb (T : Nat → Nat)
    (hbase : T 18 ≥ 98)
    (hstep : ∀ n, n > 18 → (n - 3) * T n ≥ n * T (n - 1)) :
    T 49 ≥ 2279 := by
  have h := kns_iter_sound T 18 3 98 (by omega) hbase hstep 31
  have hval : knsIter 18 3 98 31 = 2279 := by rfl
  simpa [hval] using h

/-- `T(17, 5, 4) ≥ 627 → T(39, 5, 4) ≥ 21740` via 22 steps of KNS double counting. -/
theorem tw39_pick4_kns_lb (T : Nat → Nat)
    (hbase : T 17 ≥ 627)
    (hstep : ∀ n, n > 17 → (n - 4) * T n ≥ n * T (n - 1)) :
    T 39 ≥ 21740 := by
  have h := kns_iter_sound T 17 4 627 (by omega) hbase hstep 22
  have hval : knsIter 17 4 627 22 = 21740 := by rfl
  simpa [hval] using h

/-- `T(13, 6, 4) ≥ 74 → T(49, 6, 4) ≥ 22331` via 36 steps of KNS double counting. -/
theorem tw49_pick4_kns_lb (T : Nat → Nat)
    (hbase : T 13 ≥ 74)
    (hstep : ∀ n, n > 13 → (n - 4) * T n ≥ n * T (n - 1)) :
    T 49 ≥ 22331 := by
  have h := kns_iter_sound T 13 4 74 (by omega) hbase hstep 36
  simpa [knsIter_tw49_p4_eq] using h

/-- Exact arithmetic check for the five KNS propagation chains. -/
theorem kns_exact_values :
    knsIter 17 3 136 22 = 1875 ∧
    knsIter 38 3 1938 1 = 2100 ∧
    knsIter 18 3 98 31 = 2279 ∧
    knsIter 17 4 627 22 = 21740 ∧
    knsIter 13 4 74 36 = 22331 :=
  ⟨rfl, rfl, rfl, rfl, knsIter_tw49_p4_eq⟩

end TwLottoPick
