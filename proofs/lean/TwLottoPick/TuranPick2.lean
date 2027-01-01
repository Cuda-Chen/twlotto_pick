/-
  TwLottoPick/TuranPick2.lean
  Constructive optimal partitions for 39-pick-2 (171) and 49-pick-2 (216),
  and full formal proof of Turán's Theorem (Lower Bound AND Uniqueness!)
  for simple graphs on `Fin n` with independence number `≤ α`, specialized to:
    - `tw39_pick2_optimal`
    - `tw39_pick2_unique`
    - `tw49_pick2_optimal`
    - `tw49_pick2_unique`
  Pure Lean 4 (no Mathlib, no sorry/axiom/admit/native_decide).
-/

import TwLottoPick.Basic

namespace TwLottoPick

-- ============================================================================
-- Helper lemmas for `card`, `Sub`, and `listSum`
-- ============================================================================

private def pSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + pSum t f

private theorem pSum_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : pSum l f = pSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [pSum, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem pSum_add {α : Type} (l : List α) (f g : α → Nat) :
    pSum l (fun x => f x + g x) = pSum l f + pSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [pSum, ih]; omega

private theorem pSum_zero {α : Type} (l : List α) : pSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pSum, ih]

private theorem pSum_ge {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≥ g x) : pSum l f ≥ pSum l g := by
  induction l with
  | nil => simp [pSum]
  | cons a t ih =>
    simp only [pSum]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem pSum_eq_of_ge_and_eq {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, g x ≤ f x) (heq : pSum l f = pSum l g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [pSum] at heq
    have ha := hle a (List.mem_cons_self ..)
    have ht := pSum_ge t f g (fun x hx => hle x (List.mem_cons_of_mem a hx))
    have ha_eq : f a = g a := by omega
    have ht_eq : pSum t f = pSum t g := by omega
    intro x hx
    cases hx with
    | head => exact ha_eq
    | tail _ hxt => exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ht_eq x hxt

private theorem pSum_const {α : Type} (l : List α) (c : Nat) :
    pSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [pSum]
  | cons a t ih => simp only [pSum, List.length_cons, ih, Nat.succ_mul]; omega

private theorem pSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    pSum la (fun a => pSum lb (fun b => f a b)) =
    pSum lb (fun b => pSum la (fun a => f a b)) := by
  induction la with
  | nil => simp only [pSum]; exact (pSum_zero lb).symm
  | cons a ta iha =>
    simp only [pSum, iha, ← pSum_add]

private theorem countP_eq_pSum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = pSum l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, pSum, ih]
    cases p a <;> simp <;> omega

private theorem pSum_split_bool {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    pSum l f =
    pSum l (fun x => if p x then f x else 0) +
    pSum l (fun x => if !p x then f x else 0) := by
  rw [← pSum_add]
  apply pSum_congr
  intro x _
  cases p x <;> simp

private theorem exists_min_on {α : Type} (l : List α) (p : α → Bool) (f : α → Nat)
    (hne : ∃ x ∈ l, p x = true) :
    ∃ v ∈ l, p v = true ∧ ∀ u ∈ l, p u = true → f v ≤ f u := by
  induction l with
  | nil =>
    rcases hne with ⟨x, hx, _⟩
    cases hx
  | cons a t ih =>
    by_cases hpa : p a = true
    · by_cases ht : ∃ x ∈ t, p x = true
      · rcases ih ht with ⟨v, hvt, hpv, hmin⟩
        by_cases hfa : f a ≤ f v
        · refine ⟨a, List.mem_cons_self .., hpa, ?_⟩
          intro u hu hpu
          cases hu with
          | head => exact Nat.le_refl _
          | tail _ hut => exact Nat.le_trans hfa (hmin u hut hpu)
        · refine ⟨v, List.mem_cons_of_mem a hvt, hpv, ?_⟩
          intro u hu hpu
          cases hu with
          | head => omega
          | tail _ hut => exact hmin u hut hpu
      · refine ⟨a, List.mem_cons_self .., hpa, ?_⟩
        intro u hu hpu
        cases hu with
        | head => exact Nat.le_refl _
        | tail _ hut => exact absurd ⟨u, hut, hpu⟩ ht
    · have ht : ∃ x ∈ t, p x = true := by
        rcases hne with ⟨x, hx, hpx⟩
        cases hx with
        | head => exact absurd hpx hpa
        | tail _ hxt => exact ⟨x, hxt, hpx⟩
      rcases ih ht with ⟨v, hvt, hpv, hmin⟩
      refine ⟨v, List.mem_cons_of_mem a hvt, hpv, ?_⟩
      intro u hu hpu
      cases hu with
      | head => exact absurd hpu hpa
      | tail _ hut => exact hmin u hut hpu

private theorem card_pos_iff {n : Nat} (s : Sub n) :
    card s > 0 ↔ ∃ v : Fin n, s v = true := by
  unfold card
  have : ∀ (l : List (Fin n)), l.countP s > 0 ↔ ∃ v ∈ l, s v = true := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons]
      cases h : s a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [ih]
        constructor
        · rintro ⟨v, hvt, hsv⟩; exact ⟨v, List.mem_cons_of_mem a hvt, hsv⟩
        · rintro ⟨v, hv, hsv⟩
          cases hv with
          | head => simp [h] at hsv
          | tail _ hvt => exact ⟨v, hvt, hsv⟩
      · simp only [↓reduceIte]
        constructor
        · intro _; exact ⟨a, List.mem_cons_self .., h⟩
        · intro _; omega
  rw [this]
  constructor
  · rintro ⟨v, _, hsv⟩; exact ⟨v, hsv⟩
  · rintro ⟨v, hsv⟩; exact ⟨v, List.mem_finRange v, hsv⟩

private theorem card_eq_zero_iff {n : Nat} (s : Sub n) :
    card s = 0 ↔ ∀ v : Fin n, s v = false := by
  constructor
  · intro h v
    cases hv : s v
    · rfl
    · have := (card_pos_iff s).mpr ⟨v, hv⟩
      omega
  · intro h
    cases hc : card s with
    | zero => rfl
    | succ k =>
      have ⟨v, hv⟩ := (card_pos_iff s).mp (by omega)
      rw [h v] at hv
      cases hv

private theorem card_insert_eq {n : Nat} (s : Sub n) (v : Fin n) (hv : s v = false) :
    card (fun u => s u || decide (u = v)) = card s + 1 := by
  unfold card
  have hsingle : (List.finRange n).countP (fun u => decide (u = v)) = 1 := by
    have hmem : v ∈ List.finRange n := List.mem_finRange v
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have : ∀ (l : List (Fin n)), l.Nodup → v ∈ l → l.countP (fun u => decide (u = v)) = 1 := by
      intro l hnd hm
      induction l with
      | nil => cases hm
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.countP_cons]
        by_cases hav : a = v
        · subst hav
          simp only [decide_true, ↓reduceIte]
          have h0 : t.countP (fun u => decide (u = a)) = 0 := by
            rw [List.countP_eq_zero]
            intro x hxt
            simp only [decide_eq_true_eq]
            intro hxa
            subst hxa
            exact hnd.1 hxt
          omega
        · have hvt : v ∈ t := by
            cases hm with
            | head => exact absurd rfl hav
            | tail _ h => exact h
          simp [hav, ih hnd.2 hvt]
    exact this (List.finRange n) hnd hmem
  rw [countP_eq_pSum, countP_eq_pSum]
  rw [countP_eq_pSum] at hsingle
  have heq : pSum (List.finRange n) (fun u => if (s u || decide (u = v)) then 1 else 0) =
             pSum (List.finRange n) (fun u => if s u then 1 else 0) +
             pSum (List.finRange n) (fun u => if decide (u = v) then 1 else 0) := by
    rw [← pSum_add]
    apply pSum_congr
    intro u _
    by_cases huv : u = v
    · subst huv; simp [hv]
    · simp [huv]
  rw [heq, hsingle]

private theorem card_split {n : Nat} (V : Sub n) (p : Fin n → Bool) :
    card V = card (fun u => V u && p u) + card (fun u => V u && !p u) := by
  unfold card
  rw [countP_eq_pSum, countP_eq_pSum, countP_eq_pSum, ← pSum_add]
  apply pSum_congr
  intro u _
  cases V u <;> cases p u <;> simp

-- ============================================================================
-- Simple Graphs, Independence Number, and Cliques
-- ============================================================================

/-- A simple undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj    : Fin n → Fin n → Bool
  irrefl : ∀ u : Fin n, adj u u = false
  symm   : ∀ u v : Fin n, adj u v = adj v u

/-- Degree of vertex `u` inside vertex subset `V`. -/
def degOn {n : Nat} (G : SimpleGraph n) (V : Sub n) (u : Fin n) : Nat :=
  (List.finRange n).countP (fun v => V v && G.adj u v)

/-- Twice the number of edges of `G` induced on `V`: `∑_{u ∈ V} deg_V(u)`. -/
def twiceEdgesOn {n : Nat} (G : SimpleGraph n) (V : Sub n) : Nat :=
  pSum (List.finRange n) (fun u => if V u then degOn G V u else 0)

/-- Number of edges of `G` induced on `V`. -/
def edgeCountOn {n : Nat} (G : SimpleGraph n) (V : Sub n) : Nat :=
  twiceEdgesOn G V / 2

/-- Full vertex set `Fin n`. -/
def fullSub (n : Nat) : Sub n := fun _ => true

/-- Total edge count of `G` on `Fin n`. -/
def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  edgeCountOn G (fullSub n)

/-- Twice the total edge count of `G` on `Fin n`. -/
def twiceEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  twiceEdgesOn G (fullSub n)

/-- `twiceEdges G` equals the `List.foldr` sum of vertex degrees. -/
theorem twiceEdges_eq_foldr {n : Nat} (G : SimpleGraph n) :
    twiceEdges G = (List.finRange n).foldr (fun u acc => degOn G (fullSub n) u + acc) 0 := by
  unfold twiceEdges twiceEdgesOn
  have hgen : ∀ (l : List (Fin n)),
      pSum l (fun u => if fullSub n u then degOn G (fullSub n) u else 0) =
      l.foldr (fun u acc => degOn G (fullSub n) u + acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [pSum, List.foldr_cons]
      rw [show (if fullSub n a = true then degOn G (fullSub n) a else 0) = degOn G (fullSub n) a from rfl, ih]
  exact hgen (List.finRange n)

/-- `s` is an independent set in `G`. -/
def IsIndepSet {n : Nat} (G : SimpleGraph n) (s : Sub n) : Prop :=
  ∀ u v : Fin n, s u = true → s v = true → u ≠ v → G.adj u v = false

/-- `G` restricted to `V` has independence number `≤ α` (no independent set of size `α + 1`). -/
def HasAlphaLeOn {n : Nat} (G : SimpleGraph n) (V : Sub n) (α : Nat) : Prop :=
  ∀ s : Sub n, Subset s V → IsIndepSet G s → card s ≤ α

/-- `G` has independence number `≤ α`. -/
def HasAlphaLe {n : Nat} (G : SimpleGraph n) (α : Nat) : Prop :=
  HasAlphaLeOn G (fullSub n) α

/-- `C` is a clique in `G`. -/
def IsClique {n : Nat} (G : SimpleGraph n) (C : Sub n) : Prop :=
  ∀ u v : Fin n, C u = true → C v = true → u ≠ v → G.adj u v = true

/-- `G` restricted to `V` is a disjoint union of `α` cliques with sizes in `sizes`
    (with no edges between distinct cliques, and union equal to `V`). -/
structure CliquePartition {n : Nat} (G : SimpleGraph n) (V : Sub n) (cliques : List (Sub n)) : Prop where
  cover    : ∀ u : Fin n, V u = true ↔ ∃ C ∈ cliques, C u = true
  disjoint : ∀ u : Fin n, cliques.countP (fun C => C u) ≤ 1
  isClique : ∀ C ∈ cliques, IsClique G C
  noCross  : ∀ C₁ ∈ cliques, ∀ C₂ ∈ cliques, C₁ ≠ C₂ →
             ∀ u v : Fin n, C₁ u = true → C₂ v = true → G.adj u v = false

/-- Turán's exact formula for the minimum edge count of an `n`-vertex graph with `α(G) ≤ α`:
    `T(n, α+1, 2) = q * n - (q * (q + 1) / 2) * α`, where `q = n / α`. -/
def turanEdges (n α : Nat) : Nat :=
  let q := n / α
  q * n - (q * (q + 1) / 2) * α

/-- Twice Turán's exact formula (avoids integer division):
    `2 * T(n, α+1, 2) = 2 * q * n - q * (q + 1) * α`. -/
def twiceTuranEdges (n α : Nat) : Nat :=
  let q := n / α
  2 * q * n - q * (q + 1) * α

/-- `q * (q + 1)` is always even. -/
theorem mul_succ_even (q : Nat) : 2 * (q * (q + 1) / 2) = q * (q + 1) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      have h1 : (k + 1) * (k + 2) = (k + 1) * (k + 1) + (k + 1) := Nat.mul_succ (k + 1) (k + 1)
      have h2 : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := Nat.succ_mul k (k + 1)
      omega
    rw [this]
    omega

theorem two_mul_turanEdges (n α : Nat) : 2 * turanEdges n α = twiceTuranEdges n α := by
  unfold turanEdges twiceTuranEdges
  dsimp only
  have hev := mul_succ_even (n / α)
  have h1 : 2 * ((n / α) * (n / α + 1) / 2 * α) = (n / α) * (n / α + 1) * α := by
    rw [← Nat.mul_assoc, hev]
  have h2 : 2 * ((n / α) * n) = 2 * (n / α) * n := by rw [Nat.mul_assoc]
  omega

private theorem quad_diff_le (x q : Nat) (h : x ≤ q) :
    (q - x) * (q + 1 - x) + 2 * q * x = x * (x - 1) + q * (q + 1) := by
  have hgen : ∀ (d : Nat), d * (d + 1) + 2 * (x + d) * x = x * (x - 1) + (x + d) * (x + d + 1) := by
    intro d
    induction d with
    | zero =>
      cases x with
      | zero => simp
      | succ k =>
        simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.zero_add,
                   Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
        omega
    | succ d ih =>
      have h1 : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * d + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      have h2 : 2 * (x + (d + 1)) * x = 2 * (x + d) * x + 2 * x := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
      have h3 : (x + (d + 1)) * (x + (d + 1) + 1) = (x + d) * (x + d + 1) + 2 * x + 2 * d + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
  have hq : q = x + (q - x) := by omega
  have hsub : q + 1 - x = (q - x) + 1 := by omega
  rw [hsub]
  have := hgen (q - x)
  rwa [← hq] at this

private theorem quad_diff_gt (x q : Nat) (h : q + 1 ≤ x) :
    (x - q) * (x - q - 1) + 2 * q * x = x * (x - 1) + q * (q + 1) := by
  have hgen : ∀ (d : Nat), (d + 1) * d + 2 * q * (q + d + 1) = (q + d + 1) * (q + d) + q * (q + 1) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add,
                 Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      omega
    | succ d ih =>
      have h1 : (d + 1 + 1) * (d + 1) = (d + 1) * d + 2 * d + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      have h2 : 2 * q * (q + (d + 1) + 1) = 2 * q * (q + d + 1) + 2 * q := by
        simp only [Nat.mul_add, Nat.mul_one]; omega
      have h3 : (q + (d + 1) + 1) * (q + (d + 1)) = (q + d + 1) * (q + d) + 2 * q + 2 * d + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
  have hx : x = q + (x - q - 1) + 1 := by omega
  have hsub1 : x - q = (x - q - 1) + 1 := by omega
  have hsub2 : x - 1 = q + (x - q - 1) := by omega
  rw [hsub1, hsub2]
  have := hgen (x - q - 1)
  rwa [← hx] at this

/-- **Key Quadratic Convexity Lemma** (pure integer arithmetic!):
    For all `x q : Nat`,
      `x * (x - 1) + q * (q + 1) ≥ 2 * q * x`,
    with equality **if and only if** `x = q ∨ x = q + 1`. -/
theorem quad_convexity_ge (x q : Nat) :
    x * (x - 1) + q * (q + 1) ≥ 2 * q * x := by
  by_cases h1 : x ≤ q
  · have := quad_diff_le x q h1; omega
  · have := quad_diff_gt x q (by omega); omega

theorem quad_convexity_eq_iff (x q : Nat) :
    x * (x - 1) + q * (q + 1) = 2 * q * x ↔ x = q ∨ x = q + 1 := by
  constructor
  · intro h
    by_cases h1 : x ≤ q
    · by_cases hx : x = q
      · exact Or.inl hx
      · have hd := quad_diff_le x q h1
        have hpos : (q - x) * (q + 1 - x) ≥ 1 := Nat.mul_pos (by omega) (by omega)
        omega
    · by_cases hx : x = q + 1
      · exact Or.inr hx
      · have hd := quad_diff_gt x q (by omega)
        have hpos : (x - q) * (x - q - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
        omega
  · rintro (rfl | rfl)
    · have := quad_diff_le x x (Nat.le_refl x); simpa using this.symm
    · have := quad_diff_gt (q + 1) q (Nat.le_refl (q + 1)); simpa using this.symm

private theorem pSum_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    pSum l (fun x => c * f x) = c * pSum l f := by
  induction l with
  | nil => simp [pSum]
  | cons a t ih => simp only [pSum, Nat.mul_add, ih]

/-- **Sum of `x*(x-1)` over `α` parts summing to `n` is `≥ twiceTuranEdges n α`**,
    with equality iff every part is `q` or `q + 1` (where `q = n / α`). -/
theorem sum_pairs_ge_twiceTuran (xs : List Nat) (n α : Nat)
    (hlen : xs.length = α) (hsum : pSum xs id = n) :
    pSum xs (fun x => x * (x - 1)) ≥ twiceTuranEdges n α := by
  unfold twiceTuranEdges
  dsimp only
  have h1 : pSum xs (fun x => x * (x - 1) + (n / α) * (n / α + 1)) ≥
            pSum xs (fun x => 2 * (n / α) * x) :=
    pSum_ge xs _ _ (fun x _ => quad_convexity_ge x (n / α))
  rw [pSum_add, pSum_const, hlen] at h1
  have h2 : pSum xs (fun x => 2 * (n / α) * x) = 2 * (n / α) * n := by
    rw [pSum_mul_left (2 * (n / α)) xs (fun x => x)]
    have : pSum xs (fun x => x) = pSum xs id := rfl
    rw [this, hsum]
  rw [h2] at h1
  have hcomm : α * ((n / α) * (n / α + 1)) = (n / α) * (n / α + 1) * α := Nat.mul_comm _ _
  rw [hcomm] at h1
  omega

theorem sum_pairs_eq_twiceTuran_iff (xs : List Nat) (n α : Nat) (_hα : α ≥ 1)
    (hlen : xs.length = α) (hsum : pSum xs id = n) :
    pSum xs (fun x => x * (x - 1)) = twiceTuranEdges n α ↔
    ∀ x ∈ xs, x = n / α ∨ x = n / α + 1 := by
  have hge_rhs : 2 * (n / α) * n ≥ (n / α) * (n / α + 1) * α := by
    have hqα : (n / α) * α ≤ n := Nat.div_mul_le_self n α
    cases hq : n / α with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * α ≤ n := by rwa [hq] at hqα
      have h2 : 2 * (k + 1) * ((k + 1) * α) ≤ 2 * (k + 1) * n := Nat.mul_le_mul_left _ h1
      have h3 : (k + 1) * (k + 2) ≤ 2 * (k + 1) * (k + 1) := by
        have hA : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
        have hB : 2 * (k + 1) * (k + 1) = 2 * (k * k) + 4 * k + 2 := by
          have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
          rw [Nat.mul_assoc, this]; omega
        omega
      have h4 : (k + 1) * (k + 2) * α ≤ 2 * (k + 1) * (k + 1) * α := Nat.mul_le_mul_right α h3
      have h5 : 2 * (k + 1) * ((k + 1) * α) = 2 * (k + 1) * (k + 1) * α :=
        (Nat.mul_assoc (2 * (k + 1)) (k + 1) α).symm
      rw [h5] at h2
      have h6 : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := rfl
      rw [h6]
      exact Nat.le_trans h4 h2
  have h2qsum : pSum xs (fun x => 2 * (n / α) * x) = 2 * (n / α) * n := by
    rw [pSum_mul_left (2 * (n / α)) xs (fun x => x)]
    have : pSum xs (fun x => x) = pSum xs id := rfl
    rw [this, hsum]
  have hlhs_eq : pSum xs (fun x => x * (x - 1) + (n / α) * (n / α + 1)) =
                 pSum xs (fun x => x * (x - 1)) + (n / α) * (n / α + 1) * α := by
    rw [pSum_add, pSum_const, hlen, Nat.mul_comm]
  constructor
  · intro heq
    unfold twiceTuranEdges at heq
    dsimp only at heq
    have hsum_eq : pSum xs (fun x => x * (x - 1) + (n / α) * (n / α + 1)) =
                   pSum xs (fun x => 2 * (n / α) * x) := by
      rw [hlhs_eq, h2qsum]; omega
    have hall := pSum_eq_of_ge_and_eq xs
      (fun x => x * (x - 1) + (n / α) * (n / α + 1))
      (fun x => 2 * (n / α) * x)
      (fun x _ => quad_convexity_ge x (n / α))
      hsum_eq
    intro x hx
    exact (quad_convexity_eq_iff x (n / α)).mp (hall x hx)
  · intro hall
    unfold twiceTuranEdges
    dsimp only
    have hsum_eq : pSum xs (fun x => x * (x - 1) + (n / α) * (n / α + 1)) =
                   pSum xs (fun x => 2 * (n / α) * x) := by
      apply pSum_congr
      intro x hx
      exact (quad_convexity_eq_iff x (n / α)).mpr (hall x hx)
    rw [hlhs_eq, h2qsum] at hsum_eq
    omega

/-- Counting exact multiplicities of `q + 1` and `q` when all elements are in `{q, q + 1}`. -/
theorem count_balanced_sizes (xs : List Nat) (n α : Nat) (_hα : α ≥ 1)
    (hlen : xs.length = α) (hsum : pSum xs id = n)
    (hbal : ∀ x ∈ xs, x = n / α ∨ x = n / α + 1) :
    xs.countP (fun x => decide (x = n / α + 1)) = n % α ∧
    xs.countP (fun x => decide (x = n / α)) = α - n % α := by
  have hdiv : α * (n / α) + n % α = n := Nat.div_add_mod n α
  have haux : ∀ (l : List Nat), (∀ x ∈ l, x = n / α ∨ x = n / α + 1) →
      l.countP (fun x => decide (x = n / α + 1)) + l.countP (fun x => decide (x = n / α)) = l.length ∧
      pSum l id = l.length * (n / α) + l.countP (fun x => decide (x = n / α + 1)) := by
    intro l hl
    induction l with
    | nil => simp [pSum]
    | cons a t ih =>
      have ha := hl a (List.mem_cons_self ..)
      have ⟨h1, h2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons, List.length_cons, pSum, id, Nat.succ_mul]
      rcases ha with ha | ha
      · rw [ha]; simp; omega
      · rw [ha]; simp; omega
  have ⟨hcnt, hsum'⟩ := haux xs hbal
  rw [hlen] at hcnt hsum'
  rw [hsum] at hsum'
  have hmul : α * (n / α) = (n / α) * α := Nat.mul_comm α (n / α)
  omega

-- ============================================================================
-- Turán's Theorem (Lower Bound AND Uniqueness!)
-- ============================================================================

/-- Edge decomposition along a bipartition `V = S ⊔ R` (`S = V ∩ p`, `R = V \ p`):
    `twiceEdgesOn G V = ∑_{u ∈ S} deg_V(u) + ∑_{u ∈ R} deg_S(u) + twiceEdgesOn G R`. -/
theorem twiceEdgesOn_split {n : Nat} (G : SimpleGraph n) (V : Sub n) (p : Fin n → Bool) :
    let S : Sub n := fun u => V u && p u
    let R : Sub n := fun u => V u && !p u
    twiceEdgesOn G V =
    pSum (List.finRange n) (fun u => if S u then degOn G V u else 0) +
    pSum (List.finRange n) (fun u => if R u then degOn G S u else 0) +
    twiceEdgesOn G R := by
  intro S R
  unfold twiceEdgesOn
  rw [pSum_split_bool (List.finRange n) p]
  have hS : pSum (List.finRange n) (fun u => if p u then (if V u then degOn G V u else 0) else 0) =
            pSum (List.finRange n) (fun u => if S u then degOn G V u else 0) := by
    apply pSum_congr
    intro u _
    have hb : ∀ (a b : Bool) (x : Nat),
        (if b then (if a then x else 0) else 0) = (if (a && b) then x else 0) := by
      intro a b x; cases a <;> cases b <;> rfl
    exact hb (V u) (p u) (degOn G V u)
  have hR_deg : ∀ u : Fin n, degOn G V u = degOn G S u + degOn G R u := by
    intro u
    unfold degOn
    rw [countP_eq_pSum, countP_eq_pSum, countP_eq_pSum, ← pSum_add]
    apply pSum_congr
    intro v _
    have hb : ∀ (a b c : Bool),
        (if (a && c) then 1 else 0) =
        (if ((a && b) && c) then 1 else 0) + (if ((a && !b) && c) then 1 else 0) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    exact hb (V v) (p v) (G.adj u v)
  have hR : pSum (List.finRange n) (fun u => if !p u then (if V u then degOn G V u else 0) else 0) =
            pSum (List.finRange n) (fun u => if R u then degOn G S u else 0) +
            pSum (List.finRange n) (fun u => if R u then degOn G R u else 0) := by
    rw [← pSum_add]
    apply pSum_congr
    intro u _
    have hb : ∀ (a b : Bool) (x y z : Nat), x = y + z →
        (if !b then (if a then x else 0) else 0) =
        (if (a && !b) then y else 0) + (if (a && !b) then z else 0) := by
      intro a b x y z h; cases a <;> cases b <;> simp [h]
    exact hb (V u) (p u) (degOn G V u) (degOn G S u) (degOn G R u) (hR_deg u)
  rw [hS, hR, Nat.add_assoc]

/-- `S` has no edges to `R` iff `∀ u ∈ R, degOn G S u = 0`. -/
theorem degOn_zero_iff {n : Nat} (G : SimpleGraph n) (S : Sub n) (u : Fin n) :
    degOn G S u = 0 ↔ ∀ v : Fin n, S v = true → G.adj u v = false := by
  unfold degOn
  rw [List.countP_eq_zero]
  constructor
  · intro h v hSv
    have := h v (List.mem_finRange v)
    simp only [hSv, Bool.true_and] at this
    cases hadj : G.adj u v
    · rfl
    · simp [hadj] at this
  · intro h v _
    cases hSv : S v
    · simp
    · simp [h v hSv]

/-- A subset `S` with `degOn G S u = |S| - 1` for every `u ∈ S` is a clique. -/
theorem isClique_of_degOn_eq {n : Nat} (G : SimpleGraph n) (S : Sub n)
    (hdeg : ∀ u : Fin n, S u = true → degOn G S u = card S - 1) :
    IsClique G S := by
  intro u v hSu hSv huv
  cases hadj : G.adj u v
  · exfalso
    -- Every neighbor of u in S is in S \ {u, v}, which has size at most card S - 2!
    have hle : degOn G S u ≤ card (fun w => S w && !(decide (w = u) || decide (w = v))) := by
      unfold degOn card
      rw [countP_eq_pSum, countP_eq_pSum]
      apply pSum_ge
      intro w _
      by_cases hwu : w = u
      · rw [hwu]; simp [G.irrefl u]
      · by_cases hwv : w = v
        · rw [hwv]; simp [hadj]
        · simp only [hwu, hwv, decide_false, Bool.or_false, Bool.not_false, Bool.and_true]
          cases hSw : S w <;> cases hAw : G.adj u w <;> simp
    have hcard_drop : card (fun w => S w && !(decide (w = u) || decide (w = v))) + 2 = card S := by
      let S1 : Sub n := fun w => S w && !decide (w = u)
      have hS1_u : S1 u = false := by simp [S1]
      have hS1_v : S1 v = true := by simp [S1, hSv, Ne.symm huv]
      have h1 : card (fun w => S1 w || decide (w = u)) = card S1 + 1 := card_insert_eq S1 u hS1_u
      have hS1_eq : (fun w => S1 w || decide (w = u)) = S := by
        funext w
        by_cases hwu : w = u
        · subst hwu; simp [S1, hSu]
        · simp [S1, hwu]
      rw [hS1_eq] at h1
      let S2 : Sub n := fun w => S1 w && !decide (w = v)
      have hS2_v : S2 v = false := by simp [S2]
      have h2 : card (fun w => S2 w || decide (w = v)) = card S2 + 1 := card_insert_eq S2 v hS2_v
      have hS2_eq : (fun w => S2 w || decide (w = v)) = S1 := by
        funext w
        by_cases hwv : w = v
        · subst hwv; simp [S2, hS1_v]
        · simp [S2, hwv]
      rw [hS2_eq] at h2
      have hS2_same : S2 = (fun w => S w && !(decide (w = u) || decide (w = v))) := by
        funext w
        simp only [S2, S1]
        by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [hwu, hwv]
      rw [hS2_same] at h2
      omega
    have := hdeg u hSu
    omega
  · rfl

/-- If `C` is a clique in `G`, then every `u ∈ C` has `degOn G C u = card C - 1`. -/
theorem degOn_of_isClique {n : Nat} (G : SimpleGraph n) (C : Sub n)
    (hC : IsClique G C) (u : Fin n) (hu : C u = true) :
    degOn G C u = card C - 1 := by
  let C' : Sub n := fun w => C w && !decide (w = u)
  have h1 : degOn G C u = card C' := by
    unfold degOn card
    rw [countP_eq_pSum, countP_eq_pSum]
    apply pSum_congr
    intro w _
    by_cases hwu : w = u
    · subst hwu; simp [C', G.irrefl w]
    · simp only [C', hwu, decide_false, Bool.not_false, Bool.and_true]
      cases hCw : C w
      · simp
      · simp [hC u w hu hCw (Ne.symm hwu)]
  have h2 : card (fun w => C' w || decide (w = u)) = card C' + 1 :=
    card_insert_eq C' u (by simp [C'])
  have h3 : (fun w => C' w || decide (w = u)) = C := by
    funext w
    by_cases hwu : w = u
    · subst hwu; simp [C', hu]
    · simp [C', hwu]
  rw [h3] at h2
  omega

/-- For any clique `C`, `twiceEdgesOn G C = card C * (card C - 1)`. -/
theorem twiceEdgesOn_of_isClique {n : Nat} (G : SimpleGraph n) (C : Sub n)
    (hC : IsClique G C) : twiceEdgesOn G C = card C * (card C - 1) := by
  unfold twiceEdgesOn
  have heq : pSum (List.finRange n) (fun u => if C u then degOn G C u else 0) =
             pSum (List.finRange n) (fun u => if C u then card C - 1 else 0) := by
    apply pSum_congr
    intro u _
    cases hu : C u
    · simp
    · simp [degOn_of_isClique G C hC u hu]
  rw [heq]
  have hmul : ∀ (l : List (Fin n)) (c : Nat),
      pSum l (fun u => if C u then c else 0) = l.countP C * c := by
    intro l c
    induction l with
    | nil => simp [pSum]
    | cons a t ih =>
      simp only [pSum, List.countP_cons, ih]
      cases C a <;> simp [Nat.succ_mul] <;> omega
  exact hmul (List.finRange n) (card C - 1)

/-- For any `CliquePartition G V cliques`, `twiceEdgesOn G V = ∑ C ∈ cliques, |C| * (|C| - 1)`. -/
theorem twiceEdgesOn_of_partition {n : Nat} (G : SimpleGraph n) (V : Sub n)
    (cliques : List (Sub n)) (hp : CliquePartition G V cliques) :
    twiceEdgesOn G V = pSum cliques (fun C => card C * (card C - 1)) ∧
    pSum cliques card = card V := by
  have hdeg_eq : ∀ u : Fin n, V u = true →
      ∀ C ∈ cliques, C u = true → degOn G V u = degOn G C u := by
    intro u _ C hC hCu
    unfold degOn
    rw [countP_eq_pSum, countP_eq_pSum]
    apply pSum_congr
    intro v _
    cases hCv : C v
    · simp only [Bool.false_and]
      cases hVv : V v
      · simp
      · rcases (hp.cover v).mp hVv with ⟨C₂, hC₂, hC₂v⟩
        have hne : C ≠ C₂ := fun h => by subst h; rw [hCv] at hC₂v; cases hC₂v
        simp [hp.noCross C hC C₂ hC₂ hne u v hCu hC₂v]
    · have hVv : V v = true := (hp.cover v).mpr ⟨C, hC, hCv⟩
      simp [hVv]
  have hswap_card : pSum cliques card = card V := by
    unfold card
    have : pSum cliques (fun C => (List.finRange n).countP C) =
           pSum (List.finRange n) (fun u => cliques.countP (fun C => C u)) := by
      have h1 : pSum cliques (fun C => (List.finRange n).countP C) =
                pSum cliques (fun C => pSum (List.finRange n) (fun u => if C u then 1 else 0)) :=
        pSum_congr cliques _ _ (fun C _ => countP_eq_pSum _ _)
      rw [h1, pSum_swap]
      exact pSum_congr _ _ _ (fun u _ => (countP_eq_pSum _ _).symm)
    rw [this, countP_eq_pSum]
    apply pSum_congr
    intro u _
    have hle := hp.disjoint u
    cases hVu : V u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro C hC
      cases hCu : C u
      · simp
      · have := (hp.cover u).mpr ⟨C, hC, hCu⟩
        rw [hVu] at this
        cases this
    · simp only [↓reduceIte]
      rcases (hp.cover u).mp hVu with ⟨C, hC, hCu⟩
      have hpos : cliques.countP (fun C => C u) ≥ 1 := by
        rw [countP_eq_pSum]
        have : ∀ (l : List (Sub n)), C ∈ l → pSum l (fun X => if X u then 1 else 0) ≥ 1 := by
          intro l hm
          induction l with
          | nil => cases hm
          | cons a t ih =>
            simp only [pSum]
            cases hm with
            | head => simp [hCu]
            | tail _ hmt => have := ih hmt; omega
        exact this cliques hC
      omega
  have hswap_edges : twiceEdgesOn G V = pSum cliques (fun C => card C * (card C - 1)) := by
    have h1 : pSum cliques (fun C => card C * (card C - 1)) =
              pSum cliques (fun C => pSum (List.finRange n) (fun u => if C u then degOn G C u else 0)) := by
      apply pSum_congr
      intro C hC
      exact (twiceEdgesOn_of_isClique G C (hp.isClique C hC)).symm
    rw [h1, pSum_swap]
    unfold twiceEdgesOn
    apply pSum_congr
    intro u _
    cases hVu : V u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      rw [show (0 : Nat) = pSum cliques (fun _ => 0) from (pSum_zero cliques).symm]
      apply pSum_congr
      intro C hC
      cases hCu : C u
      · rw [pSum_zero]
        simp
      · exfalso
        have := (hp.cover u).mpr ⟨C, hC, hCu⟩
        rw [hVu] at this; cases this
    · simp only [↓reduceIte]
      rcases (hp.cover u).mp hVu with ⟨C0, hC0, hC0u⟩
      have hle := hp.disjoint u
      -- Evaluate sum over cliques: only C0 contributes
      have heval : ∀ (l : List (Sub n)), l.countP (fun X => X u) ≤ 1 →
          ∀ (x0 : Sub n), x0 ∈ l → x0 u = true →
          pSum l (fun C => if C u then degOn G C u else 0) = degOn G x0 u := by
        intro l hcl x0 hx0 hx0u
        induction l with
        | nil => cases hx0
        | cons a t ih =>
          simp only [List.countP_cons] at hcl
          simp only [pSum]
          cases hx0 with
          | head =>
            simp only [hx0u, ↓reduceIte] at hcl ⊢
            have h0 : pSum t (fun C => if C u then degOn G C u else 0) = 0 := by
              calc pSum t (fun C => if C u then degOn G C u else 0)
                _ = pSum t (fun _ => 0) := by
                  apply pSum_congr
                  intro C hC
                  have hzero : t.countP (fun X => X u) = 0 := by omega
                  rw [List.countP_eq_zero] at hzero
                  cases hCu : C u
                  · simp
                  · exfalso; have := hzero C hC; simp [hCu] at this
                _ = 0 := pSum_zero t
            omega
          | tail _ hxt =>
            cases hau : a u
            · simp only [hau, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
              rw [Nat.zero_add]
              exact ih (by omega) hxt
            · simp only [hau, ↓reduceIte] at hcl
              exfalso
              have hpos : t.countP (fun X => X u) ≥ 1 := by
                rw [countP_eq_pSum]
                have : ∀ (ls : List (Sub n)), x0 ∈ ls → pSum ls (fun X => if X u then 1 else 0) ≥ 1 := by
                  intro ls hm; induction ls with
                  | nil => cases hm
                  | cons y ty ihy =>
                    simp only [pSum]
                    cases hm with
                    | head => simp [hx0u]
                    | tail _ hmt => have := ihy hmt; omega
                exact this t hxt
              omega
      rw [heval cliques hle C0 hC0 hC0u]
      exact hdeg_eq u hVu C0 hC0 hC0u
  exact ⟨hswap_edges, hswap_card⟩

/-- **Core Turán Structural Theorem (by induction on `α`)**:
    For any simple graph `G` on `Fin n`, any subset `V : Sub n`, and any `α : Nat`:
    if `G[V]` has independence number `≤ α`, then there exists a list of `α` disjoint
    cliques partitioning `V` whose sum of `c * (c - 1)` is `≤ twiceEdgesOn G V`, AND
    equality `twiceEdgesOn G V = ∑ c * (c - 1)` implies the partition is an exact
    `CliquePartition` (no cross edges, every part is a clique!). -/
theorem turan_clique_reduction {n : Nat} (G : SimpleGraph n) :
    ∀ (α : Nat) (V : Sub n), HasAlphaLeOn G V α →
      ∃ (cliques : List (Sub n)),
        cliques.length = α ∧
        pSum cliques card = card V ∧
        twiceEdgesOn G V ≥ pSum cliques (fun C => card C * (card C - 1)) ∧
        (twiceEdgesOn G V = pSum cliques (fun C => card C * (card C - 1)) →
          CliquePartition G V cliques) := by
  intro α
  induction α with
  | zero =>
    intro V hα
    have hV0 : card V = 0 := by
      cases hcV : card V with
      | zero => rfl
      | succ k =>
        exfalso
        have ⟨v, hv⟩ := (card_pos_iff V).mp (by omega)
        let sv : Sub n := fun u => decide (u = v)
        have hsub : Subset sv V := by
          intro u hu
          simp only [sv, decide_eq_true_eq] at hu
          subst hu; exact hv
        have hind : IsIndepSet G sv := by
          intro a b ha hb hab
          simp only [sv, decide_eq_true_eq] at ha hb
          subst ha; subst hb; exact absurd rfl hab
        have hcard_sv : card sv = 1 := by
          have := card_insert_eq (fun _ => false) v rfl
          have heq : (fun u : Fin n => false || decide (u = v)) = sv := by
            funext u; simp [sv]
          have h0 : card (fun _ : Fin n => false) = 0 := (card_eq_zero_iff _).mpr (fun _ => rfl)
          rw [heq, h0] at this; exact this
        have := hα sv hsub hind
        omega
    refine ⟨[], rfl, ?_, by simp [pSum], ?_⟩
    · simp [pSum, hV0]
    · intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u; constructor
        · intro hu; have := (card_eq_zero_iff V).mp hV0 u; rw [this] at hu; cases hu
        · rintro ⟨_, h, _⟩; cases h
      · intro _; simp
      · intro _ h; cases h
      · intro _ h; cases h
  | succ α ih =>
    intro V hα
    by_cases hVempty : card V = 0
    · let empties := List.replicate (α + 1) (fun _ : Fin n => false)
      have hzero : ∀ (k : Nat), pSum (List.replicate k (fun _ : Fin n => false)) card = 0 ∧
          pSum (List.replicate k (fun _ : Fin n => false)) (fun C => card C * (card C - 1)) = 0 := by
        intro k
        induction k with
        | zero => simp [pSum]
        | succ k ihk =>
          simp only [List.replicate_succ, pSum, ihk]
          have hc : card (fun _ : Fin n => false) = 0 := (card_eq_zero_iff _).mpr (fun _ => rfl)
          simp [hc]
      refine ⟨empties, List.length_replicate, ?_, ?_, ?_⟩
      · rw [(hzero (α + 1)).1, hVempty]
      · rw [(hzero (α + 1)).2]; exact Nat.zero_le _
      · intro _
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u; constructor
          · intro hu; have := (card_eq_zero_iff V).mp hVempty u; rw [this] at hu; cases hu
          · rintro ⟨C, hC, hCu⟩
            have : C = (fun _ => false) := List.eq_of_mem_replicate hC
            subst this; cases hCu
        · intro u
          have : ∀ k, (List.replicate k (fun _ : Fin n => false)).countP (fun C => C u) = 0 := by
            intro k; induction k with
            | zero => simp
            | succ k ihk => simp [List.replicate_succ, ihk]
          rw [this (α + 1)]; exact Nat.zero_le _
        · intro C hC
          have : C = (fun _ => false) := List.eq_of_mem_replicate hC
          subst this; intro _ _ h; cases h
        · intro C₁ hC₁
          have : C₁ = (fun _ => false) := List.eq_of_mem_replicate hC₁
          subst this; intro _ _ _ _ _ h; cases h
    · -- V is nonempty: pick v ∈ V minimizing degOn G V v
      have hne : ∃ v ∈ List.finRange n, V v = true := by
        have ⟨v, hv⟩ := (card_pos_iff V).mp (by omega)
        exact ⟨v, List.mem_finRange v, hv⟩
      rcases exists_min_on (List.finRange n) V (degOn G V) hne with ⟨v, _, hVv, hmin⟩
      let p : Fin n → Bool := fun u => decide (u = v) || G.adj v u
      let S : Sub n := fun u => V u && p u
      let R : Sub n := fun u => V u && !p u
      have hSR_card : card S + card R = card V := (card_split V p).symm
      -- card S = degOn G V v + 1
      have hS_card : card S = degOn G V v + 1 := by
        let N : Sub n := fun u => V u && G.adj v u
        have hNv : N v = false := by simp [N, G.irrefl v]
        have h1 : card (fun u => N u || decide (u = v)) = card N + 1 := card_insert_eq N v hNv
        have hSN : (fun u => N u || decide (u = v)) = S := by
          funext u
          simp only [N, S, p]
          by_cases huv : u = v
          · subst huv; simp [hVv]
          · simp [huv]
        rw [hSN] at h1
        exact h1
      -- Independence number of G[R] is ≤ α
      have hR_alpha : HasAlphaLeOn G R α := by
        intro s hsR hinds
        let sv : Sub n := fun u => s u || decide (u = v)
        have hsv_false : s v = false := by
          cases h : s v
          · rfl
          · have := hsR v h
            simp [R, p] at this
        have hsv_sub : Subset sv V := by
          intro u hu
          simp only [sv, Bool.or_eq_true, decide_eq_true_eq] at hu
          rcases hu with hus | rfl
          · have := hsR u hus
            simp only [R, Bool.and_eq_true] at this
            exact this.1
          · exact hVv
        have hsv_ind : IsIndepSet G sv := by
          intro a b ha hb hab
          simp only [sv, Bool.or_eq_true, decide_eq_true_eq] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hinds a b ha hb hab
          · have := hsR a ha
            simp only [R, p, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at this
            rw [G.symm]; exact this.2.2
          · have := hsR b hb
            simp only [R, p, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at this
            exact this.2.2
          · exact absurd rfl hab
        have hcard_sv : card sv = card s + 1 := card_insert_eq s v hsv_false
        have := hα sv hsv_sub hsv_ind
        omega
      -- Apply induction hypothesis on (α, R)
      rcases ih R hR_alpha with ⟨cliquesR, hlenR, hsumR, hedgeR, huniqR⟩
      -- Lower bound ∑_{u ∈ S} deg_V(u) ≥ |S| * d = |S| * (|S| - 1)
      let d := degOn G V v
      have hS_sum_ge : pSum (List.finRange n) (fun u => if S u then degOn G V u else 0) ≥
                       card S * (card S - 1) := by
        have hsub : card S - 1 = d := by omega
        rw [hsub]
        have hconst : card S * d = pSum (List.finRange n) (fun u => if S u then d else 0) := by
          unfold card
          rw [countP_eq_pSum]
          have : ∀ (l : List (Fin n)), pSum l (fun u => if S u then 1 else 0) * d =
                 pSum l (fun u => if S u then d else 0) := by
            intro l; induction l with
            | nil => simp [pSum]
            | cons a t ih =>
              simp only [pSum, Nat.add_mul, ih]
              cases S a <;> simp
          exact this (List.finRange n)
        rw [hconst]
        apply pSum_ge
        intro u _
        cases hSu : S u
        · simp
        · simp only [↓reduceIte]
          have hVu : V u = true := by
            simp only [S, Bool.and_eq_true] at hSu; exact hSu.1
          exact hmin u (List.mem_finRange u) hVu
      have hsplit := twiceEdgesOn_split G V p
      change twiceEdgesOn G V =
        pSum (List.finRange n) (fun u => if S u then degOn G V u else 0) +
        pSum (List.finRange n) (fun u => if R u then degOn G S u else 0) +
        twiceEdgesOn G R at hsplit
      refine ⟨S :: cliquesR, ?_, ?_, ?_, ?_⟩
      · simp [hlenR]
      · simp only [pSum, hsumR, hSR_card]
      · simp only [pSum]
        omega
      · intro heq
        simp only [pSum] at heq
        have hS_deg_sum_eq : pSum (List.finRange n) (fun u => if S u then degOn G V u else 0) =
                             card S * (card S - 1) := by omega
        have hcross_sum_zero : pSum (List.finRange n) (fun u => if R u then degOn G S u else 0) = 0 := by omega
        have hR_edge_eq : twiceEdgesOn G R = pSum cliquesR (fun C => card C * (card C - 1)) := by omega
        -- 1. No edges between S and R
        have hcross_zero : ∀ u : Fin n, R u = true → degOn G S u = 0 := by
          have hall := pSum_eq_of_ge_and_eq (List.finRange n)
            (fun u => if R u then degOn G S u else 0)
            (fun _ => 0)
            (fun _ _ => Nat.zero_le _)
            (by rw [hcross_sum_zero, pSum_zero])
          intro u hRu
          have := hall u (List.mem_finRange u)
          simpa [hRu] using this
        have hno_SR : ∀ u v : Fin n, S u = true → R v = true → G.adj u v = false := by
          intro u v hSu hRv
          rw [G.symm]
          exact (degOn_zero_iff G S v).mp (hcross_zero v hRv) u hSu
        -- 2. Every u ∈ S has degOn G V u = d, hence degOn G S u = d = card S - 1
        have hS_all_d : ∀ u : Fin n, S u = true → degOn G V u = d := by
          have hsub : card S - 1 = d := by omega
          have hconst : card S * (card S - 1) =
                        pSum (List.finRange n) (fun u => if S u then d else 0) := by
            rw [hsub]
            unfold card; rw [countP_eq_pSum]
            have : ∀ (l : List (Fin n)), pSum l (fun u => if S u then 1 else 0) * d =
                   pSum l (fun u => if S u then d else 0) := by
              intro l; induction l with
              | nil => simp [pSum]
              | cons a t ih =>
                simp only [pSum, Nat.add_mul, ih]
                cases S a <;> simp
            exact this (List.finRange n)
          have hle : ∀ u ∈ List.finRange n,
              (if S u then d else 0) ≤ (if S u then degOn G V u else 0) := by
            intro u _
            cases hSu : S u
            · simp
            · simp only [↓reduceIte]
              have hVu : V u = true := by simp only [S, Bool.and_eq_true] at hSu; exact hSu.1
              exact hmin u (List.mem_finRange u) hVu
          have hall := pSum_eq_of_ge_and_eq (List.finRange n)
            (fun u => if S u then degOn G V u else 0)
            (fun u => if S u then d else 0)
            hle
            (by rw [hS_deg_sum_eq, hconst])
          intro u hSu
          have := hall u (List.mem_finRange u)
          simpa [hSu] using this
        have hS_is_clique : IsClique G S := by
          apply isClique_of_degOn_eq
          intro u hSu
          have hdeg_split : degOn G V u = degOn G S u + degOn G R u := by
            unfold degOn
            rw [countP_eq_pSum, countP_eq_pSum, countP_eq_pSum, ← pSum_add]
            apply pSum_congr
            intro w _
            have hb : ∀ (a b c : Bool),
                (if (a && c) then 1 else 0) =
                (if ((a && b) && c) then 1 else 0) + (if ((a && !b) && c) then 1 else 0) := by
              intro a b c; cases a <;> cases b <;> cases c <;> rfl
            exact hb (V w) (p w) (G.adj u w)
          have hRu0 : degOn G R u = 0 :=
            (degOn_zero_iff G R u).mpr (fun w hRw => hno_SR u w hSu hRw)
          have := hS_all_d u hSu
          omega
        -- 3. Combine with CliquePartition on R
        have hpR := huniqR hR_edge_eq
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u
          constructor
          · intro hVu
            cases hpu : p u
            · have hRu : R u = true := by simp [R, hVu, hpu]
              rcases (hpR.cover u).mp hRu with ⟨C, hC, hCu⟩
              exact ⟨C, List.mem_cons_of_mem S hC, hCu⟩
            · exact ⟨S, List.mem_cons_self .., by simp [S, hVu, hpu]⟩
          · rintro ⟨C, hC, hCu⟩
            cases hC with
            | head =>
              simp only [S, Bool.and_eq_true] at hCu
              exact hCu.1
            | tail _ hCR =>
              have hRu := (hpR.cover u).mpr ⟨C, hCR, hCu⟩
              simp only [R, Bool.and_eq_true] at hRu
              exact hRu.1
        · intro u
          simp only [List.countP_cons]
          cases hSu : S u
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hpR.disjoint u
          · simp only [↓reduceIte]
            have hRu : R u = false := by
              simp only [S, Bool.and_eq_true] at hSu
              simp [R, hSu.2]
            have h0 : cliquesR.countP (fun C => C u) = 0 := by
              rw [List.countP_eq_zero]
              intro C hCR
              cases hCu : C u
              · simp
              · exfalso
                have := (hpR.cover u).mpr ⟨C, hCR, hCu⟩
                rw [hRu] at this; cases this
            omega
        · intro C hC
          cases hC with
          | head => exact hS_is_clique
          | tail _ hCR => exact hpR.isClique C hCR
        · intro C₁ hC₁ C₂ hC₂ hne u v h1 h2
          cases hC₁ with
          | head =>
            cases hC₂ with
            | head => exact absurd rfl hne
            | tail _ hC₂R =>
              have hRv : R v = true := (hpR.cover v).mpr ⟨C₂, hC₂R, h2⟩
              exact hno_SR u v h1 hRv
          | tail _ hC₁R =>
            cases hC₂ with
            | head =>
              have hRu : R u = true := (hpR.cover u).mpr ⟨C₁, hC₁R, h1⟩
              rw [G.symm]; exact hno_SR v u h2 hRu
            | tail _ hC₂R =>
              exact hpR.noCross C₁ hC₁R C₂ hC₂R hne u v h1 h2

private theorem pSum_map_id {α : Type} (l : List α) (f : α → Nat) :
    pSum (l.map f) id = pSum l f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pSum, id, ih]

private theorem pSum_map_comp {α : Type} (l : List α) (f : α → Nat) (g : Nat → Nat) :
    pSum (l.map f) g = pSum l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pSum, ih]

private theorem countP_map_eq {α : Type} (l : List α) (f : α → Nat) (p : Nat → Bool) :
    (l.map f).countP p = l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.countP_cons, ih]

/-- **Turán's Theorem (Lower Bound)**:
    Every simple graph `G` on `n` vertices with independence number `≤ α` (`α ≥ 1`)
    has at least `turanEdges n α` edges. -/
theorem turan_lower_bound {n α : Nat} (_hα : α ≥ 1) (G : SimpleGraph n)
    (hind : HasAlphaLe G α) :
    edgeCount G ≥ turanEdges n α := by
  rcases turan_clique_reduction G α (fullSub n) hind with ⟨cliques, hlen, hsum, hge, _⟩
  have hcard_full : card (fullSub n) = n := by
    unfold card fullSub
    have : (List.finRange n).countP (fun _ => true) = (List.finRange n).length := by simp
    rw [this, List.length_finRange]
  rw [hcard_full] at hsum
  have hsum_id : pSum (cliques.map card) id = n := by
    rw [pSum_map_id, hsum]
  have hlen_map : (cliques.map card).length = α := by simp [hlen]
  have hpairs_ge : pSum (cliques.map card) (fun x => x * (x - 1)) ≥ twiceTuranEdges n α :=
    sum_pairs_ge_twiceTuran (cliques.map card) n α hlen_map hsum_id
  rw [pSum_map_comp] at hpairs_ge
  have htwice : twiceEdges G ≥ twiceTuranEdges n α := Nat.le_trans hpairs_ge hge
  have heq_turan := two_mul_turanEdges n α
  unfold edgeCount edgeCountOn
  change twiceEdges G / 2 ≥ turanEdges n α
  omega

/-- **Turán's Theorem (Uniqueness)**:
    If a simple graph `G` on `n` vertices with independence number `≤ α` (`α ≥ 1`)
    attains `edgeCount G = turanEdges n α` (with even handshaking `2 * edgeCount G = twiceEdges G`),
    then `G` is a disjoint union of `α` cliques with exact multiplicities:
    `n % α` cliques of size `n / α + 1` and `α - n % α` cliques of size `n / α`. -/
theorem turan_uniqueness {n α : Nat} (hα : α ≥ 1) (G : SimpleGraph n)
    (hind : HasAlphaLe G α)
    (hhand : 2 * edgeCount G = twiceEdges G)
    (heq : edgeCount G = turanEdges n α) :
    ∃ (cliques : List (Sub n)),
      cliques.length = α ∧
      CliquePartition G (fullSub n) cliques ∧
      (∀ C ∈ cliques, card C = n / α ∨ card C = n / α + 1) ∧
      cliques.countP (fun C => decide (card C = n / α + 1)) = n % α ∧
      cliques.countP (fun C => decide (card C = n / α)) = α - n % α := by
  rcases turan_clique_reduction G α (fullSub n) hind with ⟨cliques, hlen, hsum, hge, huniq⟩
  have hcard_full : card (fullSub n) = n := by
    unfold card fullSub
    simp [List.length_finRange]
  rw [hcard_full] at hsum
  have hsum_id : pSum (cliques.map card) id = n := by
    rw [pSum_map_id, hsum]
  have hlen_map : (cliques.map card).length = α := by simp [hlen]
  have hpairs_ge : pSum cliques (fun C => card C * (card C - 1)) ≥ twiceTuranEdges n α := by
    have := sum_pairs_ge_twiceTuran (cliques.map card) n α hlen_map hsum_id
    rwa [pSum_map_comp] at this
  have htwice_eq : twiceEdges G = twiceTuranEdges n α := by
    rw [← hhand, heq, two_mul_turanEdges]
  have hge' : twiceEdges G ≥ pSum cliques (fun C => card C * (card C - 1)) := hge
  have hmid_eq : twiceEdges G = pSum cliques (fun C => card C * (card C - 1)) := by omega
  have hpairs_eq : pSum (cliques.map card) (fun x => x * (x - 1)) = twiceTuranEdges n α := by
    rw [pSum_map_comp]; omega
  have hpart := huniq hmid_eq
  have hbal_map := (sum_pairs_eq_twiceTuran_iff (cliques.map card) n α hα hlen_map hsum_id).mp hpairs_eq
  have ⟨hc1, hc2⟩ := count_balanced_sizes (cliques.map card) n α hα hlen_map hsum_id hbal_map
  refine ⟨cliques, hlen, hpart, ?_, ?_, ?_⟩
  · intro C hC
    exact hbal_map (card C) (List.mem_map.mpr ⟨C, hC, rfl⟩)
  · rwa [countP_map_eq] at hc1
  · rwa [countP_map_eq] at hc2

-- ============================================================================
-- Handshaking Lemma (2 * edgeCount G = twiceEdges G)
-- ============================================================================

/-- Every simple graph satisfies the handshaking lemma: `twiceEdges G` is even. -/
theorem handshaking_even {n : Nat} (G : SimpleGraph n) :
    2 * edgeCount G = twiceEdges G := by
  unfold edgeCount edgeCountOn
  change 2 * (twiceEdges G / 2) = twiceEdges G
  have hdouble : ∀ (l : List (Fin n)),
      ∃ e : Nat, pSum l (fun u => pSum l (fun v => if G.adj u v then 1 else 0)) = 2 * e := by
    intro l
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a t ih =>
      rcases ih with ⟨e, he⟩
      refine ⟨e + pSum t (fun v => if G.adj a v then 1 else 0), ?_⟩
      simp only [pSum, G.irrefl a, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsym : pSum t (fun u => (if G.adj u a then 1 else 0) +
                                    pSum t (fun v => if G.adj u v then 1 else 0)) =
                  pSum t (fun u => if G.adj a u then 1 else 0) +
                  pSum t (fun u => pSum t (fun v => if G.adj u v then 1 else 0)) := by
        rw [pSum_add]
        have : pSum t (fun u => if G.adj u a then 1 else 0) =
               pSum t (fun u => if G.adj a u then 1 else 0) :=
          pSum_congr t _ _ (fun u _ => by rw [G.symm u a])
        rw [this]
      rw [hsym, he]
      omega
  have htwice_eq : twiceEdges G =
      pSum (List.finRange n) (fun u => pSum (List.finRange n) (fun v => if G.adj u v then 1 else 0)) := by
    unfold twiceEdges twiceEdgesOn fullSub degOn
    apply pSum_congr
    intro u _
    simp only [↓reduceIte, Bool.true_and]
    exact countP_eq_pSum _ _
  rw [htwice_eq]
  rcases hdouble (List.finRange n) with ⟨e, he⟩
  rw [he]
  omega

-- ============================================================================
-- Constructive Optimal Partitions for 39-pick-2 and 49-pick-2
-- ============================================================================

/-- Partition of `Fin 39` into 4 cliques of sizes `(10, 10, 10, 9)`. -/
def part39 (i : Fin 39) : Fin 4 :=
  if i.val < 10 then ⟨0, by omega⟩
  else if i.val < 20 then ⟨1, by omega⟩
  else if i.val < 30 then ⟨2, by omega⟩
  else ⟨3, by omega⟩

/-- The optimal `(39, 5, 2)` Turán graph: `K_10 ⊔ K_10 ⊔ K_10 ⊔ K_9`. -/
def graph39 : SimpleGraph 39 where
  adj u v := decide (u ≠ v) && decide (part39 u = part39 v)
  irrefl u := by simp
  symm u v := by
    by_cases h1 : u = v <;> by_cases h2 : part39 u = part39 v <;> simp [h1, Ne.symm, h2]

/-- Partition of `Fin 49` into 5 cliques of sizes `(10, 10, 10, 10, 9)`. -/
def part49 (i : Fin 49) : Fin 5 :=
  if i.val < 10 then ⟨0, by omega⟩
  else if i.val < 20 then ⟨1, by omega⟩
  else if i.val < 30 then ⟨2, by omega⟩
  else if i.val < 40 then ⟨3, by omega⟩
  else ⟨4, by omega⟩

/-- The optimal `(49, 6, 2)` Turán graph: `K_10 ⊔ K_10 ⊔ K_10 ⊔ K_10 ⊔ K_9`. -/
def graph49 : SimpleGraph 49 where
  adj u v := decide (u ≠ v) && decide (part49 u = part49 v)
  irrefl u := by simp
  symm u v := by
    by_cases h1 : u = v <;> by_cases h2 : part49 u = part49 v <;> simp [h1, Ne.symm, h2]

/-- **Generic Pigeonhole Lemma**: if `s : Sub n` is mapped by `f : Fin n → Fin α`
    and `card s > α`, then two distinct elements of `s` map to the same fiber. -/
theorem pigeonhole_fiber {n α : Nat} (f : Fin n → Fin α) (s : Sub n) (hs : card s > α) :
    ∃ u v : Fin n, s u = true ∧ s v = true ∧ u ≠ v ∧ f u = f v := by
  apply Classical.byContradiction
  intro hno
  have hfiber_le : ∀ c : Fin α, (List.finRange n).countP (fun u => s u && decide (f u = c)) ≤ 1 := by
    intro c
    cases hcnt : (List.finRange n).countP (fun u => s u && decide (f u = c)) with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k' =>
        exfalso
        have hge2 : ∀ (l : List (Fin n)), l.Nodup → l.countP (fun u => s u && decide (f u = c)) ≥ 2 →
            ∃ u v : Fin n, s u = true ∧ s v = true ∧ u ≠ v ∧ f u = c ∧ f v = c := by
          intro l hnd hl
          induction l with
          | nil => simp at hl
          | cons a t ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.countP_cons] at hl
            cases ha : (s a && decide (f a = c))
            · simp [ha] at hl; exact ih hnd.2 hl
            · simp only [ha, ↓reduceIte] at hl
              have hpos : t.countP (fun u => s u && decide (f u = c)) ≥ 1 :=
                Nat.le_of_succ_le_succ hl
              have ⟨b, hbt, hb⟩ : ∃ b ∈ t, (s b && decide (f b = c)) = true := by
                apply Classical.byContradiction
                intro hnone
                have hz : t.countP (fun u => s u && decide (f u = c)) = 0 := by
                  rw [List.countP_eq_zero]
                  intro x hx
                  cases hx' : (s x && decide (f x = c))
                  · simp
                  · exfalso; exact hnone ⟨x, hx, hx'⟩
                omega
              have hab : a ≠ b := fun heq => hnd.1 (heq ▸ hbt)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
              exact ⟨a, b, ha.1, hb.1, hab, ha.2, hb.2⟩
        rcases hge2 (List.finRange n) (List.nodup_finRange n) (by rw [hcnt]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))) with
          ⟨u, v, hsu, hsv, huv, hfu, hfv⟩
        exact hno ⟨u, v, hsu, hsv, huv, hfu.trans hfv.symm⟩
  -- Sum over c : Fin α
  have hsum : card s = pSum (List.finRange α)
      (fun c => (List.finRange n).countP (fun u => s u && decide (f u = c))) := by
    unfold card
    rw [countP_eq_pSum]
    have h1 : pSum (List.finRange α)
        (fun c => (List.finRange n).countP (fun u => s u && decide (f u = c))) =
        pSum (List.finRange α)
        (fun c => pSum (List.finRange n) (fun u => if s u && decide (f u = c) then 1 else 0)) :=
      pSum_congr _ _ _ (fun c _ => countP_eq_pSum _ _)
    rw [h1, pSum_swap]
    apply pSum_congr
    intro u _
    cases hsu : s u
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      symm
      calc pSum (List.finRange α) (fun _ => if false = true then 1 else 0)
        _ = pSum (List.finRange α) (fun _ => 0) := by apply pSum_congr; intro _ _; rfl
        _ = 0 := pSum_zero _
    · simp only [Bool.true_and, ↓reduceIte]
      have huniq : (List.finRange α).countP (fun c => decide (f u = c)) = 1 := by
        have hnd := List.nodup_finRange α
        have hm := List.mem_finRange (f u)
        have : ∀ (l : List (Fin α)), l.Nodup → f u ∈ l → l.countP (fun c => decide (f u = c)) = 1 := by
          intro l hnd hm; induction l with
          | nil => cases hm
          | cons a t ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.countP_cons]
            by_cases hfa : f u = a
            · subst hfa; simp only [decide_true, ↓reduceIte]
              have hz : t.countP (fun c => decide (f u = c)) = 0 := by
                rw [List.countP_eq_zero]
                intro x hx; simp only [decide_eq_true_eq]
                intro heq; subst heq; exact hnd.1 hx
              omega
            · have hmt : f u ∈ t := by
                cases hm with
                | head => exact absurd rfl hfa
                | tail _ h => exact h
              simp [hfa, ih hnd.2 hmt]
        exact this (List.finRange α) hnd hm
      rw [countP_eq_pSum] at huniq
      simpa using huniq.symm
  have hle : pSum (List.finRange α)
      (fun c => (List.finRange n).countP (fun u => s u && decide (f u = c))) ≤ α := by
    have := pSum_ge (List.finRange α) (fun _ => 1)
      (fun c => (List.finRange n).countP (fun u => s u && decide (f u = c)))
      (fun c _ => hfiber_le c)
    rw [pSum_const, List.length_finRange, Nat.mul_one] at this
    exact this
  omega

/-- Soundness of `graph39`: every 5-draw hits an edge of `K_10 ⊔ K_10 ⊔ K_10 ⊔ K_9`. -/
theorem graph39_alpha_le_4 : HasAlphaLe graph39 4 := by
  intro s _ hind
  apply Classical.byContradiction
  intro hgt
  have h5 : card s > 4 := by omega
  rcases pigeonhole_fiber part39 s h5 with ⟨u, v, hsu, hsv, huv, hpart⟩
  have hadj := hind u v hsu hsv huv
  simp [graph39, huv, hpart] at hadj

/-- Soundness of `graph49`: every 6-draw hits an edge of `K_10 ⊔ K_10 ⊔ K_10 ⊔ K_10 ⊔ K_9`. -/
theorem graph49_alpha_le_5 : HasAlphaLe graph49 5 := by
  intro s _ hind
  apply Classical.byContradiction
  intro hgt
  have h6 : card s > 5 := by omega
  rcases pigeonhole_fiber part49 s h6 with ⟨u, v, hsu, hsv, huv, hpart⟩
  have hadj := hind u v hsu hsv huv
  simp [graph49, huv, hpart] at hadj

/-- Exact edge count of the optimal `(39, 5, 2)` partition: `3 * C(10,2) + C(9,2) = 171`. -/
theorem graph39_edge_count :
    3 * choose 10 2 + choose 9 2 = 171 ∧ turanEdges 39 4 = 171 := by
  decide

/-- Exact edge count of the optimal `(49, 6, 2)` partition: `4 * C(10,2) + C(9,2) = 216`. -/
theorem graph49_edge_count :
    4 * choose 10 2 + choose 9 2 = 216 ∧ turanEdges 49 5 = 216 := by
  decide

-- ============================================================================
-- Exact Specialized Theorems for twlottopick (pick-2)
-- ============================================================================

/-- **`tw39_pick2_optimal`**: Every `(39, 5, 2)` simple graph has at least `171` edges. -/
theorem tw39_pick2_optimal (G : SimpleGraph 39) (hind : HasAlphaLe G 4) :
    edgeCount G ≥ 171 := by
  have h := turan_lower_bound (by omega : 4 ≥ 1) G hind
  have hval : turanEdges 39 4 = 171 := by decide
  simpa [hval] using h

/-- **`tw39_pick2_unique`**: Every `(39, 5, 2)` simple graph with exactly `171` edges
    is uniquely partitioned into 4 disjoint cliques: 3 of size 10 and 1 of size 9. -/
theorem tw39_pick2_unique (G : SimpleGraph 39) (hind : HasAlphaLe G 4)
    (heq : edgeCount G = 171) :
    ∃ (cliques : List (Sub 39)),
      cliques.length = 4 ∧
      CliquePartition G (fullSub 39) cliques ∧
      (∀ C ∈ cliques, card C = 9 ∨ card C = 10) ∧
      cliques.countP (fun C => decide (card C = 10)) = 3 ∧
      cliques.countP (fun C => decide (card C = 9)) = 1 := by
  have hval : turanEdges 39 4 = 171 := by decide
  have h := turan_uniqueness (by omega : 4 ≥ 1) G hind (handshaking_even G) (by omega)
  simpa using h

/-- **`tw49_pick2_optimal`**: Every `(49, 6, 2)` simple graph has at least `216` edges. -/
theorem tw49_pick2_optimal (G : SimpleGraph 49) (hind : HasAlphaLe G 5) :
    edgeCount G ≥ 216 := by
  have h := turan_lower_bound (by omega : 5 ≥ 1) G hind
  have hval : turanEdges 49 5 = 216 := by decide
  simpa [hval] using h

/-- **`tw49_pick2_unique`**: Every `(49, 6, 2)` simple graph with exactly `216` edges
    is uniquely partitioned into 5 disjoint cliques: 4 of size 10 and 1 of size 9. -/
theorem tw49_pick2_unique (G : SimpleGraph 49) (hind : HasAlphaLe G 5)
    (heq : edgeCount G = 216) :
    ∃ (cliques : List (Sub 49)),
      cliques.length = 5 ∧
      CliquePartition G (fullSub 49) cliques ∧
      (∀ C ∈ cliques, card C = 9 ∨ card C = 10) ∧
      cliques.countP (fun C => decide (card C = 10)) = 4 ∧
      cliques.countP (fun C => decide (card C = 9)) = 1 := by
  have hval : turanEdges 49 5 = 216 := by decide
  have h := turan_uniqueness (by omega : 5 ≥ 1) G hind (handshaking_even G) (by omega)
  simpa using h

end TwLottoPick
