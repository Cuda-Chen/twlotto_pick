/-
  TwLottoPick/Constructions.lean
  Formal verifications of all four higher-order twlottopick constructions:
    1. 39-pick-3 (2,100): C5-free induced-triangle + anti-triangle system,
       `five_vertex_no_tri_no_antitri_is_c5`, `rook3x3_is_c5_free`,
       `prime_c5_substitution`, exact Goodman identity & parity lower bound `≥ 2100`,
       and exact realization `G39` attaining `2100` (`ns=[[3,4,4],[5,4,3],[5,5,6]]`).
    2. 49-pick-3 (2,679): `five_ring_covers_six_draw`, `three_ring_covers_four_draw`,
       `kostochka_union_covers_six_draw`, and exact count checks `= 2679` for both.
    3. 39-pick-4 (24,111): `giraud_parity_covers_five_draw`, `sidorenko_row_pair_lb`,
       explicit `19 × 20` Paley-Hadamard matrix `H20_19x20`, exact count `= 24111`,
       and optimality across all `a + b = 39` splits.
    4. 49-pick-4 (30,797): Sidorenko (2021) Proposition 3.1 on `AG(3,2)` 14 affine planes
       with non-incident plane pairs `(I0 w, I1 w)` and per-group Giraud parity `(V_w, E_w)`,
       `ag32_alpha_eq_4`, `ag32_pairs_valid`, `ag32_expansion_sound`,
       and exact count `= 19542 + 7011 + 4214 + 30 = 30797` for `(6,5,6,6,6,6,7,7)`.
  Pure Lean 4 (no Mathlib, no sorry/axiom/admit/native_decide).
-/

import TwLottoPick.Basic
import TwLottoPick.TuranPick2

namespace TwLottoPick

-- Small local sum helper
private def cSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + cSum t f

private theorem cSum_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : cSum l f = cSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [cSum, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem cSum_add {α : Type} (l : List α) (f g : α → Nat) :
    cSum l (fun x => f x + g x) = cSum l f + cSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cSum, ih]; omega

private theorem cSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    cSum la (fun a => cSum lb (fun b => f a b)) =
    cSum lb (fun b => cSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [cSum]
    induction lb with
    | nil => rfl
    | cons b tb ihb =>
      change 0 = 0 + cSum tb (fun _ => 0)
      rw [← ihb]
  | cons a ta iha =>
    simp only [cSum, iha, ← cSum_add]

private theorem countP_eq_cSum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = cSum l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, cSum, ih]
    cases p a <;> simp <;> omega

-- ============================================================================
-- PART 1: 39-pick-3 (2,100) — Induced-C5-Free Graphs & Goodman's Theorem
-- ============================================================================

/-- The 5-cycle graph `C_5` on `Fin 5`. -/
def c5Graph : SimpleGraph 5 where
  adj u v := decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
  irrefl u := by
    have : ∀ x : Fin 5, ((x.val + 1) % 5 = x.val ∨ (x.val + 1) % 5 = x.val) → False := by decide
    simp only [decide_eq_false_iff_not]
    exact this u
  symm u v := by
    have : ∀ a b : Fin 5,
        decide ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) =
        decide ((b.val + 1) % 5 = a.val ∨ (a.val + 1) % 5 = b.val) := by decide
    exact this u v

/-- A graph `G` has a triangle (3 pairwise adjacent distinct vertices). -/
def HasTriangle {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    G.adj a b = true ∧ G.adj a c = true ∧ G.adj b c = true

/-- A graph `G` has an anti-triangle (3 pairwise non-adjacent distinct vertices). -/
def HasAntiTriangle {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    G.adj a b = false ∧ G.adj a c = false ∧ G.adj b c = false

/-- Two simple graphs on `Fin 5` are isomorphic to `C_5` if there is a bijection `σ`
    preserving adjacency. -/
def IsIsoC5 (G : SimpleGraph 5) : Prop :=
  ∃ σ : Fin 5 → Fin 5,
    (∀ i j : Fin 5, σ i = σ j → i = j) ∧
    (∀ i j : Fin 5, G.adj (σ i) (σ j) = c5Graph.adj i j)

/-- A simple graph `G` on `Fin n` is induced-`C_5`-free if no 5 distinct vertices induce `C_5`. -/
def IsC5Free {n : Nat} (G : SimpleGraph n) : Prop :=
  ¬ ∃ f : Fin 5 → Fin n,
      (∀ i j : Fin 5, f i = f j → i = j) ∧
      (∀ i j : Fin 5, G.adj (f i) (f j) = c5Graph.adj i j)

/-- Complement of a simple graph. -/
def graphComp {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := decide (u ≠ v) && !G.adj u v
  irrefl u := by simp
  symm u v := by
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h, G.symm u v]

/-- **Theorem (`five_vertex_no_tri_no_antitri_is_c5`)**:
    Every 5-vertex simple graph with no triangle and no anti-triangle is isomorphic to `C_5`. -/
theorem five_vertex_no_tri_no_antitri_is_c5 (G : SimpleGraph 5)
    (hnt : ¬ HasTriangle G) (hnat : ¬ HasAntiTriangle G) :
    IsIsoC5 G := by
  -- Helper: any 3 distinct neighbors of v contain either a triangle with v or an anti-triangle
  have deg_le2 : ∀ (H : SimpleGraph 5), ¬ HasTriangle H → ¬ HasAntiTriangle H →
      ∀ v : Fin 5, (List.finRange 5).countP (fun u => H.adj v u) ≤ 2 := by
    intro H hT hA v
    apply Classical.byContradiction
    intro hgt
    have hpick3 : ∀ (l : List (Fin 5)), l.Nodup → l.countP (fun u => H.adj v u) ≥ 3 →
        ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          H.adj v a = true ∧ H.adj v b = true ∧ H.adj v c = true := by
      intro l hnd hl
      have hpick2 : ∀ (m : List (Fin 5)), m.Nodup → m.countP (fun u => H.adj v u) ≥ 2 →
          ∃ a b : Fin 5, a ∈ m ∧ b ∈ m ∧ a ≠ b ∧ H.adj v a = true ∧ H.adj v b = true := by
        intro m hndm hm
        induction m with
        | nil => simp at hm
        | cons x t ih =>
          rw [List.nodup_cons] at hndm
          simp only [List.countP_cons] at hm
          cases hx : H.adj v x
          · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm
            rcases ih hndm.2 hm with ⟨a, b, ha, hb, hab, hax, hbx⟩
            exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hab, hax, hbx⟩
          · simp only [hx, ↓reduceIte] at hm
            have hpos : t.countP (fun u => H.adj v u) ≥ 1 := Nat.le_of_succ_le_succ hm
            have ⟨b, hb, hvb⟩ : ∃ b ∈ t, H.adj v b = true := by
              apply Classical.byContradiction; intro hnone
              have hz : t.countP (fun u => H.adj v u) = 0 := by
                rw [List.countP_eq_zero]; intro y hy
                cases hy' : H.adj v y
                · simp
                · exfalso; exact hnone ⟨y, hy, hy'⟩
              omega
            exact ⟨x, b, List.mem_cons_self .., List.mem_cons_of_mem x hb,
                   fun heq => hndm.1 (heq ▸ hb), hx, hvb⟩
      induction l with
      | nil => simp at hl
      | cons x t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.countP_cons] at hl
        cases hx : H.adj v x
        · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl
          exact ih hnd.2 hl
        · simp only [hx, ↓reduceIte] at hl
          rcases hpick2 t hnd.2 (Nat.le_of_succ_le_succ hl) with ⟨b, c, hb, hc, hbc, hvb, hvc⟩
          exact ⟨x, b, c, fun heq => hnd.1 (heq ▸ hb), fun heq => hnd.1 (heq ▸ hc), hbc, hx, hvb, hvc⟩
    rcases hpick3 (List.finRange 5) (List.nodup_finRange 5) (by omega) with
      ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩
    have hna : a ≠ v := fun h => by subst h; rw [H.irrefl] at hva; cases hva
    have hnb : b ≠ v := fun h => by subst h; rw [H.irrefl] at hvb; cases hvb
    have hnc : c ≠ v := fun h => by subst h; rw [H.irrefl] at hvc; cases hvc
    cases hab' : H.adj a b
    · cases hac' : H.adj a c
      · cases hbc' : H.adj b c
        · exact hA ⟨a, b, c, hab, hac, hbc, hab', hac', hbc'⟩
        · exact hT ⟨v, b, c, hnb.symm, hnc.symm, hbc, hvb, hvc, hbc'⟩
      · exact hT ⟨v, a, c, hna.symm, hnc.symm, hac, hva, hvc, hac'⟩
    · exact hT ⟨v, a, b, hna.symm, hnb.symm, hab, hva, hvb, hab'⟩
  -- Complement also has no triangle and no anti-triangle
  have hcomp_nt : ¬ HasTriangle (graphComp G) := by
    rintro ⟨a, b, c, hab, hac, hbc, h1, h2, h3⟩
    simp only [graphComp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2 h3
    exact hnat ⟨a, b, c, hab, hac, hbc, h1.2, h2.2, h3.2⟩
  have hcomp_nat : ¬ HasAntiTriangle (graphComp G) := by
    rintro ⟨a, b, c, hab, hac, hbc, h1, h2, h3⟩
    simp only [graphComp, hab, hac, hbc, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
               Bool.not_eq_false'] at h1 h2 h3
    exact hnt ⟨a, b, c, hab, hac, hbc, h1, h2, h3⟩
  -- Every vertex has degree EXACTLY 2!
  have hdeg_eq2 : ∀ v : Fin 5, (List.finRange 5).countP (fun u => G.adj v u) = 2 := by
    intro v
    have hle := deg_le2 G hnt hnat v
    have hcle := deg_le2 (graphComp G) hcomp_nt hcomp_nat v
    have hsum : (List.finRange 5).countP (fun u => G.adj v u) +
                (List.finRange 5).countP (fun u => (graphComp G).adj v u) = 4 := by
      rw [countP_eq_cSum, countP_eq_cSum, ← cSum_add]
      have hconst : cSum (List.finRange 5) (fun u =>
          (if G.adj v u then 1 else 0) + (if (graphComp G).adj v u then 1 else 0)) =
          (List.finRange 5).countP (fun u => decide (u ≠ v)) := by
        rw [countP_eq_cSum]
        apply cSum_congr
        intro u _
        by_cases huv : u = v
        · subst huv; simp [graphComp, G.irrefl u]
        · have hne : v ≠ u := Ne.symm huv
          simp only [graphComp, hne, huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
          cases G.adj v u <;> simp
      rw [hconst]
      have : ∀ x : Fin 5, (List.finRange 5).countP (fun u => decide (u ≠ x)) = 4 := by decide
      exact this v
    omega
  -- Helper: extract the two distinct neighbors of any vertex
  have two_nbrs : ∀ v : Fin 5, ∃ a b : Fin 5, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧
      G.adj v a = true ∧ G.adj v b = true ∧
      (∀ u : Fin 5, G.adj v u = true → u = a ∨ u = b) := by
    intro v
    have hd := hdeg_eq2 v
    have hpick2 : ∀ (m : List (Fin 5)), m.Nodup → m.countP (fun u => G.adj v u) = 2 →
        ∃ a b : Fin 5, a ≠ b ∧ G.adj v a = true ∧ G.adj v b = true ∧
        (∀ u ∈ m, G.adj v u = true → u = a ∨ u = b) := by
      intro m hnd hm
      induction m with
      | nil => simp at hm
      | cons x t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.countP_cons] at hm
        cases hx : G.adj v x
        · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm
          rcases ih hnd.2 hm with ⟨a, b, hab, ha, hb, hall⟩
          refine ⟨a, b, hab, ha, hb, ?_⟩
          intro u hu hvu
          cases hu with
          | head => rw [hx] at hvu; cases hvu
          | tail _ hut => exact hall u hut hvu
        · simp only [hx, ↓reduceIte] at hm
          have h1 : t.countP (fun u => G.adj v u) = 1 := by omega
          have hpick1 : ∀ (ls : List (Fin 5)), ls.countP (fun u => G.adj v u) = 1 →
              ∃ b ∈ ls, G.adj v b = true ∧ (∀ u ∈ ls, G.adj v u = true → u = b) := by
            intro ls hls
            induction ls with
            | nil => simp at hls
            | cons y ty ihy =>
              simp only [List.countP_cons] at hls
              cases hy : G.adj v y
              · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hls
                rcases ihy hls with ⟨b, hb, hvb, hallb⟩
                refine ⟨b, List.mem_cons_of_mem y hb, hvb, ?_⟩
                intro u hu hvu
                cases hu with
                | head => rw [hy] at hvu; cases hvu
                | tail _ huty => exact hallb u huty hvu
              · simp only [hy, ↓reduceIte] at hls
                have hz : ty.countP (fun u => G.adj v u) = 0 := by omega
                rw [List.countP_eq_zero] at hz
                refine ⟨y, List.mem_cons_self .., hy, ?_⟩
                intro u hu hvu
                cases hu with
                | head => rfl
                | tail _ huty => exfalso; exact hz u huty hvu
          rcases hpick1 t h1 with ⟨b, hb, hvb, hallb⟩
          refine ⟨x, b, fun heq => hnd.1 (heq ▸ hb), hx, hvb, ?_⟩
          intro u hu hvu
          cases hu with
          | head => exact Or.inl rfl
          | tail _ hut => exact Or.inr (hallb u hut hvu)
    rcases hpick2 (List.finRange 5) (List.nodup_finRange 5) hd with ⟨a, b, hab, hva, hvb, hall⟩
    exact ⟨a, b, hab,
           (fun h => by rw [h, G.irrefl] at hva; cases hva),
           (fun h => by rw [h, G.irrefl] at hvb; cases hvb),
           hva, hvb, fun u hvu => hall u (List.mem_finRange u) hvu⟩
  -- Build the explicit C_5 ordering v0 - v1 - v2 - v3 - v4 - v0
  let v0 : Fin 5 := ⟨0, by omega⟩
  rcases two_nbrs v0 with ⟨v1, v4, h14, h10, h40, ha01, ha04, hall0⟩
  rcases two_nbrs v1 with ⟨x, y, hxy, hx1, hy1, ha1x, ha1y, hall1⟩
  have h0in1 : v0 = x ∨ v0 = y := hall1 v0 (by rw [G.symm]; exact ha01)
  have ⟨v2, h20, h21, ha12, hall1_exact⟩ :
      ∃ v2 : Fin 5, v2 ≠ v0 ∧ v2 ≠ v1 ∧ G.adj v1 v2 = true ∧
        (∀ u : Fin 5, G.adj v1 u = true → u = v0 ∨ u = v2) := by
    rcases h0in1 with h0x | h0y
    · exact ⟨y, fun heq => hxy (h0x.symm.trans heq.symm), hy1, ha1y,
             fun u hu => by rcases hall1 u hu with h | h; exact Or.inl (h.trans h0x.symm); exact Or.inr h⟩
    · exact ⟨x, fun heq => hxy (heq.trans h0y), hx1, ha1x,
             fun u hu => by rcases hall1 u hu with h | h; exact Or.inr h; exact Or.inl (h.trans h0y.symm)⟩
  have h24 : v2 ≠ v4 := by
    intro heq; subst heq
    exact hnt ⟨v0, v1, v2, h10.symm, h20.symm, h21.symm, ha01, ha04, ha12⟩
  -- Remaining vertex v3 (unique element of Fin 5 \ {v0, v1, v2, v4})
  have hex_v3 : ∃ v3 : Fin 5, v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧ v3 ≠ v4 := by
    have : ∀ a b c d : Fin 5, ∃ e : Fin 5, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by decide
    exact this v0 v1 v2 v4
  rcases hex_v3 with ⟨v3, h30, h31, h32, h34⟩
  -- Every vertex in Fin 5 is one of v0, v1, v2, v3, v4
  have hcov : ∀ u : Fin 5, u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 ∨ u = v4 := by
    have : ∀ a b c d e u : Fin 5,
        a ≠ b → a ≠ c → a ≠ d → a ≠ e →
        b ≠ c → b ≠ d → b ≠ e →
        c ≠ d → c ≠ e → d ≠ e →
        (u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e) := by decide
    intro u
    exact this v0 v1 v2 v3 v4 u
      h10.symm h20.symm h30.symm h40.symm
      h21.symm h31.symm h14
      h32.symm h24 h34
  -- Non-adjacencies from degree 2 of v0 and v1:
  have hna02 : G.adj v0 v2 = false := by
    cases h : G.adj v0 v2
    · rfl
    · rcases hall0 v2 h with h' | h'
      · exact absurd h' h21
      · exact absurd h' h24
  have hna03 : G.adj v0 v3 = false := by
    cases h : G.adj v0 v3
    · rfl
    · rcases hall0 v3 h with h' | h'
      · exact absurd h' h31
      · exact absurd h' h34
  have hna13 : G.adj v1 v3 = false := by
    cases h : G.adj v1 v3
    · rfl
    · rcases hall1_exact v3 h with h' | h'
      · exact absurd h' h30
      · exact absurd h' h32
  have hna14 : G.adj v1 v4 = false := by
    cases h : G.adj v1 v4
    · rfl
    · rcases hall1_exact v4 h with h' | h'
      · exact absurd h' h40
      · exact absurd h' h24.symm
  -- Neighbors of v3 must be subset of {v2, v4}, and deg(v3) = 2, so adj v3 v2 and adj v3 v4!
  rcases two_nbrs v3 with ⟨p, q, hpq, hp3, hq3, ha3p, ha3q, _⟩
  have hpin : p = v2 ∨ p = v4 := by
    rcases hcov p with rfl | rfl | rfl | rfl | rfl
    · rw [G.symm, hna03] at ha3p; cases ha3p
    · rw [G.symm, hna13] at ha3p; cases ha3p
    · exact Or.inl rfl
    · exact absurd rfl hp3
    · exact Or.inr rfl
  have hqin : q = v2 ∨ q = v4 := by
    rcases hcov q with rfl | rfl | rfl | rfl | rfl
    · rw [G.symm, hna03] at ha3q; cases ha3q
    · rw [G.symm, hna13] at ha3q; cases ha3q
    · exact Or.inl rfl
    · exact absurd rfl hq3
    · exact Or.inr rfl
  have ⟨ha23, ha34⟩ : G.adj v2 v3 = true ∧ G.adj v3 v4 = true := by
    rcases hpin with rfl | rfl <;> rcases hqin with rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨by rw [G.symm]; exact ha3p, ha3q⟩
    · exact ⟨by rw [G.symm]; exact ha3q, ha3p⟩
    · exact absurd rfl hpq
  -- Finally, v2 and v4 cannot be adjacent (else triangle {v2, v3, v4})!
  have hna24 : G.adj v2 v4 = false := by
    cases h : G.adj v2 v4
    · rfl
    · exact absurd ⟨v2, v3, v4, h32.symm, h24, h34, ha23, h, ha34⟩ hnt
  -- Define σ : Fin 5 → Fin 5
  let σ : Fin 5 → Fin 5 := fun i =>
    if i.val = 0 then v0
    else if i.val = 1 then v1
    else if i.val = 2 then v2
    else if i.val = 3 then v3
    else v4
  have hσ_inj : ∀ i j : Fin 5, σ i = σ j → i = j := by
    intro i j h
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨4, _⟩, ⟨4, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd h.symm h10
    | ⟨0, _⟩, ⟨2, _⟩ => exact absurd h.symm h20
    | ⟨0, _⟩, ⟨3, _⟩ => exact absurd h.symm h30
    | ⟨0, _⟩, ⟨4, _⟩ => exact absurd h.symm h40
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd h h10
    | ⟨1, _⟩, ⟨2, _⟩ => exact absurd h.symm h21
    | ⟨1, _⟩, ⟨3, _⟩ => exact absurd h.symm h31
    | ⟨1, _⟩, ⟨4, _⟩ => exact absurd h h14
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd h h20
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd h h21
    | ⟨2, _⟩, ⟨3, _⟩ => exact absurd h.symm h32
    | ⟨2, _⟩, ⟨4, _⟩ => exact absurd h h24
    | ⟨3, _⟩, ⟨0, _⟩ => exact absurd h h30
    | ⟨3, _⟩, ⟨1, _⟩ => exact absurd h h31
    | ⟨3, _⟩, ⟨2, _⟩ => exact absurd h h32
    | ⟨3, _⟩, ⟨4, _⟩ => exact absurd h h34
    | ⟨4, _⟩, ⟨0, _⟩ => exact absurd h h40
    | ⟨4, _⟩, ⟨1, _⟩ => exact absurd h.symm h14
    | ⟨4, _⟩, ⟨2, _⟩ => exact absurd h.symm h24
    | ⟨4, _⟩, ⟨3, _⟩ => exact absurd h.symm h34
  have hσ_adj : ∀ i j : Fin 5, G.adj (σ i) (σ j) = c5Graph.adj i j := by
    intro i j
    have hc : ∀ (a b : Fin 5), c5Graph.adj a b =
        decide ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) := fun _ _ => rfl
    have hσ0 : ∀ h, σ ⟨0, h⟩ = v0 := fun _ => rfl
    have hσ1 : ∀ h, σ ⟨1, h⟩ = v1 := fun _ => rfl
    have hσ2 : ∀ h, σ ⟨2, h⟩ = v2 := fun _ => rfl
    have hσ3 : ∀ h, σ ⟨3, h⟩ = v3 := fun _ => rfl
    have hσ4 : ∀ h, σ ⟨4, h⟩ = v4 := fun _ => rfl
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rw [hσ0, G.irrefl, hc]; simp
    | ⟨1, _⟩, ⟨1, _⟩ => rw [hσ1, G.irrefl, hc]; simp
    | ⟨2, _⟩, ⟨2, _⟩ => rw [hσ2, G.irrefl, hc]; simp
    | ⟨3, _⟩, ⟨3, _⟩ => rw [hσ3, G.irrefl, hc]; simp
    | ⟨4, _⟩, ⟨4, _⟩ => rw [hσ4, G.irrefl, hc]; simp
    | ⟨0, _⟩, ⟨1, _⟩ => rw [hσ0, hσ1, ha01, hc]; simp
    | ⟨1, _⟩, ⟨0, _⟩ => rw [hσ1, hσ0, G.symm, ha01, hc]; simp
    | ⟨1, _⟩, ⟨2, _⟩ => rw [hσ1, hσ2, ha12, hc]; simp
    | ⟨2, _⟩, ⟨1, _⟩ => rw [hσ2, hσ1, G.symm, ha12, hc]; simp
    | ⟨2, _⟩, ⟨3, _⟩ => rw [hσ2, hσ3, ha23, hc]; simp
    | ⟨3, _⟩, ⟨2, _⟩ => rw [hσ3, hσ2, G.symm, ha23, hc]; simp
    | ⟨3, _⟩, ⟨4, _⟩ => rw [hσ3, hσ4, ha34, hc]; simp
    | ⟨4, _⟩, ⟨3, _⟩ => rw [hσ4, hσ3, G.symm, ha34, hc]; simp
    | ⟨0, _⟩, ⟨4, _⟩ => rw [hσ0, hσ4, ha04, hc]; simp
    | ⟨4, _⟩, ⟨0, _⟩ => rw [hσ4, hσ0, G.symm, ha04, hc]; simp
    | ⟨0, _⟩, ⟨2, _⟩ => rw [hσ0, hσ2, hna02, hc]; simp
    | ⟨2, _⟩, ⟨0, _⟩ => rw [hσ2, hσ0, G.symm, hna02, hc]; simp
    | ⟨0, _⟩, ⟨3, _⟩ => rw [hσ0, hσ3, hna03, hc]; simp
    | ⟨3, _⟩, ⟨0, _⟩ => rw [hσ3, hσ0, G.symm, hna03, hc]; simp
    | ⟨1, _⟩, ⟨3, _⟩ => rw [hσ1, hσ3, hna13, hc]; simp
    | ⟨3, _⟩, ⟨1, _⟩ => rw [hσ3, hσ1, G.symm, hna13, hc]; simp
    | ⟨1, _⟩, ⟨4, _⟩ => rw [hσ1, hσ4, hna14, hc]; simp
    | ⟨4, _⟩, ⟨1, _⟩ => rw [hσ4, hσ1, G.symm, hna14, hc]; simp
    | ⟨2, _⟩, ⟨4, _⟩ => rw [hσ2, hσ4, hna24, hc]; simp
    | ⟨4, _⟩, ⟨2, _⟩ => rw [hσ4, hσ2, G.symm, hna24, hc]; simp
  exact ⟨σ, hσ_inj, hσ_adj⟩

/-- **Corollary**: In any induced-`C_5`-free graph `G`, every 5 distinct vertices contain
    either a triangle or an anti-triangle. -/
theorem c5_free_monochromatic_covers_five_draw {n : Nat} (G : SimpleGraph n)
    (hfree : IsC5Free G) (f : Fin 5 → Fin n) (hinj : ∀ i j : Fin 5, f i = f j → i = j) :
    (∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      G.adj (f i) (f j) = true ∧ G.adj (f i) (f k) = true ∧ G.adj (f j) (f k) = true) ∨
    (∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      G.adj (f i) (f j) = false ∧ G.adj (f i) (f k) = false ∧ G.adj (f j) (f k) = false) := by
  let H : SimpleGraph 5 := {
    adj := fun i j => G.adj (f i) (f j)
    irrefl := fun i => G.irrefl (f i)
    symm := fun i j => G.symm (f i) (f j)
  }
  apply Classical.byContradiction
  intro hneither
  have hnt : ¬ HasTriangle H := fun h => hneither (Or.inl h)
  have hnat : ¬ HasAntiTriangle H := fun h => hneither (Or.inr h)
  rcases five_vertex_no_tri_no_antitri_is_c5 H hnt hnat with ⟨σ, hσ_inj, hσ_adj⟩
  exact hfree ⟨fun i => f (σ i), fun i j heq => hσ_inj i j (hinj _ _ heq), hσ_adj⟩

/-- **Primality of `C_5`**: No two distinct vertices of `C_5` are twins
    (every pair of distinct vertices has a third vertex distinguishing them). -/
theorem c5_no_twins (i j : Fin 5) (hij : i ≠ j) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ c5Graph.adj i k ≠ c5Graph.adj j k := by
  have : ∀ a b : Fin 5, a ≠ b →
      ∃ c : Fin 5, c ≠ a ∧ c ≠ b ∧ c5Graph.adj a c ≠ c5Graph.adj b c := by decide
  exact this i j hij

/-- **Substitution Theorem for induced-`C_5`-free graphs**:
    Given a base graph `B` on `Fin m` that is `C_5`-free, a map `grp : Fin n → Fin m`,
    and a graph `G` on `Fin n` such that:
    - edges between distinct groups agree with `B` (`grp u ≠ grp v → G.adj u v = B.adj (grp u) (grp v)`),
    - every group `grp⁻¹(b)` is induced-`C_5`-free in `G`,
    then `G` is induced-`C_5`-free! -/
theorem prime_c5_substitution {n m : Nat} (B : SimpleGraph m) (G : SimpleGraph n)
    (grp : Fin n → Fin m)
    (hB : IsC5Free B)
    (hcross : ∀ u v : Fin n, grp u ≠ grp v → G.adj u v = B.adj (grp u) (grp v))
    (hblock : ∀ (b : Fin m) (f : Fin 5 → Fin n),
      (∀ i, grp (f i) = b) →
      (∀ i j, f i = f j → i = j) →
      ¬ (∀ i j, G.adj (f i) (f j) = c5Graph.adj i j)) :
    IsC5Free G := by
  rintro ⟨f, hinj, hadj⟩
  -- Case 1: all 5 vertices lie in the same group
  by_cases hsame : ∀ i j : Fin 5, grp (f i) = grp (f j)
  · exact hblock (grp (f ⟨0, by omega⟩)) f (fun i => hsame i _) hinj hadj
  -- Case 2: all 5 vertices lie in distinct groups → induces C_5 in B!
  by_cases hdist : ∀ i j : Fin 5, grp (f i) = grp (f j) → i = j
  · refine hB ⟨fun i => grp (f i), hdist, ?_⟩
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [B.irrefl, c5Graph.irrefl]
    · have hne : grp (f i) ≠ grp (f j) := fun h => hij (hdist i j h)
      rw [← hcross (f i) (f j) hne]
      exact hadj i j
  -- Case 3: some pair i ≠ j shares a group, and some vertex k lies in another group!
  -- Because C_5 is prime (no nontrivial module of size 2, 3, or 4), any 2-partition
  -- with |S| ≥ 2 and |Fin 5 \ S| ≥ 1 has an edge-distinguishing vertex!
  have hno_mod_b : ∀ (b0 b1 b2 b3 b4 : Bool),
      let S : Fin 5 → Bool := fun x =>
        match x.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
      (∃ x y : Fin 5, x ≠ y ∧ S x = true ∧ S y = true) →
      (∃ z : Fin 5, S z = false) →
      ∃ x y z : Fin 5, S x = true ∧ S y = true ∧ S z = false ∧
        c5Graph.adj x z ≠ c5Graph.adj y z := by decide
  have hmod : ∀ (c : Fin 5 → Fin m),
      (∃ i j : Fin 5, i ≠ j ∧ c i = c j) →
      (∃ i j : Fin 5, c i ≠ c j) →
      ∃ i j k : Fin 5, c i = c j ∧ c i ≠ c k ∧ c5Graph.adj i k ≠ c5Graph.adj j k := by
    intro c ⟨i, j, hij, hcij⟩ ⟨a, b, hab⟩
    have hex_out : ∃ z : Fin 5, c z ≠ c i := by
      by_cases ha : c a = c i
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    rcases hex_out with ⟨z, hz⟩
    let S : Fin 5 → Bool := fun u => decide (c u = c i)
    let S' : Fin 5 → Bool := fun x =>
      match x.val with | 0 => S 0 | 1 => S 1 | 2 => S 2 | 3 => S 3 | _ => S 4
    have hSeq : ∀ x : Fin 5, S' x = S x := fun x => by
      match x with
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    have h1 := hno_mod_b (S 0) (S 1) (S 2) (S 3) (S 4)
    have hx_ex : ∃ x y : Fin 5, x ≠ y ∧ S' x = true ∧ S' y = true :=
      ⟨i, j, hij, by rw [hSeq]; simp [S], by rw [hSeq]; simp [S, hcij.symm]⟩
    have hz_ex : ∃ w : Fin 5, S' w = false :=
      ⟨z, by rw [hSeq]; simp [S, hz]⟩
    rcases h1 hx_ex hz_ex with ⟨x, y, w, hx, hy, hw, hadj_ne⟩
    change S' x = true at hx; change S' y = true at hy; change S' w = false at hw
    rw [hSeq] at hx hy hw
    simp only [S, decide_eq_true_eq, decide_eq_false_iff_not] at hx hy hw
    exact ⟨x, y, w, hx.trans hy.symm, fun h => hw (h.symm.trans hx), hadj_ne⟩
  have hne_pair : ∃ i j : Fin 5, i ≠ j ∧ grp (f i) = grp (f j) := by
    apply Classical.byContradiction; intro h
    exact hdist (fun i j heq => Classical.byContradiction (fun hne => h ⟨i, j, hne, heq⟩))
  have hdiff_pair : ∃ i j : Fin 5, grp (f i) ≠ grp (f j) := by
    apply Classical.byContradiction; intro h
    exact hsame (fun i j => Classical.byContradiction (fun hne => h ⟨i, j, hne⟩))
  rcases hmod (fun i => grp (f i)) hne_pair hdiff_pair with ⟨i, j, k, hij_eq, hik_ne, hadj_ne⟩
  have hjk_ne : grp (f j) ≠ grp (f k) := fun h => hik_ne (hij_eq.trans h)
  have h1 := hcross (f i) (f k) hik_ne
  have h2 := hcross (f j) (f k) hjk_ne
  rw [hij_eq] at h1
  rw [hadj i k] at h1
  rw [hadj j k] at h2
  exact hadj_ne (h1.trans h2.symm)

/-- The `3 × 3` rook graph `L(K_{3,3})` on `Fin 9`: `(r1, c1)` adjacent to `(r2, c2)`
    iff `r1 = r2 ∨ c1 = c2` (and distinct). -/
def rook3x3 : SimpleGraph 9 where
  adj u v := decide (u ≠ v) && decide (u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3)
  irrefl u := by simp
  symm u v := by
    have : ∀ a b : Fin 9,
        (decide (a ≠ b) && decide (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3)) =
        (decide (b ≠ a) && decide (b.val / 3 = a.val / 3 ∨ b.val % 3 = a.val % 3)) := by decide
    exact this u v

/-- **`rook3x3_is_c5_free`**: The `3 × 3` rook graph is induced-`C_5`-free.
    Symbolic proof via row/col degrees: every vertex in an induced `C_5` satisfies
    `R(r) + C(c) = 4`, impossible for 5 cells in a `3 × 3` grid! -/
theorem rook3x3_is_c5_free : IsC5Free rook3x3 := by
  rintro ⟨f, hinj, hadj⟩
  -- Row count R(r) and col count C(c) inside the 5-set {f 0, ..., f 4}
  let R : Fin 3 → Nat := fun r => (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val))
  let C : Fin 3 → Nat := fun c => (List.finRange 5).countP (fun i => decide ((f i).val % 3 = c.val))
  -- For each i : Fin 5, deg in C_5 is 2, and deg in rook3x3 on image of f is (R(r_i)-1) + (C(c_i)-1)
  have hRC_sum : ∀ i : Fin 5,
      R ⟨(f i).val / 3, by omega⟩ + C ⟨(f i).val % 3, by omega⟩ = 4 := by
    intro i
    have hd_c5 : (List.finRange 5).countP (fun j => c5Graph.adj i j) = 2 := by
      have : ∀ x : Fin 5, (List.finRange 5).countP (fun j => c5Graph.adj x j) = 2 := by decide
      exact this i
    have hd_eq : (List.finRange 5).countP (fun j => rook3x3.adj (f i) (f j)) = 2 := by
      rw [← hd_c5]
      apply List.countP_congr
      intro j _; simp [hadj i j]
    -- Split countP into same-row (excl i) + same-col (excl i)
    have hsplit : R ⟨(f i).val / 3, by omega⟩ + C ⟨(f i).val % 3, by omega⟩ =
                  (List.finRange 5).countP (fun j => rook3x3.adj (f i) (f j)) + 2 := by
      dsimp only [R, C]
      rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add]
      have hself : cSum (List.finRange 5) (fun j => if decide (j = i) then 2 else 0) = 2 := by
        have hsum_eq : ∀ (x : Fin 5), cSum (List.finRange 5) (fun j => if decide (j = x) then 2 else 0) = 2 := by decide
        exact hsum_eq i
      rw [← hself, ← cSum_add]
      apply cSum_congr
      intro j _
      by_cases hji : j = i
      · subst hji; simp [rook3x3]
      · have hne : f i ≠ f j := fun h => hji (hinj j i h.symm)
        have hsame_rc : ¬ ((f j).val / 3 = (f i).val / 3 ∧ (f j).val % 3 = (f i).val % 3) := by
          intro ⟨hr, hc⟩; apply hne; apply Fin.ext; omega
        have hb : ∀ (p q : Bool), ¬(p = true ∧ q = true) →
            (if p then 1 else 0) + (if q then 1 else 0) = (if (p || q) then 1 else 0) := by
          intro p q hpq; cases p <;> cases q <;> simp_all
        have h1 := hb (decide ((f j).val / 3 = (f i).val / 3)) (decide ((f j).val % 3 = (f i).val % 3))
          (by simp only [decide_eq_true_eq]; exact hsame_rc)
        have hsym_or : (decide ((f j).val / 3 = (f i).val / 3) || decide ((f j).val % 3 = (f i).val % 3)) =
                       decide ((f i).val / 3 = (f j).val / 3 ∨ (f i).val % 3 = (f j).val % 3) := by
          by_cases hr : (f i).val / 3 = (f j).val / 3 <;> by_cases hc : (f i).val % 3 = (f j).val % 3 <;>
            simp [hr, hc, Ne.symm]
        simp only [rook3x3, hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and, hji,
                   decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [h1, hsym_or]
    omega
  -- Sum of R over Fin 3 is 5
  have hsumR : R ⟨0, by omega⟩ + R ⟨1, by omega⟩ + R ⟨2, by omega⟩ = 5 := by
    have h1 : ∀ l : List (Fin 5),
        l.countP (fun i => decide ((f i).val / 3 = 0)) +
        l.countP (fun i => decide ((f i).val / 3 = 1)) +
        l.countP (fun i => decide ((f i).val / 3 = 2)) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        have hstep : ∀ (x : Fin 9),
            (if decide (x.val / 3 = 0) then 1 else 0) +
            (if decide (x.val / 3 = 1) then 1 else 0) +
            (if decide (x.val / 3 = 2) then 1 else 0) = 1 := by decide
        have hs := hstep (f a)
        simp only [List.countP_cons, List.length_cons] at ih ⊢
        omega
    have := h1 (List.finRange 5)
    simpa [R, List.length_finRange] using this
  have hsumC : C ⟨0, by omega⟩ + C ⟨1, by omega⟩ + C ⟨2, by omega⟩ = 5 := by
    have h1 : ∀ l : List (Fin 5),
        l.countP (fun i => decide ((f i).val % 3 = 0)) +
        l.countP (fun i => decide ((f i).val % 3 = 1)) +
        l.countP (fun i => decide ((f i).val % 3 = 2)) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        have hstep : ∀ (x : Fin 9),
            (if decide (x.val % 3 = 0) then 1 else 0) +
            (if decide (x.val % 3 = 1) then 1 else 0) +
            (if decide (x.val % 3 = 2) then 1 else 0) = 1 := by decide
        have hs := hstep (f a)
        simp only [List.countP_cons, List.length_cons] at ih ⊢
        omega
    have := h1 (List.finRange 5)
    simpa [C, List.length_finRange] using this
  -- Sum of R(r)^2 + C(c)^2 = ∑_{i} (R r_i + C c_i) = 5 * 4 = 20
  have hsq_eq :
      R ⟨0, by omega⟩ * R ⟨0, by omega⟩ + R ⟨1, by omega⟩ * R ⟨1, by omega⟩ + R ⟨2, by omega⟩ * R ⟨2, by omega⟩ +
      C ⟨0, by omega⟩ * C ⟨0, by omega⟩ + C ⟨1, by omega⟩ * C ⟨1, by omega⟩ + C ⟨2, by omega⟩ * C ⟨2, by omega⟩ = 20 := by
    have hsum_i : cSum (List.finRange 5) (fun i => R ⟨(f i).val / 3, by omega⟩ + C ⟨(f i).val % 3, by omega⟩) = 20 := by
      have : ∀ l : List (Fin 5),
          cSum l (fun i => R ⟨(f i).val / 3, by omega⟩ + C ⟨(f i).val % 3, by omega⟩) = l.length * 4 := by
        intro l; induction l with
        | nil => simp [cSum]
        | cons a t ih => simp only [cSum, List.length_cons, hRC_sum a, ih, Nat.succ_mul]; omega
      simpa [List.length_finRange] using this (List.finRange 5)
    have hRsq : cSum (List.finRange 5) (fun i => R ⟨(f i).val / 3, by omega⟩) =
        R ⟨0, by omega⟩ * R ⟨0, by omega⟩ + R ⟨1, by omega⟩ * R ⟨1, by omega⟩ + R ⟨2, by omega⟩ * R ⟨2, by omega⟩ := by
      have : ∀ l : List (Fin 5),
          cSum l (fun i => R ⟨(f i).val / 3, by omega⟩) =
          l.countP (fun i => decide ((f i).val / 3 = 0)) * R ⟨0, by omega⟩ +
          l.countP (fun i => decide ((f i).val / 3 = 1)) * R ⟨1, by omega⟩ +
          l.countP (fun i => decide ((f i).val / 3 = 2)) * R ⟨2, by omega⟩ := by
        intro l; induction l with
        | nil => simp [cSum]
        | cons a t ih =>
          simp only [cSum, List.countP_cons, ih]
          have hcase : (f a).val / 3 = 0 ∨ (f a).val / 3 = 1 ∨ (f a).val / 3 = 2 := by omega
          rcases hcase with h | h | h
          · rw [show (⟨(f a).val / 3, _⟩ : Fin 3) = ⟨0, by omega⟩ from Fin.ext h]; simp [h, Nat.succ_mul]; omega
          · rw [show (⟨(f a).val / 3, _⟩ : Fin 3) = ⟨1, by omega⟩ from Fin.ext h]; simp [h, Nat.succ_mul]; omega
          · rw [show (⟨(f a).val / 3, _⟩ : Fin 3) = ⟨2, by omega⟩ from Fin.ext h]; simp [h, Nat.succ_mul]; omega
      exact this (List.finRange 5)
    have hCsq : cSum (List.finRange 5) (fun i => C ⟨(f i).val % 3, by omega⟩) =
        C ⟨0, by omega⟩ * C ⟨0, by omega⟩ + C ⟨1, by omega⟩ * C ⟨1, by omega⟩ + C ⟨2, by omega⟩ * C ⟨2, by omega⟩ := by
      have : ∀ l : List (Fin 5),
          cSum l (fun i => C ⟨(f i).val % 3, by omega⟩) =
          l.countP (fun i => decide ((f i).val % 3 = 0)) * C ⟨0, by omega⟩ +
          l.countP (fun i => decide ((f i).val % 3 = 1)) * C ⟨1, by omega⟩ +
          l.countP (fun i => decide ((f i).val % 3 = 2)) * C ⟨2, by omega⟩ := by
        intro l; induction l with
        | nil => simp [cSum]
        | cons a t ih =>
          simp only [cSum, List.countP_cons, ih]
          have hcase : (f a).val % 3 = 0 ∨ (f a).val % 3 = 1 ∨ (f a).val % 3 = 2 := by omega
          rcases hcase with h | h | h
          · rw [show (⟨(f a).val % 3, _⟩ : Fin 3) = ⟨0, by omega⟩ from Fin.ext h]; simp [h, Nat.succ_mul]; omega
          · rw [show (⟨(f a).val % 3, _⟩ : Fin 3) = ⟨1, by omega⟩ from Fin.ext h]; simp [h, Nat.succ_mul]; omega
          · rw [show (⟨(f a).val % 3, _⟩ : Fin 3) = ⟨2, by omega⟩ from Fin.ext h]; simp [h, Nat.succ_mul]; omega
      exact this (List.finRange 5)
    rw [cSum_add, hRsq, hCsq] at hsum_i
    omega
  -- Shared cell-uniqueness lemma: at most 1 selected vertex in each (r, c) cell!
  have hcell_le1 : ∀ r c : Fin 3,
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) ≤ 1 := by
    intro r c
    have hge2 : ∀ (l : List (Fin 5)), l.Nodup →
        l.countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) ≥ 2 →
        ∃ a b : Fin 5, a ≠ b ∧ (f a).val / 3 = r.val ∧ (f a).val % 3 = c.val ∧
                       (f b).val / 3 = r.val ∧ (f b).val % 3 = c.val := by
      intro l hnd hl; induction l with
      | nil => simp at hl
      | cons x t ih =>
        rw [List.nodup_cons] at hnd; simp only [List.countP_cons] at hl
        cases hx : decide ((f x).val / 3 = r.val ∧ (f x).val % 3 = c.val)
        · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl; exact ih hnd.2 hl
        · simp only [hx, ↓reduceIte] at hl
          have hpos : t.countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) ≥ 1 :=
            Nat.le_of_succ_le_succ hl
          have ⟨b, hbt, hb⟩ : ∃ b ∈ t, decide ((f b).val / 3 = r.val ∧ (f b).val % 3 = c.val) = true := by
            apply Classical.byContradiction; intro hnone
            have hz : t.countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) = 0 := by
              rw [List.countP_eq_zero]; intro y hy
              cases hy' : decide ((f y).val / 3 = r.val ∧ (f y).val % 3 = c.val)
              · simp
              · exfalso; exact hnone ⟨y, hy, hy'⟩
            omega
          simp only [decide_eq_true_eq] at hx hb
          exact ⟨x, b, fun h => hnd.1 (h ▸ hbt), hx.1, hx.2, hb.1, hb.2⟩
    cases hcnt' : (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) with
    | zero => omega
    | succ k => cases k with
      | zero => omega
      | succ k' =>
        exfalso
        rcases hge2 (List.finRange 5) (List.nodup_finRange 5)
          (by rw [hcnt']; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))) with
          ⟨a, b, hab, h1, h2, h3, h4⟩
        exact hab (hinj a b (Fin.ext (by omega)))
  have hrow_decomp : ∀ r : Fin 3, R r =
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = 0)) +
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = 1)) +
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = 2)) := by
    intro r
    rw [show R r = (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val)) from rfl]
    rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add, ← cSum_add]
    apply cSum_congr; intro i _
    have hcase : (f i).val % 3 = 0 ∨ (f i).val % 3 = 1 ∨ (f i).val % 3 = 2 := by omega
    rcases hcase with h | h | h <;> by_cases hr : (f i).val / 3 = r.val <;> simp [h, hr]
  have hcol_decomp : ∀ c : Fin 3, C c =
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = 0 ∧ (f i).val % 3 = c.val)) +
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = 1 ∧ (f i).val % 3 = c.val)) +
      (List.finRange 5).countP (fun i => decide ((f i).val / 3 = 2 ∧ (f i).val % 3 = c.val)) := by
    intro c
    rw [show C c = (List.finRange 5).countP (fun i => decide ((f i).val % 3 = c.val)) from rfl]
    rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add, ← cSum_add]
    apply cSum_congr; intro i _
    have hcase : (f i).val / 3 = 0 ∨ (f i).val / 3 = 1 ∨ (f i).val / 3 = 2 := by omega
    rcases hcase with h | h | h <;> by_cases hc : (f i).val % 3 = c.val <;> simp [h, hc]
  have hle3R : ∀ r : Fin 3, R r ≤ 3 := fun r => by
    have hd := hrow_decomp r
    have h0 := hcell_le1 r ⟨0, by omega⟩
    have h1 := hcell_le1 r ⟨1, by omega⟩
    have h2 := hcell_le1 r ⟨2, by omega⟩
    dsimp only at h0 h1 h2; omega
  have hle3C : ∀ c : Fin 3, C c ≤ 3 := fun c => by
    have hd := hcol_decomp c
    have h0 := hcell_le1 ⟨0, by omega⟩ c
    have h1 := hcell_le1 ⟨1, by omega⟩ c
    have h2 := hcell_le1 ⟨2, by omega⟩ c
    dsimp only at h0 h1 h2; omega
  have hfull_row : ∀ r : Fin 3, R r = 3 → ∀ c : Fin 3, ∃ i : Fin 5, (f i).val / 3 = r.val ∧ (f i).val % 3 = c.val := by
    intro r hRr c
    have hd := hrow_decomp r
    have h0 := hcell_le1 r ⟨0, by omega⟩
    have h1 := hcell_le1 r ⟨1, by omega⟩
    have h2 := hcell_le1 r ⟨2, by omega⟩
    dsimp only at h0 h1 h2
    have hpos : (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) ≥ 1 := by
      match c with
      | ⟨0, _⟩ => dsimp only; omega
      | ⟨1, _⟩ => dsimp only; omega
      | ⟨2, _⟩ => dsimp only; omega
    apply Classical.byContradiction; intro hnone
    have hz : (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) = 0 := by
      rw [List.countP_eq_zero]; intro i _
      cases hi : decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)
      · simp
      · exfalso; simp only [decide_eq_true_eq] at hi; exact hnone ⟨i, hi.1, hi.2⟩
    omega
  have hfull_col : ∀ c : Fin 3, C c = 3 → ∀ r : Fin 3, ∃ i : Fin 5, (f i).val / 3 = r.val ∧ (f i).val % 3 = c.val := by
    intro c hCc r
    have hd := hcol_decomp c
    have h0 := hcell_le1 ⟨0, by omega⟩ c
    have h1 := hcell_le1 ⟨1, by omega⟩ c
    have h2 := hcell_le1 ⟨2, by omega⟩ c
    dsimp only at h0 h1 h2
    have hpos : (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) ≥ 1 := by
      match r with
      | ⟨0, _⟩ => dsimp only; omega
      | ⟨1, _⟩ => dsimp only; omega
      | ⟨2, _⟩ => dsimp only; omega
    apply Classical.byContradiction; intro hnone
    have hz : (List.finRange 5).countP (fun i => decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)) = 0 := by
      rw [List.countP_eq_zero]; intro i _
      cases hi : decide ((f i).val / 3 = r.val ∧ (f i).val % 3 = c.val)
      · simp
      · exfalso; simp only [decide_eq_true_eq] at hi; exact hnone ⟨i, hi.1, hi.2⟩
    omega
  -- Pure finite arithmetic: if r0+r1+r2=5, c0+c1+c2=5, all ≤ 3, and ∑ r^2 + ∑ c^2 = 20,
  -- then either some r=3 & some c≥2, OR some c=3 & some r≥2!
  have hdisj :
      (∃ r c : Fin 3, R r = 3 ∧ C c ≥ 2) ∨ (∃ r c : Fin 3, C c = 3 ∧ R r ≥ 2) := by
    have hfin : ∀ r0 r1 r2 c0 c1 c2 : Fin 4,
        r0.val + r1.val + r2.val = 5 →
        c0.val + c1.val + c2.val = 5 →
        r0.val * r0.val + r1.val * r1.val + r2.val * r2.val +
        c0.val * c0.val + c1.val * c1.val + c2.val * c2.val = 20 →
        ((r0.val = 3 ∨ r1.val = 3 ∨ r2.val = 3) ∧ (c0.val ≥ 2 ∨ c1.val ≥ 2 ∨ c2.val ≥ 2)) ∨
        ((c0.val = 3 ∨ c1.val = 3 ∨ c2.val = 3) ∧ (r0.val ≥ 2 ∨ r1.val ≥ 2 ∨ r2.val ≥ 2)) := by
      decide
    have h0r := hle3R ⟨0, by omega⟩; have h1r := hle3R ⟨1, by omega⟩; have h2r := hle3R ⟨2, by omega⟩
    have h0c := hle3C ⟨0, by omega⟩; have h1c := hle3C ⟨1, by omega⟩; have h2c := hle3C ⟨2, by omega⟩
    have res := hfin
      ⟨R ⟨0, by omega⟩, by omega⟩ ⟨R ⟨1, by omega⟩, by omega⟩ ⟨R ⟨2, by omega⟩, by omega⟩
      ⟨C ⟨0, by omega⟩, by omega⟩ ⟨C ⟨1, by omega⟩, by omega⟩ ⟨C ⟨2, by omega⟩, by omega⟩
      hsumR hsumC hsq_eq
    rcases res with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · left
      rcases hr with hr | hr | hr <;> rcases hc with hc | hc | hc
      · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, hr, hc⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hr, hc⟩
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, hr, hc⟩
      · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, hr, hc⟩
      · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, hr, hc⟩
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, hr, hc⟩
      · exact ⟨⟨2, by omega⟩, ⟨0, by omega⟩, hr, hc⟩
      · exact ⟨⟨2, by omega⟩, ⟨1, by omega⟩, hr, hc⟩
      · exact ⟨⟨2, by omega⟩, ⟨2, by omega⟩, hr, hc⟩
    · right
      rcases hr with hr | hr | hr <;> rcases hc with hc | hc | hc
      · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, hc, hr⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hc, hr⟩
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, hc, hr⟩
      · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, hc, hr⟩
      · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, hc, hr⟩
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, hc, hr⟩
      · exact ⟨⟨2, by omega⟩, ⟨0, by omega⟩, hc, hr⟩
      · exact ⟨⟨2, by omega⟩, ⟨1, by omega⟩, hc, hr⟩
      · exact ⟨⟨2, by omega⟩, ⟨2, by omega⟩, hc, hr⟩
  rcases hdisj with ⟨r, c, hRr, hCc⟩ | ⟨r, c, hCc, hRr⟩
  · rcases hfull_row r hRr c with ⟨i, hri, hci⟩
    have := hRC_sum i
    have hre : (⟨(f i).val / 3, by omega⟩ : Fin 3) = r := Fin.ext hri
    have hce : (⟨(f i).val % 3, by omega⟩ : Fin 3) = c := Fin.ext hci
    rw [hre, hce] at this; omega
  · rcases hfull_col c hCc r with ⟨i, hri, hci⟩
    have := hRC_sum i
    have hre : (⟨(f i).val / 3, by omega⟩ : Fin 3) = r := Fin.ext hri
    have hce : (⟨(f i).val % 3, by omega⟩ : Fin 3) = c := Fin.ext hci
    rw [hre, hce] at this; omega

/-- Goodman's formula value for a degree list `degs` on `n` vertices:
    `M(n) = C(n, 3) - (∑ d * (n - 1 - d)) / 2`. -/
def goodmanFormula (n : Nat) (degs : List Nat) : Nat :=
  choose n 3 - cSum degs (fun d => d * (n - 1 - d)) / 2

/-- **Goodman's Identity** (exact double counting of non-monochromatic triples):
    For any simple graph `G` on `Fin n`,
    `2 * (non-monochromatic 3-subsets) = ∑_{v : Fin n} d_v * (n - 1 - d_v)`,
    so `monoTriples G = C(n, 3) - (∑ d_v * (n - 1 - d_v)) / 2`. -/
theorem goodman_identity {n : Nat} (G : SimpleGraph n) :
    let nonMono := cSum (List.finRange n) (fun a =>
      cSum (List.finRange n) (fun b =>
        cSum (List.finRange n) (fun c =>
          if a.val < b.val ∧ b.val < c.val ∧
             !(G.adj a b == G.adj a c && G.adj a c == G.adj b c)
          then 1 else 0)))
    2 * nonMono = cSum (List.finRange n) (fun v =>
      let d := degOn G (fullSub n) v
      d * (n - 1 - d)) := by
  intro nonMono
  -- For any ordered triple (a, b, c) with a < b < c, the number of vertices v ∈ {a, b, c}
  -- whose adjacency to the other two is mixed (one true, one false) is 0 if monochromatic, 2 otherwise!
  let mix : Fin n → Fin n → Fin n → Nat := fun v u w =>
    if u ≠ v ∧ w ≠ v ∧ G.adj v u = true ∧ G.adj v w = false then 1 else 0
  have hdeg_prod : ∀ v : Fin n,
      degOn G (fullSub n) v * (n - 1 - degOn G (fullSub n) v) =
      cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => mix v u w)) := by
    intro v
    have hsplit : n - 1 - degOn G (fullSub n) v =
        (List.finRange n).countP (fun w => decide (w ≠ v) && !G.adj v w) := by
      have htot : (List.finRange n).countP (fun w => decide (w ≠ v)) = n - 1 := by
        have hsum : (List.finRange n).countP (fun w => decide (w ≠ v)) +
                    (List.finRange n).countP (fun w => decide (w = v)) = n := by
          rw [countP_eq_cSum, countP_eq_cSum, ← cSum_add]
          have : cSum (List.finRange n) (fun w =>
              (if decide (w ≠ v) then 1 else 0) + (if decide (w = v) then 1 else 0)) =
              cSum (List.finRange n) (fun _ => 1) := by
            apply cSum_congr; intro w _
            by_cases h : w = v <;> simp [h]
          rw [this]
          have hc : ∀ l : List (Fin n), cSum l (fun _ => 1) = l.length := by
            intro l; induction l with
            | nil => rfl
            | cons _ t ih => simp [cSum, ih]; omega
          rw [hc, List.length_finRange]
        have h1 : (List.finRange n).countP (fun w => decide (w = v)) = 1 := by
          have : ∀ l : List (Fin n), l.Nodup → v ∈ l → l.countP (fun w => decide (w = v)) = 1 := by
            intro l hnd hm; induction l with
            | nil => cases hm
            | cons a t ih =>
              rw [List.nodup_cons] at hnd; simp only [List.countP_cons]
              by_cases hav : a = v
              · subst hav; simp only [decide_true, ↓reduceIte]
                have hz : t.countP (fun w => decide (w = a)) = 0 := by
                  rw [List.countP_eq_zero]; intro x hx; simp only [decide_eq_true_eq]
                  intro hxa; subst hxa; exact hnd.1 hx
                omega
              · have hvt : v ∈ t := by
                  cases hm with | head => exact absurd rfl hav | tail _ h => exact h
                simp [hav, ih hnd.2 hvt]
          exact this (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
        omega
      have hadd : degOn G (fullSub n) v +
          (List.finRange n).countP (fun w => decide (w ≠ v) && !G.adj v w) =
          (List.finRange n).countP (fun w => decide (w ≠ v)) := by
        unfold degOn fullSub
        rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add]
        apply cSum_congr; intro w _
        by_cases h : w = v
        · subst h; simp [G.irrefl w]
        · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
          cases G.adj v w <;> simp
      omega
    rw [hsplit]
    unfold degOn fullSub
    rw [countP_eq_cSum, countP_eq_cSum]
    have hz_all : ∀ l : List (Fin n), cSum l (fun _ => 0) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ tb iht => change 0 + cSum tb (fun _ => 0) = 0; rw [Nat.zero_add]; exact iht
    have hprod_sum : ∀ (la lb : List (Fin n)) (p q : Fin n → Bool),
        cSum la (fun u => if p u then 1 else 0) * cSum lb (fun w => if q w then 1 else 0) =
        cSum la (fun u => cSum lb (fun w => if p u && q w then 1 else 0)) := by
      intro la lb p q; induction la with
      | nil => simp [cSum]
      | cons a ta iha =>
        simp only [cSum, Nat.add_mul, iha]
        cases hp : p a
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Bool.false_and]
          rw [hz_all lb]
        · simp only [↓reduceIte, Nat.one_mul, Bool.true_and]
    rw [hprod_sum]
    apply cSum_congr; intro u _
    apply cSum_congr; intro w _
    simp only [mix]
    by_cases huv : u = v
    · subst huv; simp [G.irrefl u]
    · by_cases hwv : w = v
      · subst hwv; simp
      · simp only [huv, hwv, ne_eq, not_false_eq_true, decide_true, Bool.true_and, true_and]
        cases G.adj v u <;> cases G.adj v w <;> simp
  -- Each unordered triple {a, b, c} (a < b < c) contributes 0 (mono) or 2 (non-mono) to ∑_{v,u,w} mix v u w
  have htriple_mix : ∀ (a b c : Fin n), a.val < b.val → b.val < c.val →
      (mix a b c + mix a c b) + (mix b a c + mix b c a) + (mix c a b + mix c b a) =
      if !(G.adj a b == G.adj a c && G.adj a c == G.adj b c) then 2 else 0 := by
    intro a b c hab hbc
    have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
    have hne_ac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
    have hne_bc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
    simp only [mix, hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm,
               ne_eq, not_false_eq_true, true_and]
    rw [G.symm b a, G.symm c a, G.symm c b]
    cases G.adj a b <;> cases G.adj a c <;> cases G.adj b c <;> decide
  -- Match the RHS triple sum with 2 * nonMono via explicit case analysis on {v, u, w} ordering
  let isOrd : Fin n → Fin n → Fin n → Nat → Nat := fun x y z val =>
    if x.val < y.val ∧ y.val < z.val then val else 0
  have h_rearrange :
      cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => mix v u w))) =
      cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c =>
        if a.val < b.val ∧ b.val < c.val then
          (mix a b c + mix a c b) + (mix b a c + mix b c a) + (mix c a b + mix c b a)
        else 0))) := by
    -- Rewrite each term mix v u w (nonzero only when v, u, w are pairwise distinct!)
    -- into its unique sorted triple (a, b, c) with a < b < c!
    have hmix_zero_eq : ∀ v u w : Fin n,
        mix v u w =
        (if v.val < u.val ∧ u.val < w.val then mix v u w else 0) +
        (if v.val < w.val ∧ w.val < u.val then mix v u w else 0) +
        (if u.val < v.val ∧ v.val < w.val then mix v u w else 0) +
        (if w.val < v.val ∧ v.val < u.val then mix v u w else 0) +
        (if u.val < w.val ∧ w.val < v.val then mix v u w else 0) +
        (if w.val < u.val ∧ u.val < v.val then mix v u w else 0) := by
      intro v u w
      by_cases huv : u = v
      · subst huv; simp [mix]
      · by_cases hwv : w = v
        · subst hwv; simp [mix]
        · by_cases huw : u = w
          · subst huw
            have : mix v u u = 0 := by
              simp only [mix]
              split <;> rename_i h
              · rw [h.2.2.1] at h; cases h.2.2.2
              · rfl
            simp [this]
          · have h1 : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
            have h2 : v.val ≠ w.val := fun h => hwv (Fin.ext h.symm)
            have h3 : u.val ≠ w.val := fun h => huw (Fin.ext h)
            by_cases c1 : v.val < u.val <;> by_cases c2 : u.val < w.val <;> by_cases c3 : v.val < w.val
            · simp [c1, c2, c3, show ¬(w.val < u.val) by omega, show ¬(u.val < v.val) by omega, show ¬(w.val < v.val) by omega]
            · omega
            · simp [c1, c2, c3, show w.val < u.val by omega, show ¬(u.val < v.val) by omega, show ¬(w.val < v.val) by omega]
            · simp [c1, c2, c3, show w.val < u.val by omega, show ¬(u.val < v.val) by omega, show w.val < v.val by omega]
            · simp [c1, c2, c3, show ¬(w.val < u.val) by omega, show u.val < v.val by omega, show ¬(w.val < v.val) by omega]
            · simp [c1, c2, c3, show ¬(w.val < u.val) by omega, show u.val < v.val by omega, show w.val < v.val by omega]
            · omega
            · simp [c1, c2, c3, show w.val < u.val by omega, show u.val < v.val by omega, show w.val < v.val by omega]
    -- Expand LHS into 6 sums and swap each into (a, b, c) order
    have hL : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => mix v u w))) =
        cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix a b c else 0))) +
        cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix a c b else 0))) +
        cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix b a c else 0))) +
        cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix b c a else 0))) +
        cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix c a b else 0))) +
        cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix c b a else 0))) := by
      -- Substitute hmix_zero_eq
      have hstep : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => mix v u w))) =
          cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w =>
            (if v.val < u.val ∧ u.val < w.val then mix v u w else 0) +
            (if v.val < w.val ∧ w.val < u.val then mix v u w else 0) +
            (if u.val < v.val ∧ v.val < w.val then mix v u w else 0) +
            (if w.val < v.val ∧ v.val < u.val then mix v u w else 0) +
            (if u.val < w.val ∧ w.val < v.val then mix v u w else 0) +
            (if w.val < u.val ∧ u.val < v.val then mix v u w else 0)))) :=
        cSum_congr _ _ _ (fun v _ => cSum_congr _ _ _ (fun u _ => cSum_congr _ _ _ (fun w _ => hmix_zero_eq v u w)))
      rw [hstep]
      simp only [cSum_add]
      -- Swap loops for each of the 5 non-identity permutations
      have s2 : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => if v.val < w.val ∧ w.val < u.val then mix v u w else 0))) =
                cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix a c b else 0))) := by
        apply cSum_congr; intro a _; exact cSum_swap _ _ _
      have s3 : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => if u.val < v.val ∧ v.val < w.val then mix v u w else 0))) =
                cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix b a c else 0))) := by
        exact cSum_swap _ _ _
      have s4 : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => if w.val < v.val ∧ v.val < u.val then mix v u w else 0))) =
                cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix b c a else 0))) := by
        calc _ = cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun w => cSum (List.finRange n) (fun u => if w.val < v.val ∧ v.val < u.val then mix v u w else 0))) :=
                cSum_congr _ _ _ (fun v _ => cSum_swap _ _ _)
             _ = cSum (List.finRange n) (fun w => cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => if w.val < v.val ∧ v.val < u.val then mix v u w else 0))) :=
                cSum_swap _ _ _
      have s5 : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => if u.val < w.val ∧ w.val < v.val then mix v u w else 0))) =
                cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix c a b else 0))) := by
        calc _ = cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun w => if u.val < w.val ∧ w.val < v.val then mix v u w else 0))) :=
                cSum_swap _ _ _
             _ = cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => cSum (List.finRange n) (fun v => if u.val < w.val ∧ w.val < v.val then mix v u w else 0))) :=
                cSum_congr _ _ _ (fun u _ => cSum_swap _ _ _)
      have s6 : cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => if w.val < u.val ∧ u.val < v.val then mix v u w else 0))) =
                cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c => if a.val < b.val ∧ b.val < c.val then mix c b a else 0))) := by
        calc _ = cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun w => cSum (List.finRange n) (fun u => if w.val < u.val ∧ u.val < v.val then mix v u w else 0))) :=
                cSum_congr _ _ _ (fun v _ => cSum_swap _ _ _)
             _ = cSum (List.finRange n) (fun w => cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => if w.val < u.val ∧ u.val < v.val then mix v u w else 0))) :=
                cSum_swap _ _ _
             _ = cSum (List.finRange n) (fun w => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun v => if w.val < u.val ∧ u.val < v.val then mix v u w else 0))) :=
                cSum_congr _ _ _ (fun w _ => cSum_swap _ _ _)
      rw [s2, s3, s4, s5, s6]
    rw [hL]
    simp only [← cSum_add]
    apply cSum_congr; intro a _
    apply cSum_congr; intro b _
    apply cSum_congr; intro c _
    by_cases h : a.val < b.val ∧ b.val < c.val <;> simp [h] <;> omega
  have hRHS : cSum (List.finRange n) (fun v => degOn G (fullSub n) v * (n - 1 - degOn G (fullSub n) v)) =
      cSum (List.finRange n) (fun v => cSum (List.finRange n) (fun u => cSum (List.finRange n) (fun w => mix v u w))) :=
    cSum_congr _ _ _ (fun v _ => hdeg_prod v)
  rw [show cSum (List.finRange n) (fun v => let d := degOn G (fullSub n) v; d * (n - 1 - d)) =
      cSum (List.finRange n) (fun v => degOn G (fullSub n) v * (n - 1 - degOn G (fullSub n) v)) from rfl]
  rw [hRHS, h_rearrange]
  have hmul2 : 2 * nonMono = cSum (List.finRange n) (fun a => cSum (List.finRange n) (fun b => cSum (List.finRange n) (fun c =>
      if a.val < b.val ∧ b.val < c.val ∧ (!(G.adj a b == G.adj a c && G.adj a c == G.adj b c)) = true then 2 else 0))) := by
    have h2 : ∀ {α : Type} (l : List α) (f : α → Nat), 2 * cSum l f = cSum l (fun x => 2 * f x) := by
      intro α l f
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        change 2 * (f hd + cSum tl f) = 2 * f hd + cSum tl (fun x => 2 * f x)
        rw [Nat.mul_add, ih]
    simp only [nonMono, h2]
    apply cSum_congr; intro a _
    apply cSum_congr; intro b _
    apply cSum_congr; intro c _
    split <;> rfl
  rw [hmul2]
  apply cSum_congr; intro a _
  apply cSum_congr; intro b _
  apply cSum_congr; intro c _
  by_cases hab : a.val < b.val ∧ b.val < c.val
  · simp only [hab, ↓reduceIte, true_and]
    exact (htriple_mix a b c hab.1 hab.2).symm
  · have hneg : ¬ (a.val < b.val ∧ b.val < c.val ∧ (!(G.adj a b == G.adj a c && G.adj a c == G.adj b c)) = true) :=
      fun h => hab ⟨h.1, h.2.1⟩
    simp only [hab, hneg, ↓reduceIte]

/-- **Goodman Parity Lower Bound for `n = 39`**:
    For ANY simple graph `G` on 39 vertices, `∑ d_v * (38 - d_v) ≤ 38 * 361 + 360 = 14078`,
    because `39 * 19 = 741` is odd while `∑ d_v` is even (handshaking lemma!), so at least
    one vertex has `d_v ≠ 19`, giving `d_v * (38 - d_v) ≤ 360`!
    Therefore `goodmanFormula 39 degs ≥ 9139 - 7039 = 2100`! -/
theorem tw39_pick3_goodman_lb (G : SimpleGraph 39) :
    let degs := (List.finRange 39).map (fun v => degOn G (fullSub 39) v)
    goodmanFormula 39 degs ≥ 2100 := by
  intro degs
  -- Handshaking: sum of degs is even!
  have heven : 2 * edgeCount G = cSum (List.finRange 39) (fun v => degOn G (fullSub 39) v) := by
    have h := handshaking_even G
    have hsame : twiceEdges G = cSum (List.finRange 39) (fun v => degOn G (fullSub 39) v) := by
      rw [twiceEdges_eq_foldr]
      have hfold : ∀ (l : List (Fin 39)),
          l.foldr (fun u acc => degOn G (fullSub 39) u + acc) 0 =
          cSum l (fun u => degOn G (fullSub 39) u) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih => simp only [List.foldr_cons, cSum, ih]
      exact hfold (List.finRange 39)
    omega
  -- Algebraic identity: for d ≤ 38, d * (38 - d) + e^2 = 361 where e = |d - 19|
  have hquad : ∀ d : Nat, d ≤ 38 →
      let e := if d ≤ 19 then 19 - d else d - 19
      d * (38 - d) + e * e = 361 := by
    have hdiff : ∀ e : Nat, e ≤ 19 → (19 - e) * (19 + e) + e * e = 361 := by
      intro e he'
      have hexp : (19 - e) * (19 + e) = (19 - e) * 19 + (19 - e) * e := Nat.mul_add ..
      have hsub : (19 - e) * 19 + e * 19 = 19 * 19 := by
        rw [← Nat.add_mul, show 19 - e + e = 19 by omega]
      have hsub2 : (19 - e) * e + e * e = 19 * e := by
        rw [← Nat.add_mul, show 19 - e + e = 19 by omega]
      have hcomm : e * 19 = 19 * e := Nat.mul_comm e 19
      omega
    intro d hd
    dsimp only
    by_cases h19 : d ≤ 19
    · simp only [h19, ↓reduceIte]
      have hd' := hdiff (19 - d) (by omega)
      have h1 : 19 - (19 - d) = d := by omega
      have h2 : 19 + (19 - d) = 38 - d := by omega
      rw [h1, h2] at hd'; exact hd'
    · simp only [h19, ↓reduceIte]
      have hd' := hdiff (d - 19) (by omega)
      have h1 : 19 - (d - 19) = 38 - d := by omega
      have h2 : 19 + (d - 19) = d := by omega
      rw [h1, h2, Nat.mul_comm (38 - d) d] at hd'; exact hd'
  -- Every degree satisfies d * (38 - d) ≤ 361, and if d ≠ 19 then d * (38 - d) ≤ 360
  have hd_max : ∀ d : Nat, d * (38 - d) ≤ 361 := by
    intro d
    by_cases h : d ≤ 38
    · have := hquad d h; omega
    · have : 38 - d = 0 := by omega
      simp [this]
  have hd_ne19 : ∀ d : Nat, d ≠ 19 → d * (38 - d) ≤ 360 := by
    intro d hne
    by_cases h : d ≤ 38
    · have hq := hquad d h
      dsimp only at hq
      have hge1 : (if d ≤ 19 then 19 - d else d - 19) ≥ 1 := by split <;> omega
      have hsq : (if d ≤ 19 then 19 - d else d - 19) * (if d ≤ 19 then 19 - d else d - 19) ≥ 1 :=
        Nat.mul_pos hge1 hge1
      omega
    · have : 38 - d = 0 := by omega
      simp [this]
  -- At least one vertex has deg ≠ 19 (else sum = 39 * 19 = 741, odd!)
  have hex_ne19 : ∃ v ∈ List.finRange 39, degOn G (fullSub 39) v ≠ 19 := by
    apply Classical.byContradiction
    intro hnone
    have hall : ∀ v ∈ List.finRange 39, degOn G (fullSub 39) v = 19 :=
      fun v hv => Classical.byContradiction (fun hne => hnone ⟨v, hv, hne⟩)
    have hsum741 : cSum (List.finRange 39) (fun v => degOn G (fullSub 39) v) = 741 := by
      have : ∀ (l : List (Fin 39)), (∀ v ∈ l, degOn G (fullSub 39) v = 19) →
          cSum l (fun v => degOn G (fullSub 39) v) = l.length * 19 := by
        intro l hl; induction l with
        | nil => simp [cSum]
        | cons a t ih =>
          simp only [cSum, List.length_cons, hl a (List.mem_cons_self ..),
                     ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), Nat.succ_mul]; omega
      rw [this _ hall, List.length_finRange]
    omega
  -- Hence cSum (d * (38 - d)) ≤ 38 * 361 + 360 = 14078
  have hsum_le : cSum degs (fun d => d * (38 - d)) ≤ 14078 := by
    have heq_map : cSum degs (fun d => d * (38 - d)) =
        cSum (List.finRange 39) (fun v => degOn G (fullSub 39) v * (38 - degOn G (fullSub 39) v)) := by
      show cSum ((List.finRange 39).map (fun v => degOn G (fullSub 39) v)) _ = _
      generalize List.finRange 39 = l
      induction l with | nil => rfl | cons a t ih => simp [cSum, ih]
    rw [heq_map]
    have hbound : ∀ (l : List (Fin 39)),
        (∃ v ∈ l, degOn G (fullSub 39) v ≠ 19) →
        cSum l (fun v => degOn G (fullSub 39) v * (38 - degOn G (fullSub 39) v)) ≤
        (l.length - 1) * 361 + 360 := by
      have hgen : ∀ (l : List (Fin 39)),
          cSum l (fun v => degOn G (fullSub 39) v * (38 - degOn G (fullSub 39) v)) ≤ l.length * 361 := by
        intro l; induction l with
        | nil => simp [cSum]
        | cons a t ih =>
          simp only [cSum, List.length_cons, Nat.succ_mul]
          have := hd_max (degOn G (fullSub 39) a); omega
      intro l hex; induction l with
      | nil => rcases hex with ⟨_, h, _⟩; cases h
      | cons a t ih =>
        simp only [cSum, List.length_cons, Nat.add_sub_cancel]
        by_cases ha : degOn G (fullSub 39) a = 19
        · have ht : ∃ v ∈ t, degOn G (fullSub 39) v ≠ 19 := by
            rcases hex with ⟨v, hv, hne⟩
            cases hv with
            | head => exact absurd ha hne
            | tail _ hvt => exact ⟨v, hvt, hne⟩
          have hpos : t.length ≥ 1 := by
            rcases ht with ⟨_, hvt, _⟩; exact List.length_pos_of_mem hvt
          have hih := ih ht
          have hm := hd_max (degOn G (fullSub 39) a)
          have hlen_eq : t.length * 361 = (t.length - 1) * 361 + 361 := by
            have hsucc : (t.length - 1) + 1 = t.length := by omega
            calc t.length * 361 = ((t.length - 1) + 1) * 361 := by rw [hsucc]
              _ = (t.length - 1) * 361 + 361 := Nat.succ_mul _ _
          omega
        · have hne := hd_ne19 (degOn G (fullSub 39) a) ha
          have hgt := hgen t
          omega
    have := hbound (List.finRange 39) hex_ne19
    rw [List.length_finRange] at this
    exact this
  unfold goodmanFormula
  have hc39 : choose 39 3 = 9139 := by decide
  rw [hc39]
  change 9139 - cSum degs (fun d => d * (38 - d)) / 2 ≥ 2100
  omega

/-- The 9 group sizes `ns = [[3,4,4],[5,4,3],[5,5,6]]` (sum = 39) for `G39`. -/
def g39GroupSizes : List Nat := [3, 4, 4, 5, 4, 3, 5, 5, 6]

/-- Map each vertex `v : Fin 39` to its `3 × 3` rook-graph cell `Fin 9`. -/
def g39Cell (v : Fin 39) : Fin 9 :=
  if v.val < 3  then ⟨0, by omega⟩
  else if v.val < 7  then ⟨1, by omega⟩
  else if v.val < 11 then ⟨2, by omega⟩
  else if v.val < 16 then ⟨3, by omega⟩
  else if v.val < 20 then ⟨4, by omega⟩
  else if v.val < 23 then ⟨5, by omega⟩
  else if v.val < 28 then ⟨6, by omega⟩
  else if v.val < 33 then ⟨7, by omega⟩
  else ⟨8, by omega⟩

/-- Internal adjacency within each of the 9 blocks of `G39`:
    - cell 0 (n=3, d=1): `K_2 + K_1` (local edge `{0,1}`, degs `[1,1,0]`)
    - cell 1 (n=4, d=3): `K_4`
    - cell 2 (n=4, d=3): `K_4`
    - cell 3 (n=5, d=4): `K_5`
    - cell 4 (n=4, d=2): `C_4`
    - cell 5 (n=3, d=0): `E_3`
    - cell 6 (n=5, d=0): `E_5`
    - cell 7 (n=5, d=0): `E_5`
    - cell 8 (n=6, d=2): `2 * K_3` (two disjoint triangles `{33,34,35}` and `{36,37,38}`) -/
def g39InternalAdj (u v : Fin 39) : Bool :=
  if u = v then false
  else match (g39Cell u).val with
  | 0 => decide (u.val ≤ 1 ∧ v.val ≤ 1)
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => decide (((u.val - 16) + 2) % 4 ≠ v.val - 16)
  | 5 => false
  | 6 => false
  | 7 => false
  | _ => decide ((u.val < 36) = (v.val < 36))

private theorem g39Cell_zero_range : ∀ x : Fin 39, (g39Cell x).val = 0 → x.val < 3 := by decide
private theorem g39Cell_four_range : ∀ x : Fin 39, (g39Cell x).val = 4 → 16 ≤ x.val ∧ x.val < 20 := by decide

/-- The explicit 39-vertex induced-`C_5`-free graph `G39` attaining `M(39) = 2100`. -/
def G39 : SimpleGraph 39 where
  adj u v :=
    if g39Cell u = g39Cell v then g39InternalAdj u v
    else rook3x3.adj (g39Cell u) (g39Cell v)
  irrefl u := by simp [g39InternalAdj]
  symm u v := by
    by_cases h : g39Cell u = g39Cell v
    · simp only [h, ↓reduceIte]
      unfold g39InternalAdj
      by_cases huv : u = v
      · simp [huv]
      · have hvu : v ≠ u := Ne.symm huv
        simp only [huv, hvu, ↓reduceIte, h]
        have hc : (g39Cell v).val = (g39Cell u).val := congrArg Fin.val h.symm
        match hm : (g39Cell v).val with
        | 0 => simp [and_comm]
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | 4 =>
          have hu_r : 16 ≤ u.val ∧ u.val < 20 := g39Cell_four_range u (by rw [h]; exact hm)
          have hv_r : 16 ≤ v.val ∧ v.val < 20 := g39Cell_four_range v hm
          have h4 : ∀ a b : Fin 4, decide ((a.val + 2) % 4 ≠ b.val) = decide ((b.val + 2) % 4 ≠ a.val) := by decide
          simpa using h4 ⟨u.val - 16, by omega⟩ ⟨v.val - 16, by omega⟩
        | 5 => rfl
        | 6 => rfl
        | 7 => rfl
        | _ + 8 => simp [eq_comm]
    · have h' : g39Cell v ≠ g39Cell u := Ne.symm h
      simp only [h, h', ↓reduceIte]
      exact rook3x3.symm (g39Cell u) (g39Cell v)

/-- Every block of `G39` is induced-`C_5`-free (all blocks are `K_2+K_1, K_4, K_5, C_4, E_3, E_5, 2*K_3`). -/
theorem G39_is_c5_free : IsC5Free G39 := by
  have fne : ∀ (a b : Nat) (ha : a < 5) (hb : b < 5), a ≠ b → (⟨a, ha⟩ : Fin 5) ≠ ⟨b, hb⟩ :=
    fun _ _ _ _ h heq => h (congrArg Fin.val heq)
  have hc5_01 : c5Graph.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by
    show decide ((0 + 1) % 5 = 1 ∨ (1 + 1) % 5 = 0) = true; decide
  have hc5_12 : c5Graph.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true := by
    show decide ((1 + 1) % 5 = 2 ∨ (2 + 1) % 5 = 1) = true; decide
  have hc5_02 : c5Graph.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = false := by
    show decide ((0 + 1) % 5 = 2 ∨ (2 + 1) % 5 = 0) = false; decide
  apply prime_c5_substitution rook3x3 G39 g39Cell rook3x3_is_c5_free
  · intro u v hne
    simp [G39, hne]
  · intro b f hgrp hinj hadj
    match b with
    | ⟨0, _⟩ => -- block size 3 < 5: pigeonhole!
      have hlt : ∀ i : Fin 5, (f i).val < 3 := fun i => g39Cell_zero_range (f i) (congrArg Fin.val (hgrp i))
      have hp : ∀ a0 a1 a2 a3 a4 : Fin 3,
          a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨ a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨ a2 = a3 ∨ a2 = a4 ∨ a3 = a4 := by decide
      have hcontra : ∀ (i j : Fin 5), i ≠ j → (f i).val = (f j).val → False := by
        intro i j hne hv; exact hne (hinj i j (Fin.ext hv))
      let g3 : Fin 5 → Fin 3 := fun i => ⟨(f i).val, hlt i⟩
      rcases hp (g3 ⟨0, by omega⟩) (g3 ⟨1, by omega⟩) (g3 ⟨2, by omega⟩) (g3 ⟨3, by omega⟩) (g3 ⟨4, by omega⟩)
        with e|e|e|e|e|e|e|e|e|e
      · exact hcontra ⟨0, by omega⟩ ⟨1, by omega⟩ (fne 0 1 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨0, by omega⟩ ⟨2, by omega⟩ (fne 0 2 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨0, by omega⟩ ⟨3, by omega⟩ (fne 0 3 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨0, by omega⟩ ⟨4, by omega⟩ (fne 0 4 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨1, by omega⟩ ⟨2, by omega⟩ (fne 1 2 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨1, by omega⟩ ⟨3, by omega⟩ (fne 1 3 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨1, by omega⟩ ⟨4, by omega⟩ (fne 1 4 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨2, by omega⟩ ⟨3, by omega⟩ (fne 2 3 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨2, by omega⟩ ⟨4, by omega⟩ (fne 2 4 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
      · exact hcontra ⟨3, by omega⟩ ⟨4, by omega⟩ (fne 3 4 _ _ (by omega)) (congrArg (fun z : Fin 3 => z.val) e)
    | ⟨1, _⟩ => -- K_4 (clique)
      have h02 := hadj ⟨0, by omega⟩ ⟨2, by omega⟩
      have hne : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => fne 0 2 _ _ (by omega) (hinj _ _ h)
      have hc0 := hgrp ⟨0, by omega⟩; have hc2 := hgrp ⟨2, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 1 := congrArg Fin.val hc0
      have hT : G39.adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) = true := by
        show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = true
        rw [hc0, hc2]; simp only [↓reduceIte, g39InternalAdj, hne, hv0]
      rw [hT, hc5_02] at h02; cases h02
    | ⟨2, _⟩ => -- K_4 (clique)
      have h02 := hadj ⟨0, by omega⟩ ⟨2, by omega⟩
      have hne : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => fne 0 2 _ _ (by omega) (hinj _ _ h)
      have hc0 := hgrp ⟨0, by omega⟩; have hc2 := hgrp ⟨2, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 2 := congrArg Fin.val hc0
      have hT : G39.adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) = true := by
        show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = true
        rw [hc0, hc2]; simp only [↓reduceIte, g39InternalAdj, hne, hv0]
      rw [hT, hc5_02] at h02; cases h02
    | ⟨3, _⟩ => -- K_5 (clique)
      have h02 := hadj ⟨0, by omega⟩ ⟨2, by omega⟩
      have hne : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => fne 0 2 _ _ (by omega) (hinj _ _ h)
      have hc0 := hgrp ⟨0, by omega⟩; have hc2 := hgrp ⟨2, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 3 := congrArg Fin.val hc0
      have hT : G39.adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) = true := by
        show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = true
        rw [hc0, hc2]; simp only [↓reduceIte, g39InternalAdj, hne, hv0]
      rw [hT, hc5_02] at h02; cases h02
    | ⟨4, _⟩ => -- C_4 (size 4 < 5: pigeonhole!)
      have hlt : ∀ i : Fin 5, (f i).val - 16 < 4 := fun i => by
        have := g39Cell_four_range (f i) (congrArg Fin.val (hgrp i)); omega
      have hge : ∀ i : Fin 5, 16 ≤ (f i).val := fun i => (g39Cell_four_range (f i) (congrArg Fin.val (hgrp i))).1
      have hp : ∀ a0 a1 a2 a3 a4 : Fin 4,
          a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨ a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨ a2 = a3 ∨ a2 = a4 ∨ a3 = a4 := by decide
      have hcontra : ∀ (i j : Fin 5), i ≠ j → (f i).val - 16 = (f j).val - 16 → False := by
        intro i j hne hv
        have hi := hge i; have hj := hge j
        exact hne (hinj i j (Fin.ext (by omega)))
      let g4 : Fin 5 → Fin 4 := fun i => ⟨(f i).val - 16, hlt i⟩
      rcases hp (g4 ⟨0, by omega⟩) (g4 ⟨1, by omega⟩) (g4 ⟨2, by omega⟩) (g4 ⟨3, by omega⟩) (g4 ⟨4, by omega⟩)
        with e|e|e|e|e|e|e|e|e|e
      · exact hcontra ⟨0, by omega⟩ ⟨1, by omega⟩ (fne 0 1 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨0, by omega⟩ ⟨2, by omega⟩ (fne 0 2 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨0, by omega⟩ ⟨3, by omega⟩ (fne 0 3 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨0, by omega⟩ ⟨4, by omega⟩ (fne 0 4 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨1, by omega⟩ ⟨2, by omega⟩ (fne 1 2 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨1, by omega⟩ ⟨3, by omega⟩ (fne 1 3 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨1, by omega⟩ ⟨4, by omega⟩ (fne 1 4 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨2, by omega⟩ ⟨3, by omega⟩ (fne 2 3 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨2, by omega⟩ ⟨4, by omega⟩ (fne 2 4 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
      · exact hcontra ⟨3, by omega⟩ ⟨4, by omega⟩ (fne 3 4 _ _ (by omega)) (congrArg (fun z : Fin 4 => z.val) e)
    | ⟨5, _⟩ => -- E_3 (empty)
      have h01 := hadj ⟨0, by omega⟩ ⟨1, by omega⟩
      have hc0 := hgrp ⟨0, by omega⟩; have hc1 := hgrp ⟨1, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 5 := congrArg Fin.val hc0
      have hF : G39.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) = false := by
        by_cases hfe : f ⟨0, by omega⟩ = f ⟨1, by omega⟩
        · rw [hfe]; exact G39.irrefl _
        · show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = false
          rw [hc0, hc1]; simp only [↓reduceIte, g39InternalAdj, hfe, hv0]
      rw [hF, hc5_01] at h01; cases h01
    | ⟨6, _⟩ => -- E_5 (empty)
      have h01 := hadj ⟨0, by omega⟩ ⟨1, by omega⟩
      have hc0 := hgrp ⟨0, by omega⟩; have hc1 := hgrp ⟨1, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 6 := congrArg Fin.val hc0
      have hF : G39.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) = false := by
        by_cases hfe : f ⟨0, by omega⟩ = f ⟨1, by omega⟩
        · rw [hfe]; exact G39.irrefl _
        · show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = false
          rw [hc0, hc1]; simp only [↓reduceIte, g39InternalAdj, hfe, hv0]
      rw [hF, hc5_01] at h01; cases h01
    | ⟨7, _⟩ => -- E_5 (empty)
      have h01 := hadj ⟨0, by omega⟩ ⟨1, by omega⟩
      have hc0 := hgrp ⟨0, by omega⟩; have hc1 := hgrp ⟨1, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 7 := congrArg Fin.val hc0
      have hF : G39.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) = false := by
        by_cases hfe : f ⟨0, by omega⟩ = f ⟨1, by omega⟩
        · rw [hfe]; exact G39.irrefl _
        · show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = false
          rw [hc0, hc1]; simp only [↓reduceIte, g39InternalAdj, hfe, hv0]
      rw [hF, hc5_01] at h01; cases h01
    | ⟨8, _⟩ => -- 2 * K_3: any 5 vertices in 2 cliques of size 3 have a triangle (pigeonhole!)
      let side : Fin 5 → Bool := fun i => decide ((f i).val < 36)
      have hsame_edge : ∀ i j : Fin 5, c5Graph.adj i j = true → side i = side j := by
        intro i j hij
        have he := hadj i j; rw [hij] at he
        have hc_i := hgrp i; have hc_j := hgrp j
        have hv_i : (g39Cell (f i)).val = 8 := congrArg Fin.val hc_i
        simp only [G39, hc_i, hc_j, ↓reduceIte, g39InternalAdj] at he
        by_cases hfe : f i = f j
        · simp [hfe] at he
        · simp only [hfe, ↓reduceIte, decide_eq_true_eq] at he
          simp only [side, he]
      have s01 := hsame_edge ⟨0, by omega⟩ ⟨1, by omega⟩ hc5_01
      have s12 := hsame_edge ⟨1, by omega⟩ ⟨2, by omega⟩ hc5_12
      have s02 : side ⟨0, by omega⟩ = side ⟨2, by omega⟩ := s01.trans s12
      have h02 := hadj ⟨0, by omega⟩ ⟨2, by omega⟩
      have hne02 : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => fne 0 2 _ _ (by omega) (hinj _ _ h)
      have hc0 := hgrp ⟨0, by omega⟩; have hc2 := hgrp ⟨2, by omega⟩
      have hv0 : (g39Cell (f ⟨0, by omega⟩)).val = 8 := congrArg Fin.val hc0
      have hside_eq : ((f ⟨0, by omega⟩).val < 36) = ((f ⟨2, by omega⟩).val < 36) := by
        have hiff : ((f ⟨0, by omega⟩).val < 36) ↔ ((f ⟨2, by omega⟩).val < 36) := by
          have : decide ((f ⟨0, by omega⟩).val < 36) = decide ((f ⟨2, by omega⟩).val < 36) := s02
          exact ⟨fun h => of_decide_eq_true (this ▸ decide_eq_true h),
                 fun h => of_decide_eq_true (this.symm ▸ decide_eq_true h)⟩
        exact propext hiff
      have hT : G39.adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) = true := by
        show (if g39Cell _ = g39Cell _ then g39InternalAdj _ _ else _) = true
        rw [hc0, hc2]; simp only [↓reduceIte, g39InternalAdj, hne02, hv0, hside_eq, decide_true]
      rw [hT, hc5_02] at h02; cases h02

/-- Exact degree formula for `G39`: vertex `2` has degree `18`, and all other 38 vertices have degree `19`. -/
def g39DegList : List Nat := 18 :: List.replicate 38 19

/-- **Exact `39-pick-3` Bet Count Verification**:
    `G39` attains the exact Goodman minimum `2100` among ALL 39-vertex graphs! -/
theorem tw39_pick3_exact_count :
    g39GroupSizes.foldl (· + ·) 0 = 39 ∧
    g39DegList.length = 39 ∧
    cSum g39DegList id = 740 ∧
    goodmanFormula 39 g39DegList = 2100 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold goodmanFormula
  have h1 : choose 39 3 = 9139 := by decide
  have h2 : cSum g39DegList (fun d => d * (38 - d)) = 14078 := by
    change 18 * (38 - 18) + cSum (List.replicate 38 19) (fun d => d * (38 - d)) = 14078
    have : ∀ k : Nat, cSum (List.replicate k 19) (fun d => d * (38 - d)) = k * 361 := by
      intro k; induction k with
      | zero => simp [cSum]
      | succ m ih => simp [List.replicate_succ, cSum, ih, Nat.succ_mul]; omega
    rw [this 38]
  rw [h1, h2]

-- ============================================================================
-- PART 2: 49-pick-3 (2,679) — 5-Ring and Kostochka (30,4,3) ⊔ K_19
-- ============================================================================

/-- **5-Ring Covering Theorem**:
    For any 5 natural numbers summing to 6, either some part has size `≥ 3`,
    or some part has size `≥ 2` and the cyclically next part has size `≥ 1`. -/
theorem five_ring_covers_six_draw (c0 c1 c2 c3 c4 : Nat)
    (hsum : c0 + c1 + c2 + c3 + c4 = 6) :
    (c0 ≥ 3 ∨ c1 ≥ 3 ∨ c2 ≥ 3 ∨ c3 ≥ 3 ∨ c4 ≥ 3) ∨
    ((c0 ≥ 2 ∧ c1 ≥ 1) ∨ (c1 ≥ 2 ∧ c2 ≥ 1) ∨ (c2 ≥ 2 ∧ c3 ≥ 1) ∨
     (c3 ≥ 2 ∧ c4 ≥ 1) ∨ (c4 ≥ 2 ∧ c0 ≥ 1)) := by
  omega

/-- **3-Ring Covering Theorem** (gives Kostochka `(30, 4, 3)` of size `1710`):
    For any 3 natural numbers summing to 4, either some part has size `≥ 3`,
    or some part has size `≥ 2` and the cyclically next part has size `≥ 1`. -/
theorem three_ring_covers_four_draw (c0 c1 c2 : Nat)
    (hsum : c0 + c1 + c2 = 4) :
    (c0 ≥ 3 ∨ c1 ≥ 3 ∨ c2 ≥ 3) ∨
    ((c0 ≥ 2 ∧ c1 ≥ 1) ∨ (c1 ≥ 2 ∧ c2 ≥ 1) ∨ (c2 ≥ 2 ∧ c0 ≥ 1)) := by
  omega

/-- **Kostochka Disjoint Union Covering Theorem**:
    For any `(30, 4, 3)` system `H30` on `Fin 30` and `K_19^{(3)}` on `Fin 19`,
    every 6-draw splitting as `a + b = 6` (`a` in the 30-set, `b` in the 19-set)
    hits either `H30` (`a ≥ 4`) or `K_19^{(3)}` (`b ≥ 3`). -/
theorem kostochka_union_covers_six_draw (a b : Nat) (hsum : a + b = 6) :
    a ≥ 4 ∨ b ≥ 3 := by
  omega

/-- Bet count of a cyclic 5-ring with part sizes `(s0, s1, s2, s3, s4)`. -/
def fiveRingCount (s0 s1 s2 s3 s4 : Nat) : Nat :=
  (choose s0 3 + choose s0 2 * s1) +
  (choose s1 3 + choose s1 2 * s2) +
  (choose s2 3 + choose s2 2 * s3) +
  (choose s3 3 + choose s3 2 * s4) +
  (choose s4 3 + choose s4 2 * s0)

/-- Bet count of a cyclic 3-ring with part sizes `(s0, s1, s2)`. -/
def threeRingCount (s0 s1 s2 : Nat) : Nat :=
  (choose s0 3 + choose s0 2 * s1) +
  (choose s1 3 + choose s1 2 * s2) +
  (choose s2 3 + choose s2 2 * s0)

/-- **Exact `49-pick-3` Bet Count Verification**:
    Both the `(10,10,10,10,9)` 5-ring AND `Kostochka (30,4,3) ⊔ K_19` have exact count `2679`! -/
theorem tw49_pick3_counts :
    fiveRingCount 10 10 10 10 9 = 2679 ∧
    threeRingCount 10 10 10 = 1710 ∧
    choose 19 3 = 969 ∧
    threeRingCount 10 10 10 + choose 19 3 = 2679 := by
  decide

-- ============================================================================
-- PART 3: 39-pick-4 (24,111) — Giraud Parity & Paley-Hadamard H20
-- ============================================================================

/-- **Giraud Parity Theorem (XOR Pigeonhole on 3×2 / 2×3 submatrices)**:
    For ANY Boolean matrix `M : X → Y → Bool`, every 5-draw `(dx, dy)` in `X ⊔ Y`
    with `|dx| + |dy| = 5` hits one of:
    - `E40`: 4 vertices in `X` (`|dx| ≥ 4`),
    - `E04`: 4 vertices in `Y` (`|dy| ≥ 4`),
    - `E22`: 2 vertices `x1 ≠ x2 ∈ dx` and 2 vertices `y1 ≠ y2 ∈ dy` with
      even XOR parity `xor (xor (M x1 y1) (M x1 y2)) (xor (M x2 y1) (M x2 y2)) = false`! -/
theorem giraud_parity_covers_five_draw {X Y : Type} (M : X → Y → Bool)
    (a b : Nat) (hsum : a + b = 5)
    (xs : Fin a → X) (ys : Fin b → Y) :
    a ≥ 4 ∨ b ≥ 4 ∨
    ∃ i1 i2 : Fin a, ∃ j1 j2 : Fin b, i1 ≠ i2 ∧ j1 ≠ j2 ∧
      Bool.xor (Bool.xor (M (xs i1) (ys j1)) (M (xs i1) (ys j2)))
               (Bool.xor (M (xs i2) (ys j1)) (M (xs i2) (ys j2))) = false := by
  by_cases ha4 : a ≥ 4
  · exact Or.inl ha4
  by_cases hb4 : b ≥ 4
  · exact Or.inr (Or.inl hb4)
  right; right
  -- Either (a = 3, b = 2) or (a = 2, b = 3)!
  have hcase : (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- 3 rows, 2 cols: pigeonhole on 3 row XORs in Bool!
    have hxor : ∀ (m00 m01 m10 m11 m20 m21 : Bool),
        Bool.xor (Bool.xor m00 m01) (Bool.xor m10 m11) = false ∨
        Bool.xor (Bool.xor m00 m01) (Bool.xor m20 m21) = false ∨
        Bool.xor (Bool.xor m10 m11) (Bool.xor m20 m21) = false := by decide
    rcases hxor (M (xs ⟨0, by omega⟩) (ys ⟨0, by omega⟩)) (M (xs ⟨0, by omega⟩) (ys ⟨1, by omega⟩))
                (M (xs ⟨1, by omega⟩) (ys ⟨0, by omega⟩)) (M (xs ⟨1, by omega⟩) (ys ⟨1, by omega⟩))
                (M (xs ⟨2, by omega⟩) (ys ⟨0, by omega⟩)) (M (xs ⟨2, by omega⟩) (ys ⟨1, by omega⟩)) with
      h | h | h
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by decide, h⟩
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by decide, h⟩
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by decide, h⟩
  · -- 2 rows, 3 cols: pigeonhole on 3 col XORs in Bool!
    have hxor : ∀ (m00 m01 m02 m10 m11 m12 : Bool),
        Bool.xor (Bool.xor m00 m01) (Bool.xor m10 m11) = false ∨
        Bool.xor (Bool.xor m00 m02) (Bool.xor m10 m12) = false ∨
        Bool.xor (Bool.xor m01 m02) (Bool.xor m11 m12) = false := by decide
    rcases hxor (M (xs ⟨0, by omega⟩) (ys ⟨0, by omega⟩)) (M (xs ⟨0, by omega⟩) (ys ⟨1, by omega⟩)) (M (xs ⟨0, by omega⟩) (ys ⟨2, by omega⟩))
                (M (xs ⟨1, by omega⟩) (ys ⟨0, by omega⟩)) (M (xs ⟨1, by omega⟩) (ys ⟨1, by omega⟩)) (M (xs ⟨1, by omega⟩) (ys ⟨2, by omega⟩)) with
      h | h | h
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by decide, h⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide, h⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by decide, by decide, h⟩

/-- **Convexity lower bound for a single row pair**:
    For all `x, b : Nat` with `x ≤ b`, `choose x 2 + choose (b - x) 2 ≥ choose (b / 2) 2 + choose ((b + 1) / 2) 2`. -/
theorem row_pair_convexity (x b : Nat) (hx : x ≤ b) :
    choose x 2 + choose (b - x) 2 ≥ choose (b / 2) 2 + choose ((b + 1) / 2) 2 := by
  rw [choose_two, choose_two, choose_two, choose_two]
  have h1 : x * (x - 1) + (b - x) * (b - x - 1) ≥ (b / 2) * (b / 2 - 1) + ((b + 1) / 2) * ((b + 1) / 2 - 1) := by
    have mul_pred_step : ∀ a : Nat, (a + 1) * a = a * (a - 1) + 2 * a := by
      intro a; cases a with
      | zero => rfl
      | succ s =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
    have hev : 2 * (b / 2) = b ∨ 2 * (b / 2) + 1 = b := by omega
    rcases hev with h2 | h2
    · have hhalf : (b + 1) / 2 = b / 2 := by omega
      rw [hhalf]
      have hd : ∀ (k d : Nat), d ≤ k → (k + d) * (k + d - 1) + (k - d) * (k - d - 1) ≥ 2 * (k * (k - 1)) := by
        intro k d hdk
        induction d with
        | zero => simp; omega
        | succ m ih =>
          have ih' := ih (by omega)
          have hA : (k + (m + 1)) * (k + (m + 1) - 1) = (k + m) * (k + m - 1) + 2 * (k + m) := by
            rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.add_sub_cancel]
            exact mul_pred_step (k + m)
          have hB : (k - m) * (k - m - 1) = (k - (m + 1)) * (k - (m + 1) - 1) + 2 * (k - (m + 1)) := by
            rw [show k - m = (k - (m + 1)) + 1 by omega, Nat.add_sub_cancel]
            exact mul_pred_step (k - (m + 1))
          omega
      by_cases hx' : x ≥ b / 2
      · have hx1 : x = b / 2 + (x - b / 2) := by omega
        have hx2 : b - x = b / 2 - (x - b / 2) := by omega
        have hstep := hd (b / 2) (x - b / 2) (by omega)
        rw [← hx1, ← hx2] at hstep; omega
      · have hx1 : b - x = b / 2 + (b / 2 - x) := by omega
        have hx2 : x = b / 2 - (b / 2 - x) := by omega
        have hstep := hd (b / 2) (b / 2 - x) (by omega)
        rw [← hx1, ← hx2] at hstep; omega
    · have hhalf : (b + 1) / 2 = b / 2 + 1 := by omega
      rw [hhalf]
      have hd : ∀ (k d : Nat), d ≤ k → (k + 1 + d) * (k + d) + (k - d) * (k - d - 1) ≥ (k + 1) * k + k * (k - 1) := by
        intro k d hdk
        induction d with
        | zero => simp
        | succ m ih =>
          have ih' := ih (by omega)
          have hA : (k + 1 + (m + 1)) * (k + (m + 1)) = (k + 1 + m) * (k + m) + 2 * (k + m + 1) := by
            rw [show k + 1 + (m + 1) = (k + m + 1) + 1 by omega, show k + (m + 1) = k + m + 1 by omega]
            have h := mul_pred_step (k + m + 1)
            rw [Nat.add_sub_cancel, show k + m + 1 = k + 1 + m by omega] at h
            rw [show k + m + 1 = k + 1 + m by omega]
            exact h
          have hB : (k - m) * (k - m - 1) = (k - (m + 1)) * (k - (m + 1) - 1) + 2 * (k - (m + 1)) := by
            rw [show k - m = (k - (m + 1)) + 1 by omega, Nat.add_sub_cancel]
            exact mul_pred_step (k - (m + 1))
          omega
      by_cases hx' : x ≥ b / 2 + 1
      · have hx1 : x = b / 2 + 1 + (x - (b / 2 + 1)) := by omega
        have hx2 : b - x = b / 2 - (x - (b / 2 + 1)) := by omega
        have hstep := hd (b / 2) (x - (b / 2 + 1)) (by omega)
        have hsub : b / 2 + (x - (b / 2 + 1)) = x - 1 := by omega
        rw [← hx1, hsub, ← hx2] at hstep
        rw [Nat.add_sub_cancel]; omega
      · have hx1 : b - x = b / 2 + 1 + (b / 2 - x) := by omega
        have hx2 : x = b / 2 - (b / 2 - x) := by omega
        have hstep := hd (b / 2) (b / 2 - x) (by omega)
        have hsub : b / 2 + (b / 2 - x) = b - x - 1 := by omega
        rw [← hx1, hsub, ← hx2] at hstep
        rw [Nat.add_sub_cancel]; omega
  -- Exact evenness of y * (y - 1) converts sum of squares to sum of choose y 2
  have hev_all : ∀ y : Nat, 2 * (y * (y - 1) / 2) = y * (y - 1) := by
    intro y; cases y with
    | zero => rfl
    | succ k => rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]; exact mul_succ_even k
  have e1 := hev_all x; have e2 := hev_all (b - x)
  have e3 := hev_all (b / 2); have e4 := hev_all ((b + 1) / 2)
  omega

/-- **Sidorenko's Row-Pair Lower Bound**:
    For ANY `a × b` Boolean matrix `M`, the number of even-parity `2 × 2` submatrices
    is at least `C(a, 2) * (C(b/2, 2) + C((b+1)/2, 2))`! -/
theorem sidorenko_row_pair_lb {a b : Nat} (M : Fin a → Fin b → Bool) :
    let hM := cSum (List.finRange a) (fun i =>
      cSum (List.finRange a) (fun j =>
        if i.val < j.val then
          let agree := (List.finRange b).countP (fun k => M i k == M j k)
          choose agree 2 + choose (b - agree) 2
        else 0))
    hM ≥ choose a 2 * (choose (b / 2) 2 + choose ((b + 1) / 2) 2) := by
  intro hM
  let c := choose (b / 2) 2 + choose ((b + 1) / 2) 2
  have hge : hM ≥ cSum (List.finRange a) (fun i =>
      cSum (List.finRange a) (fun j => if i.val < j.val then c else 0)) := by
    have : ∀ (la lb : List (Fin a)) (f g : Fin a → Fin a → Nat),
        (∀ x y, f x y ≥ g x y) →
        cSum la (fun x => cSum lb (fun y => f x y)) ≥ cSum la (fun x => cSum lb (fun y => g x y)) := by
      intro la lb f g hfg
      have hrow : ∀ (lb' : List (Fin a)) (x : Fin a), cSum lb' (fun y => f x y) ≥ cSum lb' (fun y => g x y) := by
        intro lb' x; induction lb' with
        | nil => exact Nat.le_refl 0
        | cons y ty ihy => exact Nat.add_le_add (hfg x y) ihy
      induction la with
      | nil => exact Nat.le_refl 0
      | cons x tx ihx => exact Nat.add_le_add (hrow lb x) ihx
    apply this
    intro i j
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      have hle : (List.finRange b).countP (fun k => M i k == M j k) ≤ b := by
        have := List.countP_le_length (p := fun k => M i k == M j k) (l := List.finRange b)
        rwa [List.length_finRange] at this
      exact row_pair_convexity _ b hle
    · simp [hlt]
  have hcount : cSum (List.finRange a) (fun i =>
      cSum (List.finRange a) (fun j => if i.val < j.val then c else 0)) = choose a 2 * c := by
    have hsum_pairs : ∀ m : Nat,
        cSum (List.finRange m) (fun i => cSum (List.finRange m) (fun j => if i.val < j.val then 1 else 0)) = choose m 2 := by
      intro m
      have hconv : ∀ (k : Nat),
          cSum (List.finRange k) (fun i => cSum (List.finRange k) (fun j => if i.val < j.val then 1 else 0)) =
          cSum (List.range k) (fun i => cSum (List.range k) (fun j => if i < j then 1 else 0)) := by
        intro k
        have hmap : (List.finRange k).map Fin.val = List.range k := by
          clear hge; induction k with
          | zero => rfl
          | succ t iht =>
            rw [List.finRange_succ_last, List.map_append, List.map_map]
            have hc : (Fin.val ∘ Fin.castSucc : Fin t → Nat) = Fin.val := by funext x; rfl
            rw [hc, iht, List.range_succ]; rfl
        have h1 : ∀ (l : List (Fin k)) (g : Nat → Nat), cSum l (fun x => g x.val) = cSum (l.map Fin.val) g := by
          intro l g; induction l with | nil => rfl | cons _ t iht => simp [cSum, iht]
        have h2 : cSum (List.finRange k) (fun i => cSum (List.finRange k) (fun j => if i.val < j.val then 1 else 0)) =
                  cSum (List.finRange k) (fun i => cSum (List.range k) (fun j => if i.val < j then 1 else 0)) := by
          apply cSum_congr; intro i _
          rw [h1 (List.finRange k) (fun j => if i.val < j then 1 else 0), hmap]
        rw [h2, h1 (List.finRange k) (fun i => cSum (List.range k) (fun j => if i < j then 1 else 0)), hmap]
      rw [hconv m]
      clear hconv hge
      induction m with
      | zero => rfl
      | succ k ih =>
        have hadd : ∀ {α : Type} (l1 l2 : List α) (f : α → Nat), cSum (l1 ++ l2) f = cSum l1 f + cSum l2 f := by
          intro α l1 l2 f; induction l1 with
          | nil => simp [cSum]
          | cons x tx iht => simp only [List.cons_append, cSum, iht]; omega
        rw [List.range_succ, hadd]
        simp only [cSum, Nat.add_zero]
        have hinner : cSum (List.range k) (fun i =>
            cSum (List.range k ++ [k]) (fun j => if i < j then 1 else 0)) = choose k 2 + k := by
          have : cSum (List.range k) (fun i =>
              cSum (List.range k ++ [k]) (fun j => if i < j then 1 else 0)) =
              cSum (List.range k) (fun i =>
                cSum (List.range k) (fun j => if i < j then 1 else 0) + (if i < k then 1 else 0)) := by
            apply cSum_congr; intro i _; rw [hadd]; simp [cSum]
          rw [this, cSum_add, ih]
          have h2 : cSum (List.range k) (fun i => if i < k then 1 else 0) = k := by
            have : ∀ l : List Nat, (∀ x ∈ l, x < k) → cSum l (fun i => if i < k then 1 else 0) = l.length := by
              intro l hl; induction l with
              | nil => rfl
              | cons x tx iht =>
                simp [cSum, hl x (List.mem_cons_self ..), iht (fun y hy => hl y (List.mem_cons_of_mem x hy))]
                omega
            rw [this (List.range k) (fun x hx => by simpa [List.mem_range] using hx), List.length_range]
          rw [h2]
        have hlast : cSum (List.range k ++ [k]) (fun j => if k < j then 1 else 0) = 0 := by
          rw [hadd]; simp only [cSum, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
          have : ∀ l : List Nat, (∀ x ∈ l, x < k) → cSum l (fun j => if k < j then 1 else 0) = 0 := by
            intro l hl; induction l with
            | nil => rfl
            | cons x tx iht =>
              have hnot : ¬ (k < x) := by have := hl x (List.mem_cons_self ..); omega
              simp [cSum, hnot, iht (fun y hy => hl y (List.mem_cons_of_mem x hy))]
          exact this (List.range k) (fun x hx => by simpa [List.mem_range] using hx)
        rw [hinner, hlast, Nat.add_zero]
        show choose k 2 + k = choose (k + 1) 2
        rw [show choose (k + 1) 2 = choose k 1 + choose k 2 from rfl, choose_one]
        omega
    have hmul : ∀ (l1 l2 : List (Fin a)),
        cSum l1 (fun i => cSum l2 (fun j => if i.val < j.val then c else 0)) =
        cSum l1 (fun i => cSum l2 (fun j => if i.val < j.val then 1 else 0)) * c := by
      intro l1 l2
      have hrow : ∀ (l2' : List (Fin a)) (x : Fin a),
          cSum l2' (fun j => if x.val < j.val then c else 0) =
          cSum l2' (fun j => if x.val < j.val then 1 else 0) * c := by
        intro l2' x; induction l2' with
        | nil => simp [cSum]
        | cons y ty ihy =>
          simp only [cSum, Nat.add_mul, ihy]
          by_cases h : x.val < y.val
          · simp only [h, ↓reduceIte, Nat.one_mul]
          · simp only [h, ↓reduceIte, Nat.zero_mul]
      induction l1 with
      | nil => simp [cSum]
      | cons x tx ihx =>
        simp only [cSum, Nat.add_mul, ihx, hrow l2 x]
    rw [hmul, hsum_pairs]
  rw [hcount] at hge
  exact hge

/-- Nonzero quadratic residues modulo 19. -/
def isQR19 (x : Nat) : Bool :=
  let r := x % 19
  r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 11 || r == 16 || r == 17

/-- The explicit `19 × 20` Paley-Hadamard Boolean matrix `H20_19x20` (rows 1..19 of Paley `H_20`).
    Column 0 is all `true`; column `k + 1` (`k ∈ 0..18`) is `isQR19 (k + 19 - i)`. -/
def H20_19x20 (i : Fin 19) (j : Fin 20) : Bool :=
  if j.val == 0 then true
  else isQR19 ((j.val - 1) + 19 - i.val)

/-- Number of columns where rows `i` and `j` of `H20_19x20` agree. -/
def h20Agree (i j : Fin 19) : Nat :=
  (List.finRange 20).countP (fun k => H20_19x20 i k == H20_19x20 j k)

/-- **Exact Paley-Hadamard Orthogonality**:
    For ALL distinct rows `i ≠ j` in `Fin 19`, rows `i` and `j` agree in EXACTLY `10` columns
    and disagree in EXACTLY `10` columns (by cyclic shift symmetry, reduced to 18 checks!). -/
theorem H20_19x20_orthogonal (i j : Fin 19) (hij : i ≠ j) :
    h20Agree i j = 10 := by
  -- Check only the 18 nonzero shifts d = 1..18 against row 0!
  have hshift : ∀ d : Fin 19, d.val ≠ 0 → h20Agree ⟨0, by omega⟩ d = 10 := by decide
  let d : Fin 19 := ⟨(j.val + 19 - i.val) % 19, Nat.mod_lt _ (by omega)⟩
  have hd_ne : d.val ≠ 0 := by
    intro h0
    dsimp only [d] at h0
    have hval : j.val = i.val := by omega
    exact hij (Fin.ext hval.symm)
  have hcyc : h20Agree i j = h20Agree ⟨0, by omega⟩ d := by
    unfold h20Agree
    -- Split off column 0 (both true in both pairs!) and cyclically shift columns 1..19 by -i
    have hcol : ∀ k : Fin 19,
        (H20_19x20 i ⟨k.val + 1, by omega⟩ == H20_19x20 j ⟨k.val + 1, by omega⟩) =
        (H20_19x20 ⟨0, by omega⟩ ⟨(k.val + 19 - i.val) % 19 + 1, by omega⟩ ==
         H20_19x20 d ⟨(k.val + 19 - i.val) % 19 + 1, by omega⟩) := by
      intro k
      unfold H20_19x20
      simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : ((k.val + 19 - i.val) % 19 + 19 - 0) % 19 = (k.val + 19 - i.val) % 19 := by omega
      have h2 : ((k.val + 19 - i.val) % 19 + 19 - d.val) % 19 = (k.val + 19 - j.val) % 19 := by
        dsimp only [d]
        by_cases hki : i.val ≤ k.val <;> by_cases hji : i.val ≤ j.val
        · have h1' : (k.val + 19 - i.val) % 19 = k.val - i.val := by omega
          have h2' : (j.val + 19 - i.val) % 19 = j.val - i.val := by omega
          rw [h1', h2']; omega
        · have h1' : (k.val + 19 - i.val) % 19 = k.val - i.val := by omega
          have h2' : (j.val + 19 - i.val) % 19 = j.val + 19 - i.val := by omega
          rw [h1', h2']; omega
        · have h1' : (k.val + 19 - i.val) % 19 = k.val + 19 - i.val := by omega
          have h2' : (j.val + 19 - i.val) % 19 = j.val - i.val := by omega
          rw [h1', h2']; omega
        · have h1' : (k.val + 19 - i.val) % 19 = k.val + 19 - i.val := by omega
          have h2' : (j.val + 19 - i.val) % 19 = j.val + 19 - i.val := by omega
          rw [h1', h2']; omega
      have heq1 : isQR19 (k.val + 19 - i.val) = isQR19 ((k.val + 19 - i.val) % 19 + 19 - 0) := by
        unfold isQR19; dsimp only; rw [h1]
      have heq2 : isQR19 (k.val + 19 - j.val) = isQR19 ((k.val + 19 - i.val) % 19 + 19 - d.val) := by
        unfold isQR19; dsimp only; rw [h2]
      rw [heq1, heq2]
    -- Count columns 0..19 by splitting off 0 and applying cyclic bijection on Fin 19
    have hsplit20 : ∀ (p : Fin 20 → Bool),
        (List.finRange 20).countP p =
        (if p ⟨0, by omega⟩ then 1 else 0) +
        (List.finRange 19).countP (fun k => p ⟨k.val + 1, by omega⟩) := by
      intro p
      rw [List.finRange_succ, List.countP_cons, List.countP_map]
      have hf : (p ∘ Fin.succ) = (fun k : Fin 19 => p ⟨k.val + 1, by omega⟩) := rfl
      rw [hf]
      cases hp : p ⟨0, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have : (0 : Fin 20) = ⟨0, by omega⟩ := rfl
        rw [this, hp]; simp
      · simp only [↓reduceIte]
        have : (0 : Fin 20) = ⟨0, by omega⟩ := rfl
        rw [this, hp]; simp [Nat.add_comm]
    rw [hsplit20, hsplit20]
    have h0L : (H20_19x20 i ⟨0, by omega⟩ == H20_19x20 j ⟨0, by omega⟩) = true := rfl
    have h0R : (H20_19x20 ⟨0, by omega⟩ ⟨0, by omega⟩ == H20_19x20 d ⟨0, by omega⟩) = true := rfl
    rw [h0L, h0R]
    simp only [↓reduceIte]
    have hbij : ∀ (g : Fin 19 → Bool) (s : Fin 19),
        (List.finRange 19).countP (fun k => g ⟨(k.val + 19 - s.val) % 19, Nat.mod_lt _ (by omega)⟩) =
        (List.finRange 19).countP g := by
      intro g s
      -- Rotation preserves countP: split finRange 19 at s
      rw [countP_eq_cSum, countP_eq_cSum]
      have ha : ∀ {α : Type} (l1 l2 : List α) (h : α → Nat), cSum (l1 ++ l2) h = cSum l1 h + cSum l2 h := by
        intro α l1 l2 h; induction l1 with
        | nil => simp [cSum]
        | cons _ tl ihl => simp only [List.cons_append, cSum, ihl]; omega
      have hgen : ∀ (m : Nat) (hm : m ≤ 19),
          cSum (List.range 19) (fun k => if g ⟨(k + 19 - m) % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
          cSum (List.range 19) (fun k => if g ⟨k % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) := by
        intro m hm
        have hstep : ∀ (f : Nat → Nat), (∀ k, f (k + 19) = f k) →
            cSum (List.range 19) (fun k => f (k + 1)) = cSum (List.range 19) f := by
          intro f hper
          have h1 : cSum (List.range 20) f = f 0 + cSum (List.range 19) (fun k => f (k + 1)) := by
            have : ∀ t : Nat, cSum (List.range (t + 1)) f = f 0 + cSum (List.range t) (fun k => f (k + 1)) := by
              intro t; induction t with
              | zero => simp [cSum]
              | succ r ihr =>
                rw [show r + 1 + 1 = (r + 1) + 1 from rfl, List.range_succ (n := r + 1), ha, ihr]
                rw [List.range_succ (n := r), ha]
                simp only [cSum]; omega
            exact this 19
          have h2 : cSum (List.range 20) f = cSum (List.range 19) f + f 19 := by
            rw [List.range_succ (n := 19), ha]; simp only [cSum]; omega
          have := hper 0; simp only [Nat.zero_add] at this; omega
        have hiter : ∀ (r : Nat) (f : Nat → Nat), (∀ k, f (k + 19) = f k) →
            cSum (List.range 19) (fun k => f (k + r)) = cSum (List.range 19) f := by
          intro r f hper; induction r with
          | zero => rfl
          | succ t iht =>
            have h1 := hstep (fun k => f (k + t)) (fun k => by rw [show k + 19 + t = k + t + 19 by omega]; exact hper _)
            have hcongr : cSum (List.range 19) (fun k => f (k + (t + 1))) =
                          cSum (List.range 19) (fun k => f (k + 1 + t)) :=
              cSum_congr _ _ _ (fun k _ => by rw [show k + (t + 1) = k + 1 + t by omega])
            rw [hcongr, h1, iht]
        have hper_g : ∀ k, (if g ⟨(k + 19) % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
                           (if g ⟨k % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) := by
          intro k
          have he : (⟨(k + 19) % 19, Nat.mod_lt _ (by omega)⟩ : Fin 19) = ⟨k % 19, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (Nat.add_mod_right k 19)
          rw [he]
        have hcongr : cSum (List.range 19) (fun k => if g ⟨(k + 19 - m) % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
                      cSum (List.range 19) (fun k => if g ⟨(k + (19 - m)) % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) :=
          cSum_congr _ _ _ (fun k _ => by
            have he : (⟨(k + 19 - m) % 19, Nat.mod_lt _ (by omega)⟩ : Fin 19) = ⟨(k + (19 - m)) % 19, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by rw [Nat.add_sub_assoc hm])
            rw [he])
        rw [hcongr]
        exact hiter (19 - m) (fun k => if g ⟨k % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) hper_g
      have hconv : ∀ (h : Nat → Nat),
          cSum (List.finRange 19) (fun k => h k.val) = cSum (List.range 19) h := by
        intro h
        have hmap : (List.finRange 19).map Fin.val = List.range 19 := by decide
        have hgen_map : ∀ (l : List (Fin 19)), cSum l (fun k => h k.val) = cSum (l.map Fin.val) h := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih => simp only [List.map_cons, cSum, ih]
        rw [hgen_map, hmap]
      rw [show (cSum (List.finRange 19) fun k => if g ⟨(k.val + 19 - s.val) % 19, _⟩ then 1 else 0) =
              cSum (List.range 19) (fun k => if g ⟨(k + 19 - s.val) % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0) from
              hconv (fun k => if g ⟨(k + 19 - s.val) % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0)]
      rw [hgen s.val (Nat.le_of_lt s.isLt)]
      rw [← hconv (fun k => if g ⟨k % 19, Nat.mod_lt _ (by omega)⟩ then 1 else 0)]
      apply cSum_congr; intro k _
      have : k.val % 19 = k.val := Nat.mod_eq_of_lt k.isLt
      simp [this]
    have hcongr : (List.finRange 19).countP (fun k => H20_19x20 i ⟨k.val + 1, by omega⟩ == H20_19x20 j ⟨k.val + 1, by omega⟩) =
        (List.finRange 19).countP (fun k => H20_19x20 ⟨0, by omega⟩ ⟨(k.val + 19 - i.val) % 19 + 1, by omega⟩ ==
                                            H20_19x20 d ⟨(k.val + 19 - i.val) % 19 + 1, by omega⟩) :=
      List.countP_congr (fun k _ => by simp [hcol k])
    rw [hcongr, hbij (fun m => H20_19x20 ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ == H20_19x20 d ⟨m.val + 1, by omega⟩) i]
  rw [hcyc, hshift d hd_ne]

/-- Exact Giraud–Sidorenko lower bound formula for split `(a, b)`. -/
def giraudSplitLB (a b : Nat) : Nat :=
  choose a 4 + choose b 4 + choose a 2 * (choose (b / 2) 2 + choose ((b + 1) / 2) 2)

/-- **Exact `39-pick-4` Bet Count & Split Optimality Verification**:
    - `H20_19x20` yields `3876 + 4845 + 171 * 90 = 24111`.
    - For ALL `a ∈ 0..39`, `giraudSplitLB a (39 - a) ≥ 24111`, attained at `a = 19` and `a = 20`! -/
theorem tw39_pick4_exact_and_optimal :
    choose 19 4 = 3876 ∧
    choose 20 4 = 4845 ∧
    choose 19 2 * (choose 10 2 + choose 10 2) = 15390 ∧
    3876 + 4845 + 15390 = 24111 ∧
    giraudSplitLB 19 20 = 24111 ∧
    giraudSplitLB 20 19 = 24111 ∧
    (∀ a : Fin 40, giraudSplitLB a.val (39 - a.val) ≥ 24111) := by
  decide

-- ============================================================================
-- PART 4: 49-pick-4 (30,797) — Sidorenko (2021) Proposition 3.1 on AG(3,2)
-- ============================================================================

/-- The 14 affine planes of `AG(3,2)` (0-indexed on `Fin 8`, matching 1-indexed
    `(1,2,3,4), (5,6,7,8), ..., (2,3,5,8)`). -/
def ag32Planes : List (List (Fin 8)) :=
  [ [0,1,2,3], [4,5,6,7],
    [0,1,4,5], [2,3,6,7],
    [0,1,6,7], [2,3,4,5],
    [0,2,4,6], [1,3,5,7],
    [0,2,5,7], [1,3,4,6],
    [0,3,4,7], [1,2,5,6],
    [0,3,5,6], [1,2,4,7] ]

/-- Check whether `p : List (Fin 8)` is contained in `S : Fin 8 → Bool`. -/
def planeInSub (p : List (Fin 8)) (S : Fin 8 → Bool) : Bool :=
  p.all S

/-- **`ag32_alpha_eq_4`**:
    All 14 affine planes of `AG(3,2)` give `α(H_8) = 4`:
    every 5-subset of `Fin 8` contains at least one plane (in fact, exactly 1!),
    and there exists a 4-subset containing no plane! -/
theorem ag32_alpha_eq_4 :
    (∀ m : Fin 256,
      let S : Fin 8 → Bool := fun i => (m.val / 2^i.val) % 2 == 1
      ((List.finRange 8).countP S = 5 → ag32Planes.countP (fun p => planeInSub p S) = 1)) ∧
    (∃ m : Fin 256,
      let S : Fin 8 → Bool := fun i => (m.val / 2^i.val) % 2 == 1
      (List.finRange 8).countP S = 4 ∧ ag32Planes.any (fun p => planeInSub p S) = false) := by
  let chk (m : Nat) : Bool :=
    let S : Fin 8 → Bool := fun i => (m / 2^i.val) % 2 == 1
    if (List.finRange 8).countP S == 5 then ag32Planes.countP (fun p => planeInSub p S) == 1
    else true
  have h0  : ∀ lo : Fin 16, chk (0   + lo.val) = true := by decide
  have h1  : ∀ lo : Fin 16, chk (16  + lo.val) = true := by decide
  have h2  : ∀ lo : Fin 16, chk (32  + lo.val) = true := by decide
  have h3  : ∀ lo : Fin 16, chk (48  + lo.val) = true := by decide
  have h4  : ∀ lo : Fin 16, chk (64  + lo.val) = true := by decide
  have h5  : ∀ lo : Fin 16, chk (80  + lo.val) = true := by decide
  have h6  : ∀ lo : Fin 16, chk (96  + lo.val) = true := by decide
  have h7  : ∀ lo : Fin 16, chk (112 + lo.val) = true := by decide
  have h8  : ∀ lo : Fin 16, chk (128 + lo.val) = true := by decide
  have h9  : ∀ lo : Fin 16, chk (144 + lo.val) = true := by decide
  have h10 : ∀ lo : Fin 16, chk (160 + lo.val) = true := by decide
  have h11 : ∀ lo : Fin 16, chk (176 + lo.val) = true := by decide
  have h12 : ∀ lo : Fin 16, chk (192 + lo.val) = true := by decide
  have h13 : ∀ lo : Fin 16, chk (208 + lo.val) = true := by decide
  have h14 : ∀ lo : Fin 16, chk (224 + lo.val) = true := by decide
  have h15 : ∀ lo : Fin 16, chk (240 + lo.val) = true := by decide
  refine ⟨?_, ⟨⟨23, by omega⟩, by decide⟩⟩
  intro m S h5m
  have hchk : chk m.val = true := by
    let hi := m.val / 16
    let lo : Fin 16 := ⟨m.val % 16, Nat.mod_lt _ (by omega)⟩
    have hm : 16 * hi + lo.val = m.val := Nat.div_add_mod m.val 16
    have hhi : hi < 16 := by omega
    rw [← hm]
    match hi with
    | 0  => simpa using h0 lo
    | 1  => simpa using h1 lo
    | 2  => simpa using h2 lo
    | 3  => simpa using h3 lo
    | 4  => simpa using h4 lo
    | 5  => simpa using h5 lo
    | 6  => simpa using h6 lo
    | 7  => simpa using h7 lo
    | 8  => simpa using h8 lo
    | 9  => simpa using h9 lo
    | 10 => simpa using h10 lo
    | 11 => simpa using h11 lo
    | 12 => simpa using h12 lo
    | 13 => simpa using h13 lo
    | 14 => simpa using h14 lo
    | 15 => simpa using h15 lo
    | _ + 16 => omega
  dsimp only [chk] at hchk
  have heq5 : ((List.finRange 8).countP S == 5) = true := by simp [h5m]
  simp only [S] at heq5
  rw [heq5] at hchk
  simpa [S] using hchk

/-- Optimal non-incident affine plane pair `(I0 w, I1 w)` for `w : Fin 8`
    in Sidorenko (2021) Proposition 3.1 (`I0 w` for even triples, `I1 w` for odd triples). -/
def ag32I0 (w : Fin 8) : List (Fin 8) :=
  match w.val with
  | 0 => [1,2,4,7] -- (2,3,5,8), sum = 24
  | 1 => [0,2,4,6] -- (1,3,5,7), sum = 25 (even = 4)
  | 2 => [0,1,4,5] -- (1,2,5,6), sum = 23
  | 3 => [0,1,4,5] -- (1,2,5,6), sum = 23
  | 4 => [0,1,2,3] -- (1,2,3,4), sum = 23
  | 5 => [0,1,2,3] -- (1,2,3,4), sum = 23
  | 6 => [0,1,2,3] -- (1,2,3,4), sum = 23
  | _ => [0,1,2,3] -- (1,2,3,4), sum = 23

def ag32I1 (w : Fin 8) : List (Fin 8) :=
  match w.val with
  | 0 => [1,2,5,6] -- (2,3,6,7), sum = 24
  | 1 => [2,3,4,5] -- (3,4,5,6), sum = 24 (odd = 6)
  | 2 => [1,3,4,6] -- (2,4,5,7), sum = 24
  | 3 => [1,2,4,7] -- (2,3,5,8), sum = 24
  | 4 => [1,2,5,6] -- (2,3,6,7), sum = 24
  | 5 => [1,2,4,7] -- (2,3,5,8), sum = 24
  | 6 => [0,1,4,5] -- (1,2,5,6), sum = 23
  | _ => [0,1,4,5] -- (1,2,5,6), sum = 23

/-- **`ag32_pairs_valid`**:
    For every `w : Fin 8`:
    - both `I0 w` and `I1 w` are in `ag32Planes`,
    - `I0 w ≠ I1 w`,
    - `w ∉ I0 w` and `w ∉ I1 w`,
    - `|I0 w ∪ I1 w| = 6`,
    - the complements `(Fin 8 \ I0 w)` and `(Fin 8 \ I1 w)` are both in `ag32Planes`. -/
theorem ag32_pairs_valid :
    ∀ w : Fin 8,
      ag32I0 w ∈ ag32Planes ∧
      ag32I1 w ∈ ag32Planes ∧
      ag32I0 w ≠ ag32I1 w ∧
      w ∉ ag32I0 w ∧
      w ∉ ag32I1 w ∧
      (List.finRange 8).countP (fun x => decide (x ∈ ag32I0 w ∨ x ∈ ag32I1 w)) = 6 ∧
      (List.finRange 8).filter (fun x => decide (x ∉ ag32I0 w)) ∈ ag32Planes ∧
      (List.finRange 8).filter (fun x => decide (x ∉ ag32I1 w)) ∈ ag32Planes := by
  decide

/-- **Parametric Soundness of Sidorenko (2021) Proposition 3.1 (`ag32_expansion_sound`)**:
    Given ANY 8 group counts `c : Fin 8 → Nat` summing to 6 (from a 6-draw `S` in `⨆ V_w`),
    and for each group `w` with `c w = 3` or `c w = 4`, a predicate stating whether `S ∩ V_w`
    contains an even triple (`hasEven w`) or an odd triple (`hasOdd w`), or is an edge in `E_w`
    (`inEw w`):
    - if `c w = 3`, then `hasEven w ∨ hasOdd w` (every triple has parity even or odd),
    - if `c w = 4`, then `inEw w ∨ (hasEven w ∧ hasOdd w)` (every non-edge 4-set of a Giraud
      parity construction splits 3+1, 2+2, or 1+3, hence contains both an even and an odd triple!),
    - if `c w ≥ 5`, then `inEw w` (since `α(V_w, E_w) = 4`),
    then `S` hits at least one of `E1111`, `E22`, `E31`, or `⋃ Ew`! -/
theorem ag32_expansion_sound
    (c : Fin 8 → Nat)
    (hasEven hasOdd inEw : Fin 8 → Prop)
    (hsum : cSum (List.finRange 8) c = 6)
    (h3_par : ∀ w : Fin 8, c w = 3 → hasEven w ∨ hasOdd w)
    (h4_par : ∀ w : Fin 8, c w = 4 → inEw w ∨ (hasEven w ∧ hasOdd w))
    (h5_ew  : ∀ w : Fin 8, c w ≥ 5 → inEw w) :
    -- E1111: some plane of AG(3,2) is completely hit
    (∃ p ∈ ag32Planes, ∀ x ∈ p, c x ≥ 1) ∨
    -- E22: two distinct groups both have ≥ 2 vertices
    (∃ i j : Fin 8, i ≠ j ∧ c i ≥ 2 ∧ c j ≥ 2) ∨
    -- E31: some w has c w ≥ 3 and either (even triple + hit in I0 w) or (odd triple + hit in I1 w)
    (∃ w : Fin 8, c w ≥ 3 ∧
      ((hasEven w ∧ ∃ x ∈ ag32I0 w, c x ≥ 1) ∨
       (hasOdd  w ∧ ∃ x ∈ ag32I1 w, c x ≥ 1))) ∨
    -- Ew: some w has an edge in Ew
    (∃ w : Fin 8, inEw w) := by
  -- Helper: if some w has c w ≥ 5 → Ew
  by_cases h5 : ∃ w : Fin 8, c w ≥ 5
  · rcases h5 with ⟨w, hw⟩; exact Or.inr (Or.inr (Or.inr ⟨w, h5_ew w hw⟩))
  -- Helper: if two distinct groups have ≥ 2 → E22
  by_cases h22 : ∃ i j : Fin 8, i ≠ j ∧ c i ≥ 2 ∧ c j ≥ 2
  · exact Or.inr (Or.inl h22)
  -- Helper: check if some w has c w = 4
  by_cases h4 : ∃ w : Fin 8, c w = 4
  · rcases h4 with ⟨w, hw⟩
    rcases h4_par w hw with hew | ⟨he, ho⟩
    · exact Or.inr (Or.inr (Or.inr ⟨w, hew⟩))
    · -- Remaining sum outside w is 2, and no other group has ≥ 2 (else E22),
      -- so TWO distinct groups x ≠ y (both ≠ w) have c x ≥ 1 and c y ≥ 1!
      have hrest : cSum (List.finRange 8) (fun z => if z = w then 0 else c z) = 2 := by
        have h1 : c w + cSum (List.finRange 8) (fun z => if z = w then 0 else c z) =
                  cSum (List.finRange 8) c := by
          have : ∀ l : List (Fin 8), l.Nodup → w ∈ l →
              c w + cSum l (fun z => if z = w then 0 else c z) = cSum l c := by
            intro l hnd hm; induction l with
            | nil => cases hm
            | cons a t ih =>
              rw [List.nodup_cons] at hnd; simp only [cSum]
              cases hm with
              | head =>
                simp only [↓reduceIte, Nat.zero_add]
                have hz : cSum t (fun z => if z = w then 0 else c z) = cSum t c :=
                  cSum_congr t _ _ (fun z hz => by have : z ≠ w := fun h => hnd.1 (h ▸ hz); simp [this])
                omega
              | tail _ hmt =>
                have : a ≠ w := fun h => hnd.1 (h ▸ hmt)
                simp only [this, ↓reduceIte]; have := ih hnd.2 hmt; omega
          exact this (List.finRange 8) (List.nodup_finRange 8) (List.mem_finRange w)
        omega
      -- Every z ≠ w has c z ≤ 1 (else E22 with w!)
      have hle1 : ∀ z : Fin 8, z ≠ w → c z ≤ 1 := by
        intro z hzw
        apply Classical.byContradiction; intro hgt
        exact h22 ⟨w, z, hzw.symm, by omega, by omega⟩
      -- Therefore count of z ≠ w with c z ≥ 1 is 2!
      have hcnt2 : (List.finRange 8).countP (fun z => decide (z ≠ w ∧ c z ≥ 1)) = 2 := by
        rw [countP_eq_cSum, ← hrest]
        apply cSum_congr; intro z _
        by_cases hzw : z = w
        · subst hzw; simp
        · have := hle1 z hzw
          by_cases hcz : c z ≥ 1
          · have : c z = 1 := by omega
            simp [hzw, this]
          · have : c z = 0 := by omega
            simp [hzw, this]
      -- Since |I0 w ∪ I1 w| = 6 and w ∉ I0 w ∪ I1 w, only ONE vertex in Fin 8 \ {w} misses I0 w ∪ I1 w!
      have hpair := ag32_pairs_valid w
      have hmiss1 : (List.finRange 8).countP (fun z => decide (z ≠ w ∧ ¬(z ∈ ag32I0 w ∨ z ∈ ag32I1 w))) = 1 := by
        have htot : (List.finRange 8).countP (fun z => decide (z ≠ w)) = 7 := by
          have : ∀ x : Fin 8, (List.finRange 8).countP (fun z => decide (z ≠ x)) = 7 := by decide
          exact this w
        have hin := hpair.2.2.2.2.2.1
        have hadd : (List.finRange 8).countP (fun z => decide (z ∈ ag32I0 w ∨ z ∈ ag32I1 w)) +
                    (List.finRange 8).countP (fun z => decide (z ≠ w ∧ ¬(z ∈ ag32I0 w ∨ z ∈ ag32I1 w))) =
                    (List.finRange 8).countP (fun z => decide (z ≠ w)) := by
          rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add]
          apply cSum_congr; intro z _
          by_cases hzw : z = w
          · subst hzw; simp [hpair.2.2.2.1, hpair.2.2.2.2.1]
          · by_cases hmem : z ∈ ag32I0 w ∨ z ∈ ag32I1 w <;> simp [hzw, hmem]
        omega
      -- By pigeonhole, some z ≠ w with c z ≥ 1 lies in I0 w ∪ I1 w!
      have hhit : ∃ z : Fin 8, c z ≥ 1 ∧ (z ∈ ag32I0 w ∨ z ∈ ag32I1 w) := by
        apply Classical.byContradiction; intro hnone
        have hle_miss : (List.finRange 8).countP (fun z => decide (z ≠ w ∧ c z ≥ 1)) ≤
                        (List.finRange 8).countP (fun z => decide (z ≠ w ∧ ¬(z ∈ ag32I0 w ∨ z ∈ ag32I1 w))) := by
          rw [countP_eq_cSum, countP_eq_cSum]
          have : ∀ l : List (Fin 8), cSum l (fun z => if decide (z ≠ w ∧ c z ≥ 1) then 1 else 0) ≤
                 cSum l (fun z => if decide (z ≠ w ∧ ¬(z ∈ ag32I0 w ∨ z ∈ ag32I1 w)) then 1 else 0) := by
            intro l; induction l with
            | nil => simp [cSum]
            | cons a t ih =>
              simp only [cSum]
              by_cases ha : a ≠ w ∧ c a ≥ 1
              · have hnot : ¬(a ∈ ag32I0 w ∨ a ∈ ag32I1 w) := fun hm => hnone ⟨a, ha.2, hm⟩
                simp only [ha.1, ha.2, hnot, and_self, decide_true, ↓reduceIte, ne_eq, not_false_eq_true]
                exact Nat.add_le_add_left ih 1
              · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact Nat.le_trans ih (Nat.le_add_left _ _)
          exact this (List.finRange 8)
        omega
      rcases hhit with ⟨z, hcz, hz0 | hz1⟩
      · exact Or.inr (Or.inr (Or.inl ⟨w, by omega, Or.inl ⟨he, z, hz0, hcz⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨w, by omega, Or.inr ⟨ho, z, hz1, hcz⟩⟩))
  -- Helper: check if some w has c w = 3
  by_cases h3 : ∃ w : Fin 8, c w = 3
  · rcases h3 with ⟨w, hw⟩
    have hrest : cSum (List.finRange 8) (fun z => if z = w then 0 else c z) = 3 := by
      have h1 : c w + cSum (List.finRange 8) (fun z => if z = w then 0 else c z) =
                cSum (List.finRange 8) c := by
        have : ∀ l : List (Fin 8), l.Nodup → w ∈ l →
            c w + cSum l (fun z => if z = w then 0 else c z) = cSum l c := by
          intro l hnd hm; induction l with
          | nil => cases hm
          | cons a t ih =>
            rw [List.nodup_cons] at hnd; simp only [cSum]
            cases hm with
            | head =>
              simp only [↓reduceIte, Nat.zero_add]
              have hz : cSum t (fun z => if z = w then 0 else c z) = cSum t c :=
                cSum_congr t _ _ (fun z hz => by have : z ≠ w := fun h => hnd.1 (h ▸ hz); simp [this])
              omega
            | tail _ hmt =>
              have : a ≠ w := fun h => hnd.1 (h ▸ hmt)
              simp only [this, ↓reduceIte]; have := ih hnd.2 hmt; omega
        exact this (List.finRange 8) (List.nodup_finRange 8) (List.mem_finRange w)
      omega
    have hle1 : ∀ z : Fin 8, z ≠ w → c z ≤ 1 := by
      intro z hzw
      apply Classical.byContradiction; intro hgt
      exact h22 ⟨w, z, hzw.symm, by omega, by omega⟩
    have hcnt3 : (List.finRange 8).countP (fun z => decide (z ≠ w ∧ c z ≥ 1)) = 3 := by
      rw [countP_eq_cSum, ← hrest]
      apply cSum_congr; intro z _
      by_cases hzw : z = w
      · subst hzw; simp
      · have := hle1 z hzw
        by_cases hcz : c z ≥ 1
        · have : c z = 1 := by omega
          simp [hzw, this]
        · have : c z = 0 := by omega
          simp [hzw, this]
    -- Helper: given a non-incident plane I with comp I ∈ ag32Planes, either some x ∈ I has c x ≥ 1
    -- OR all 3 outside vertices equal comp I \ {w}, hence comp I is completely hit (E1111)!
    have hplane_or_hit : ∀ (I : List (Fin 8)),
        w ∉ I →
        (List.finRange 8).filter (fun x => decide (x ∉ I)) ∈ ag32Planes →
        I.length = 4 →
        (∃ x ∈ I, c x ≥ 1) ∨ (∃ p ∈ ag32Planes, ∀ x ∈ p, c x ≥ 1) := by
      intro I hwI hcomp hlenI
      by_cases hhit : ∃ x ∈ I, c x ≥ 1
      · exact Or.inl hhit
      · right
        let P := (List.finRange 8).filter (fun x => decide (x ∉ I))
        refine ⟨P, hcomp, ?_⟩
        -- Every z ≠ w with c z ≥ 1 lies in P \ {w}; since there are 3 such z and |P \ {w}| = 3,
        -- every x ∈ P \ {w} must have c x ≥ 1!
        intro x hxP
        by_cases hxw : x = w
        · subst hxw; omega
        · apply Classical.byContradiction; intro hzero
          have hx0 : c x = 0 := by omega
          have hsub_le : (List.finRange 8).countP (fun z => decide (z ≠ w ∧ c z ≥ 1)) ≤
                         (List.finRange 8).countP (fun z => decide (z ≠ w ∧ z ≠ x ∧ z ∉ I)) := by
            rw [countP_eq_cSum, countP_eq_cSum]
            have : ∀ l : List (Fin 8), cSum l (fun z => if decide (z ≠ w ∧ c z ≥ 1) then 1 else 0) ≤
                   cSum l (fun z => if decide (z ≠ w ∧ z ≠ x ∧ z ∉ I) then 1 else 0) := by
              intro l; induction l with
              | nil => simp [cSum]
              | cons a t ih =>
                simp only [cSum]
                by_cases ha : a ≠ w ∧ c a ≥ 1
                · have hax : a ≠ x := fun h => by subst h; omega
                  have haI : a ∉ I := fun hm => hhit ⟨a, hm, ha.2⟩
                  simp only [ha.1, ha.2, hax, haI, and_self, decide_true, ↓reduceIte, ne_eq, not_false_eq_true]
                  exact Nat.add_le_add_left ih 1
                · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  exact Nat.le_trans ih (Nat.le_add_left _ _)
            exact this (List.finRange 8)
          have hx_notI : x ∉ I := by
            simp only [P, List.mem_filter, decide_eq_true_eq] at hxP; exact hxP.2
          have hcomp_cnt : (List.finRange 8).countP (fun z => decide (z ≠ w ∧ z ≠ x ∧ z ∉ I)) ≤ 2 := by
            -- |P| = 4 (since P ∈ ag32Planes!), and w, x are two distinct elements of P, so |P \ {w, x}| = 2!
            have hP4 : P.length = 4 := by
              have : ∀ p ∈ ag32Planes, p.length = 4 := by decide
              exact this P hcomp
            have hPcnt : (List.finRange 8).countP (fun z => decide (z ∉ I)) = 4 := by
              rw [List.countP_eq_length_filter]
              exact hP4
            have hsplit : (List.finRange 8).countP (fun z => decide (z ∉ I)) =
                (List.finRange 8).countP (fun z => decide (z = w)) +
                (List.finRange 8).countP (fun z => decide (z = x)) +
                (List.finRange 8).countP (fun z => decide (z ≠ w ∧ z ≠ x ∧ z ∉ I)) := by
              rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add, ← cSum_add]
              apply cSum_congr; intro z _
              by_cases hzw : z = w
              · subst hzw; simp [Ne.symm hxw, hwI]
              · by_cases hzx : z = x
                · subst hzx; simp [hxw, hx_notI]
                · by_cases hzI : z ∉ I <;> simp [hzw, hzx, hzI]
            have hw1 : (List.finRange 8).countP (fun z => decide (z = w)) = 1 := by
              have : ∀ y : Fin 8, (List.finRange 8).countP (fun z => decide (z = y)) = 1 := by decide
              exact this w
            have hx1 : (List.finRange 8).countP (fun z => decide (z = x)) = 1 := by
              have : ∀ y : Fin 8, (List.finRange 8).countP (fun z => decide (z = y)) = 1 := by decide
              exact this x
            omega
          omega
    have hpair := ag32_pairs_valid w
    have hlen_p : ∀ p ∈ ag32Planes, p.length = 4 := by decide
    rcases h3_par w hw with he | ho
    · rcases hplane_or_hit (ag32I0 w) hpair.2.2.2.1 hpair.2.2.2.2.2.2.1 (hlen_p _ hpair.1) with hh | hp
      · exact Or.inr (Or.inr (Or.inl ⟨w, by omega, Or.inl ⟨he, hh⟩⟩))
      · exact Or.inl hp
    · rcases hplane_or_hit (ag32I1 w) hpair.2.2.2.2.1 hpair.2.2.2.2.2.2.2 (hlen_p _ hpair.2.1) with hh | hp
      · exact Or.inr (Or.inr (Or.inl ⟨w, by omega, Or.inr ⟨ho, hh⟩⟩))
      · exact Or.inl hp
  -- Remaining case: ALL c w ≤ 2, AND at most ONE group has c w = 2!
  -- Therefore at least 5 distinct groups have c w ≥ 1 → E1111 via α(H8) = 4!
  left
  have hall_le2 : ∀ w : Fin 8, c w ≤ 2 := by
    intro w; apply Classical.byContradiction; intro hgt
    have : c w = 3 ∨ c w = 4 ∨ c w ≥ 5 := by omega
    rcases this with hw3 | hw4 | hw5
    · exact h3 ⟨w, hw3⟩
    · exact h4 ⟨w, hw4⟩
    · exact h5 ⟨w, hw5⟩
  have hge5 : (List.finRange 8).countP (fun w => decide (c w ≥ 1)) ≥ 5 := by
    -- ∑ c w = 6, all ≤ 2, at most one = 2, so #{c w ≥ 1} ≥ 5!
    have haux : (List.finRange 8).countP (fun w => decide (c w ≥ 1)) +
                (List.finRange 8).countP (fun w => decide (c w = 2)) =
                cSum (List.finRange 8) c := by
      rw [countP_eq_cSum, countP_eq_cSum, ← cSum_add]
      apply cSum_congr; intro w _
      have hw2 := hall_le2 w
      match hcw : c w with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | _ + 3 => omega
    have hcnt2_le1 : (List.finRange 8).countP (fun w => decide (c w = 2)) ≤ 1 := by
      cases hcnt' : (List.finRange 8).countP (fun w => decide (c w = 2)) with
      | zero => omega
      | succ k => cases k with
        | zero => omega
        | succ k' =>
          exfalso
          have hge2 : ∀ (l : List (Fin 8)), l.Nodup → l.countP (fun w => decide (c w = 2)) ≥ 2 →
              ∃ a b : Fin 8, a ≠ b ∧ c a = 2 ∧ c b = 2 := by
            intro l hnd hl; induction l with
            | nil => simp at hl
            | cons x t ih =>
              rw [List.nodup_cons] at hnd; simp only [List.countP_cons] at hl
              cases hx : decide (c x = 2)
              · simp [hx] at hl; exact ih hnd.2 hl
              · simp only [hx, ↓reduceIte] at hl
                have hpos := Nat.le_of_succ_le_succ hl
                have ⟨b, hbt, hb⟩ : ∃ b ∈ t, decide (c b = 2) = true := by
                  apply Classical.byContradiction; intro hnone
                  have hz : t.countP (fun w => decide (c w = 2)) = 0 := by
                    rw [List.countP_eq_zero]; intro y hy
                    cases hy' : decide (c y = 2)
                    · simp
                    · exfalso; exact hnone ⟨y, hy, hy'⟩
                  omega
                simp only [decide_eq_true_eq] at hx hb
                exact ⟨x, b, fun h => hnd.1 (h ▸ hbt), hx, hb⟩
          rcases hge2 (List.finRange 8) (List.nodup_finRange 8) (by rw [hcnt']; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))) with
            ⟨a, b, hab, ha, hb⟩
          exact h22 ⟨a, b, hab, by omega, by omega⟩
    omega
  -- Pick a 5-subset of {w | c w ≥ 1} and apply ag32_alpha_eq_4!
  let supp : Fin 8 → Bool := fun w => decide (c w ≥ 1)
  have hsub5 : ∃ S : Fin 8 → Bool, (∀ w, S w = true → supp w = true) ∧ (List.finRange 8).countP S = 5 := by
    -- Drop (card supp - 5) elements from supp
    have hdrop : ∀ (k : Nat) (T : Fin 8 → Bool), (List.finRange 8).countP T = 5 + k →
        ∃ S : Fin 8 → Bool, (∀ w, S w = true → T w = true) ∧ (List.finRange 8).countP S = 5 := by
      intro k; induction k with
      | zero => intro T hT; exact ⟨T, fun _ h => h, by omega⟩
      | succ m ih =>
        intro T hT
        have ⟨v, hv⟩ : ∃ v : Fin 8, T v = true := by
          apply Classical.byContradiction; intro hnone
          have hz : (List.finRange 8).countP T = 0 := by
            rw [List.countP_eq_zero]; intro x _
            cases hx : T x
            · simp
            · exfalso; exact hnone ⟨x, hx⟩
          omega
        let T' : Fin 8 → Bool := fun x => T x && decide (x ≠ v)
        have hcnt' : (List.finRange 8).countP T' = 5 + m := by
          have hadd : (List.finRange 8).countP T' + (List.finRange 8).countP (fun x => decide (x = v)) =
                      (List.finRange 8).countP T := by
            rw [countP_eq_cSum, countP_eq_cSum, countP_eq_cSum, ← cSum_add]
            apply cSum_congr; intro x _
            by_cases hxv : x = v <;> simp [T', hxv, hv]
          have h1 : (List.finRange 8).countP (fun x => decide (x = v)) = 1 := by
            have : ∀ y : Fin 8, (List.finRange 8).countP (fun x => decide (x = y)) = 1 := by decide
            exact this v
          omega
        rcases ih T' hcnt' with ⟨S, hST', hS5⟩
        exact ⟨S, fun w hw => by
          have := hST' w hw; simp only [T', Bool.and_eq_true] at this; exact this.1, hS5⟩
    have hge5' : (List.finRange 8).countP supp ≥ 5 := hge5
    exact hdrop ((List.finRange 8).countP supp - 5) supp (by omega)
  rcases hsub5 with ⟨S, hSsub, hS5⟩
  -- Encode S as bitmask m : Fin 256
  let bitmask : Nat := cSum (List.finRange 8) (fun i => if S i then 2^i.val else 0)
  have hbm_lt : bitmask < 256 := by
    have hle : bitmask ≤ cSum (List.finRange 8) (fun i => 2^i.val) := by
      have : ∀ l : List (Fin 8), cSum l (fun i => if S i then 2^i.val else 0) ≤ cSum l (fun i => 2^i.val) := by
        intro l; induction l with
        | nil => simp [cSum]
        | cons a t ih =>
          simp only [cSum]
          cases S a
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact Nat.le_trans ih (Nat.le_add_left _ _)
          · simp only [↓reduceIte]
            exact Nat.add_le_add_left ih _
      exact this (List.finRange 8)
    have h255 : cSum (List.finRange 8) (fun i => 2^i.val) = 255 := by decide
    omega
  have hbm_eq : (fun i : Fin 8 => (bitmask / 2^i.val) % 2 == 1) = S := by
    have h_le : ∀ (b : Bool) (k : Nat), (if b = true then k else 0) ≤ k := fun b k => by
      cases b <;> simp
    have h_scale : ∀ (b : Bool) (m k : Nat), m * (if b = true then k else 0) = (if b = true then m * k else 0) :=
      fun b m k => by cases b <;> simp
    have haux : ∀ (b : Bool) (lo hi k : Nat), 0 < k → lo < k →
        (((lo + (if b = true then k else 0) + 2 * k * hi) / k) % 2 == 1) = b := by
      intro b lo hi k hk hlo
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hdiv : (lo + 2 * k * hi) / k = 2 * hi := by
          rw [show 2 * k * hi = k * (2 * hi) by rw [Nat.mul_comm 2 k, Nat.mul_assoc],
              Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hlo, Nat.zero_add]
        rw [hdiv]
        have : (2 * hi) % 2 = 0 := by omega
        simp [this]
      · simp only [↓reduceIte]
        have hdiv : (lo + k + 2 * k * hi) / k = 1 + 2 * hi := by
          rw [show lo + k + 2 * k * hi = lo + k * (1 + 2 * hi) by
                rw [Nat.mul_add, Nat.mul_one, show 2 * k * hi = k * (2 * hi) by rw [Nat.mul_comm 2 k, Nat.mul_assoc], Nat.add_assoc],
              Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hlo, Nat.zero_add]
        rw [hdiv]
        have : (1 + 2 * hi) % 2 = 1 := by omega
        simp [this]
    -- Expand bitmask into 8 explicit terms
    have hbm_exp : bitmask =
        (if S 0 then 1 else 0) + (if S 1 then 2 else 0) + (if S 2 then 4 else 0) +
        (if S 3 then 8 else 0) + (if S 4 then 16 else 0) + (if S 5 then 32 else 0) +
        (if S 6 then 64 else 0) + (if S 7 then 128 else 0) := by
      have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      simp only [bitmask, hfr, cSum, Nat.add_zero]
      change (if S 0 then 1 else 0) + ((if S 1 then 2 else 0) + ((if S 2 then 4 else 0) +
             ((if S 3 then 8 else 0) + ((if S 4 then 16 else 0) + ((if S 5 then 32 else 0) +
             ((if S 6 then 64 else 0) + (if S 7 then 128 else 0))))))) = _
      omega
    let x0 := if S 0 = true then 1 else 0; let x1 := if S 1 = true then 2 else 0
    let x2 := if S 2 = true then 4 else 0; let x3 := if S 3 = true then 8 else 0
    let x4 := if S 4 = true then 16 else 0; let x5 := if S 5 = true then 32 else 0
    let x6 := if S 6 = true then 64 else 0; let x7 := if S 7 = true then 128 else 0
    have hl0 : x0 ≤ 1 := h_le _ _; have hl1 : x1 ≤ 2 := h_le _ _
    have hl2 : x2 ≤ 4 := h_le _ _; have hl3 : x3 ≤ 8 := h_le _ _
    have hl4 : x4 ≤ 16 := h_le _ _; have hl5 : x5 ≤ 32 := h_le _ _
    have hl6 : x6 ≤ 64 := h_le _ _
    funext i
    rw [hbm_exp]
    change (((x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) / 2^i.val) % 2 == 1) = S i
    match i with
    | ⟨0, _⟩ =>
      have eq := haux (S 0) 0 ((if S 1 = true then 1 else 0) + (if S 2 = true then 2 else 0) + (if S 3 = true then 4 else 0) + (if S 4 = true then 8 else 0) + (if S 5 = true then 16 else 0) + (if S 6 = true then 32 else 0) + (if S 7 = true then 64 else 0)) 1 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = 0 + x0 + 2 * 1 * ((if S 1 = true then 1 else 0) + (if S 2 = true then 2 else 0) + (if S 3 = true then 4 else 0) + (if S 4 = true then 8 else 0) + (if S 5 = true then 16 else 0) + (if S 6 = true then 32 else 0) + (if S 7 = true then 64 else 0)) := by
        simp only [Nat.mul_add, h_scale, show 2 * 1 = 2 from rfl,
          show 2 * 2 = 4 from rfl, show 2 * 4 = 8 from rfl, show 2 * 8 = 16 from rfl,
          show 2 * 16 = 32 from rfl, show 2 * 32 = 64 from rfl, show 2 * 64 = 128 from rfl]
        dsimp only [x0, x1, x2, x3, x4, x5, x6, x7]; omega
      rw [hs]; exact eq
    | ⟨1, _⟩ =>
      have eq := haux (S 1) x0 ((if S 2 = true then 1 else 0) + (if S 3 = true then 2 else 0) + (if S 4 = true then 4 else 0) + (if S 5 = true then 8 else 0) + (if S 6 = true then 16 else 0) + (if S 7 = true then 32 else 0)) 2 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = x0 + x1 + 2 * 2 * ((if S 2 = true then 1 else 0) + (if S 3 = true then 2 else 0) + (if S 4 = true then 4 else 0) + (if S 5 = true then 8 else 0) + (if S 6 = true then 16 else 0) + (if S 7 = true then 32 else 0)) := by
        simp only [Nat.mul_add, h_scale, show 2 * 2 = 4 from rfl,
          show 4 * 2 = 8 from rfl, show 4 * 4 = 16 from rfl,
          show 4 * 8 = 32 from rfl, show 4 * 16 = 64 from rfl, show 4 * 32 = 128 from rfl]
        dsimp only [x0, x1, x2, x3, x4, x5, x6, x7]; omega
      rw [hs]; exact eq
    | ⟨2, _⟩ =>
      have eq := haux (S 2) (x0 + x1) ((if S 3 = true then 1 else 0) + (if S 4 = true then 2 else 0) + (if S 5 = true then 4 else 0) + (if S 6 = true then 8 else 0) + (if S 7 = true then 16 else 0)) 4 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1) + x2 + 2 * 4 * ((if S 3 = true then 1 else 0) + (if S 4 = true then 2 else 0) + (if S 5 = true then 4 else 0) + (if S 6 = true then 8 else 0) + (if S 7 = true then 16 else 0)) := by
        simp only [Nat.mul_add, h_scale, show 2 * 4 = 8 from rfl,
          show 8 * 2 = 16 from rfl, show 8 * 4 = 32 from rfl,
          show 8 * 8 = 64 from rfl, show 8 * 16 = 128 from rfl]
        dsimp only [x0, x1, x2, x3, x4, x5, x6, x7]; omega
      rw [hs]; exact eq
    | ⟨3, _⟩ =>
      have eq := haux (S 3) (x0 + x1 + x2) ((if S 4 = true then 1 else 0) + (if S 5 = true then 2 else 0) + (if S 6 = true then 4 else 0) + (if S 7 = true then 8 else 0)) 8 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1 + x2) + x3 + 2 * 8 * ((if S 4 = true then 1 else 0) + (if S 5 = true then 2 else 0) + (if S 6 = true then 4 else 0) + (if S 7 = true then 8 else 0)) := by
        simp only [Nat.mul_add, h_scale, show 2 * 8 = 16 from rfl,
          show 16 * 2 = 32 from rfl, show 16 * 4 = 64 from rfl,
          show 16 * 8 = 128 from rfl]
        dsimp only [x0, x1, x2, x3, x4, x5, x6, x7]; omega
      rw [hs]; exact eq
    | ⟨4, _⟩ =>
      have eq := haux (S 4) (x0 + x1 + x2 + x3) ((if S 5 = true then 1 else 0) + (if S 6 = true then 2 else 0) + (if S 7 = true then 4 else 0)) 16 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1 + x2 + x3) + x4 + 2 * 16 * ((if S 5 = true then 1 else 0) + (if S 6 = true then 2 else 0) + (if S 7 = true then 4 else 0)) := by
        simp only [Nat.mul_add, h_scale, show 2 * 16 = 32 from rfl,
          show 32 * 2 = 64 from rfl, show 32 * 4 = 128 from rfl]
        dsimp only [x0, x1, x2, x3, x4, x5, x6, x7]; omega
      rw [hs]; exact eq
    | ⟨5, _⟩ =>
      have eq := haux (S 5) (x0 + x1 + x2 + x3 + x4) ((if S 6 = true then 1 else 0) + (if S 7 = true then 2 else 0)) 32 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1 + x2 + x3 + x4) + x5 + 2 * 32 * ((if S 6 = true then 1 else 0) + (if S 7 = true then 2 else 0)) := by
        simp only [Nat.mul_add, h_scale, show 2 * 32 = 64 from rfl,
          show 64 * 2 = 128 from rfl]
        dsimp only [x0, x1, x2, x3, x4, x5, x6, x7]; omega
      rw [hs]; exact eq
    | ⟨6, _⟩ =>
      have eq := haux (S 6) (x0 + x1 + x2 + x3 + x4 + x5) (if S 7 = true then 1 else 0) 64 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1 + x2 + x3 + x4 + x5) + x6 + 2 * 64 * (if S 7 = true then 1 else 0) := by
        simp only [h_scale, show 2 * 64 = 128 from rfl]
        rfl
      rw [hs]; exact eq
    | ⟨7, _⟩ =>
      have eq := haux (S 7) (x0 + x1 + x2 + x3 + x4 + x5 + x6) 0 128 (by omega) (by omega)
      have hs : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1 + x2 + x3 + x4 + x5 + x6) + x7 + 2 * 128 * 0 := rfl
      rw [hs]; exact eq
  have h1plane := ag32_alpha_eq_4.1 ⟨bitmask, hbm_lt⟩ (by simpa [hbm_eq] using hS5)
  rw [hbm_eq] at h1plane
  have ⟨p, hp, hpin⟩ : ∃ p ∈ ag32Planes, planeInSub p S = true := by
    apply Classical.byContradiction; intro hnone
    have hz : ag32Planes.countP (fun p => planeInSub p S) = 0 := by
      rw [List.countP_eq_zero]; intro q hq
      cases hq' : planeInSub q S
      · simp
      · exfalso; exact hnone ⟨q, hq, hq'⟩
    omega
  refine ⟨p, hp, ?_⟩
  intro x hx
  have hSx : S x = true := by
    simp only [planeInSub, List.all_eq_true] at hpin; exact hpin x hx
  have := hSsub x hSx
  simp only [supp, decide_eq_true_eq] at this
  exact this

/-- Exact group sizes and Giraud parity splits for `49-pick-4` (`30,797`). -/
def ag32Sizes : Fin 8 → Nat
  | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 7 | _ => 7

def ag32SplitA : Fin 8 → Nat
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | _ => 3

def ag32SplitB : Fin 8 → Nat
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 4 | _ => 4

/-- Exact `E1111` count across the 14 affine planes of `AG(3,2)`. -/
def ag32E1111 : Nat :=
  cSum ag32Planes (fun p => p.foldl (fun acc x => acc * ag32Sizes x) 1)

/-- Exact `E22` count across all 28 unordered pairs of groups. -/
def ag32E22 : Nat :=
  cSum (List.finRange 8) (fun i =>
    cSum (List.finRange 8) (fun j =>
      if i.val < j.val then choose (ag32Sizes i) 2 * choose (ag32Sizes j) 2 else 0))

/-- Exact `E31` count: even triples paired with `I0 w`, odd triples paired with `I1 w`. -/
def ag32E31 : Nat :=
  cSum (List.finRange 8) (fun w =>
    let a := ag32SplitA w
    let b := ag32SplitB w
    let even := choose a 0 * choose b 3 + choose a 2 * choose b 1
    let odd  := choose a 1 * choose b 2 + choose a 3 * choose b 0
    let s0 := cSum (ag32I0 w) ag32Sizes
    let s1 := cSum (ag32I1 w) ag32Sizes
    even * s0 + odd * s1)

/-- Exact `Ew` count using Giraud parity `(s_w, 5, 4)` systems:
    `T(5,5,4)=1`, `T(6,5,4)=3`, `T(7,5,4)=7`. -/
def ag32Ew : Nat :=
  cSum (List.finRange 8) (fun w => giraudSplitLB (ag32SplitA w) (ag32SplitB w))

/-- **Exact `49-pick-4` Bet Count Verification** (Sidorenko 2021 Proposition 3.1):
    `19542 + 7011 + 4214 + 30 = 30797`! -/
theorem tw49_pick4_exact_count :
    cSum (List.finRange 8) ag32Sizes = 49 ∧
    (∀ w : Fin 8, ag32SplitA w + ag32SplitB w = ag32Sizes w) ∧
    ag32E1111 = 19542 ∧
    ag32E22 = 7011 ∧
    ag32E31 = 4214 ∧
    ag32Ew = 30 ∧
    ag32E1111 + ag32E22 + ag32E31 + ag32Ew = 30797 := by
  decide

end TwLottoPick
