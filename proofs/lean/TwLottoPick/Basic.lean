/-
  TwLottoPick/Basic.lean
  Core definitions for finite subsets on `Fin n`, Turán winning systems,
  covering designs, and the formal complementation duality theorem.
  Pure Lean 4 (no Mathlib, no sorry/axiom/admit/native_decide).
-/

namespace TwLottoPick

/-- A decidable subset of `Fin n`, represented by its indicator function. -/
abbrev Sub (n : Nat) := Fin n → Bool

/-- Cardinality of a subset of `Fin n`. -/
def card {n : Nat} (s : Sub n) : Nat :=
  (List.finRange n).countP s

/-- Complement of a subset of `Fin n`. -/
def comp {n : Nat} (s : Sub n) : Sub n :=
  fun i => !s i

/-- Subset relation `a ⊆ b`. -/
def Subset {n : Nat} (a b : Sub n) : Prop :=
  ∀ i : Fin n, a i = true → b i = true

/-- Double complementation is the identity. -/
theorem comp_comp {n : Nat} (s : Sub n) : comp (comp s) = s := by
  funext i
  cases h : s i <;> simp [comp, h]

/-- Complementation reverses subset inclusion. -/
theorem subset_comp_iff {n : Nat} (a b : Sub n) :
    Subset a b ↔ Subset (comp b) (comp a) := by
  constructor
  · intro hab i hb
    simp only [comp, Bool.not_eq_true'] at hb ⊢
    cases ha : a i
    · rfl
    · have := hab i ha
      rw [this] at hb
      cases hb
  · intro hba i ha
    have h1 := hba i
    cases hb : b i
    · have : comp b i = true := by simp [comp, hb]
      have := h1 this
      simp [comp, ha] at this
    · rfl

/-- For any list and boolean predicate, `countP p + countP (!p) = length`. -/
theorem list_countP_add_not {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- `card s + card (comp s) = n`. -/
theorem card_add_card_comp {n : Nat} (s : Sub n) :
    card s + card (comp s) = n := by
  unfold card comp
  rw [list_countP_add_not]
  exact List.length_finRange

/-- `card (comp s) = n - card s`. -/
theorem card_comp {n : Nat} (s : Sub n) :
    card (comp s) = n - card s := by
  have h := card_add_card_comp s
  omega

/-- A subset of cardinality `k` has complement of cardinality `n - k`. -/
theorem card_comp_eq {n k : Nat} (s : Sub n) (_hk : k ≤ n) (hs : card s = k) :
    card (comp s) = n - k := by
  rw [card_comp, hs]

/-- Conversely, if `card (comp s) = n - k` and `k ≤ n`, then `card s = k`. -/
theorem card_eq_of_card_comp {n k : Nat} (s : Sub n) (hk : k ≤ n)
    (hs : card (comp s) = n - k) : card s = k := by
  have h := card_add_card_comp s
  omega

/-- Cardinality of a subset is at most `n`. -/
theorem card_le {n : Nat} (s : Sub n) : card s ≤ n := by
  have h := card_add_card_comp s
  omega

/-- Image of a family of subsets under complementation. -/
def compFamily {n : Nat} (F : List (Sub n)) : List (Sub n) :=
  F.map comp

/-- Complementation preserves family size. -/
theorem compFamily_length {n : Nat} (F : List (Sub n)) :
    (compFamily F).length = F.length := by
  simp [compFamily]

/-- A Turán `(n, p, k)` winning system (i.e., `T(n, p, k)` system):
    a list of `k`-subsets of `Fin n` such that every `p`-subset of `Fin n`
    contains at least one `k`-subset from the list. -/
structure IsTuranSystem (n p k : Nat) (H : List (Sub n)) : Prop where
  uniform : ∀ e ∈ H, card e = k
  hits    : ∀ d : Sub n, card d = p → ∃ e ∈ H, Subset e d

/-- A Covering design `C(n, m, q)` (also denoted `(v, k, t)` with `v=n, k=m, t=q`):
    a list of `m`-subsets of `Fin n` such that every `q`-subset of `Fin n`
    is contained in at least one `m`-subset from the list. -/
structure IsCoveringDesign (n m q : Nat) (C : List (Sub n)) : Prop where
  uniform : ∀ b ∈ C, card b = m
  covers  : ∀ t : Sub n, card t = q → ∃ b ∈ C, Subset t b

/-- **Turán–Covering Duality Theorem**:
    For `k ≤ p ≤ n`, `H` is a Turán `(n, p, k)` system iff `compFamily H` is a
    Covering design `C(n, n - k, n - p)`. -/
theorem turan_covering_duality {n p k : Nat} (hk : k ≤ n) (hp : p ≤ n)
    (H : List (Sub n)) :
    IsTuranSystem n p k H ↔ IsCoveringDesign n (n - k) (n - p) (compFamily H) := by
  constructor
  · intro hT
    refine ⟨?_, ?_⟩
    · intro b hb
      simp only [compFamily, List.mem_map] at hb
      rcases hb with ⟨e, he, rfl⟩
      exact card_comp_eq e hk (hT.uniform e he)
    · intro t ht
      have hdt : card (comp t) = p := by
        have h1 := card_add_card_comp t
        omega
      rcases hT.hits (comp t) hdt with ⟨e, he, hed⟩
      refine ⟨comp e, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · have := (subset_comp_iff e (comp t)).mp hed
        rwa [comp_comp] at this
  · intro hC
    refine ⟨?_, ?_⟩
    · intro e he
      have hb : comp e ∈ compFamily H := List.mem_map.mpr ⟨e, he, rfl⟩
      exact card_eq_of_card_comp e hk (hC.uniform (comp e) hb)
    · intro d hd
      have htd : card (comp d) = n - p := card_comp_eq d hp hd
      rcases hC.covers (comp d) htd with ⟨b, hb, htb⟩
      simp only [compFamily, List.mem_map] at hb
      rcases hb with ⟨e, he, rfl⟩
      refine ⟨e, he, ?_⟩
      have := (subset_comp_iff (comp d) (comp e)).mp htb
      rwa [comp_comp, comp_comp] at this

/-- Exact binomial coefficient `choose n k` using Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [choose, ih]; omega

theorem choose_two (n : Nat) : choose n 2 = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih]
    match n with
    | 0 => rfl
    | m + 1 =>
      rw [choose_one (m + 1)]
      have hprod : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        have h1 : (m + 2) * (m + 1) = (m + 1) * (m + 1) + (m + 1) := Nat.succ_mul (m + 1) (m + 1)
        have h2 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ (m + 1) m
        omega
      simp only [Nat.add_sub_cancel]
      rw [hprod]
      omega

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      rw [ih (by omega : m < j), ih (by omega : m < j + 1)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (by omega : m < m + 1)]

end TwLottoPick
