import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Combinatorial verification of the last two lengths for the cyclic simplex.
The reduction of matrix words to this grid is proved on paper.
-/
namespace Simplex

/-- At length n(n-1)+1-k the pair of end indices with sum s is reachable. -/
def Hit (n k s : ℕ) : Prop :=
  ∃ a b : ℕ, n * n = n + k + s + a * n + b * (n+1)

lemma upper_hits (n s : ℕ) (hn : 2 ≤ n) (hs : s ≤ 2*n)
    (h₁ : s ≠ 1) (h₂ : s ≠ n+1) (h₃ : s ≠ n+2) : Hit n 0 s := by
  by_cases h : s = 0
  · refine ⟨n-1, 0, ?_⟩
    nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  by_cases h' : s ≤ n
  · refine ⟨s-2, n-s, ?_⟩
    nlinarith [Nat.sub_add_cancel (show 2 ≤ s by omega), Nat.sub_add_cancel h']
  · refine ⟨s-(n+3), 2*n-s, ?_⟩
    nlinarith [Nat.sub_add_cancel (show n+3 ≤ s by omega), Nat.sub_add_cancel hs]

lemma lower_misses {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ 2*n) (h : Hit n 1 s) :
    s ≠ 0 ∧ s ≠ n ∧ s ≠ n+1 ∧ s ≠ 2*n := by
  obtain ⟨a, b, h⟩ := h
  have hb : b + 2 ≤ n := by
    by_contra! h'
    nlinarith
  have low : a + b + 3 ≥ n := by
    by_contra! h'
    nlinarith
  have high : a + b + 2 ≤ n := by
    by_contra! h'
    nlinarith
  have cases : a + b + 2 = n ∨ a + b + 3 = n := by omega
  rcases cases with h'|h'
  · have : s+b+1 = n := by nlinarith
    omega
  · have : s+b+1 = 2*n := by nlinarith
    omega

open Finset

/-- Arrays arising from the simplex have zero row and column sums. -/
def Balanced {R : Type*} [AddCommMonoid R] (n : ℕ) (C : ℕ → ℕ → R) : Prop :=
  (∀ i ≤ n, ∑ j ∈ range (n+1), C i j = 0) ∧
  (∀ j ≤ n, ∑ i ∈ range (n+1), C i j = 0)

def Vanishes {R : Type*} [Zero R] (n k : ℕ) (C : ℕ → ℕ → R) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, Hit n k (i+j) → C i j = 0

lemma final_entry {R : Type*} [AddCommMonoid R] {n x : ℕ} {f : ℕ → R}
    (h : ∑ i ∈ range (n+1), f i = 0) (hx : x ≤ n)
    (hf : ∀ i ≤ n, i ≠ x → f i = 0) : f x = 0 := by
  have hx' : x ∈ range (n+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem x hx' (fun i hi => hf i (by have := mem_range.mp hi; omega))] at h
  exact h

/-- No nonzero balanced array can annihilate the reachable grid at length L. -/
theorem upper_grid {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 2 ≤ n)
    {C : ℕ → ℕ → R} (bal : Balanced n C) (v : Vanishes n 0 C) :
    ∀ i ≤ n, ∀ j ≤ n, C i j = 0 := by
  have good (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (h₁ : i+j ≠ 1)
      (h₂ : i+j ≠ n+1) (h₃ : i+j ≠ n+2) : C i j = 0 :=
    v i hi j hj (upper_hits _ _ hn (by omega) h₁ h₂ h₃)
  have row0 : ∀ j ≤ n, C 0 j = 0 := by
    have one : C 0 1 = 0 := by
      apply final_entry (bal.1 0 (by omega)) (by omega)
      intro j hj h
      apply good <;> omega
    intro j hj
    by_cases h : j = 1
    · subst j; exact one
    apply good <;> omega
  have rows (i : ℕ) (hi : i ≤ n) : ∀ j ≤ n, C i j = 0 := by
    induction i with
    | zero => exact row0
    | succ i ih =>
      have hit (j : ℕ) (hj : j ≤ n) (h : i+1+j ≠ n+1) : C (i+1) j = 0 := by
        by_cases he' : i+1+j = 1 ∨ i+1+j = n+2
        case neg => apply good <;> omega
        apply final_entry (bal.2 j hj) hi
        intro k hk hki
        by_cases he : k = i
        · subst k; exact ih (by omega) j hj
        apply good <;> omega
      intro j hj
      by_cases h : i+1+j = n+1
      · apply final_entry (bal.1 _ hi) hj
        intro k hk hkj
        exact hit k hk (by omega)
      exact hit j hj h
  exact rows

section Lower
variable {R : Type*} [Ring R]

/-- The two cyclic antidiagonals. -/
def cyclic (n i j : ℕ) : R :=
  (if i+j = 0 ∨ i+j = n+1 then 1 else 0) - (if i+j = n then 1 else 0)

/-- A second witness on the four corners of the grid. -/
def corner (n i j : ℕ) : R :=
  ((if i = 0 then 1 else 0) - (if i = n then 1 else 0)) *
  ((if j = 0 then 1 else 0) - (if j = n then 1 else 0))

lemma cyclic_balanced (n : ℕ) : Balanced n (cyclic (R := R) n) := by
  have rows (i : ℕ) (hi : i ≤ n) :
      ∑ j ∈ range (n+1), cyclic (R := R) n i j = 0 := by
    let a := if i = 0 then 0 else n+1-i
    have ha : a < n+1 := by unfold a; split <;> omega
    have hb : n-i < n+1 := by omega
    have e (j : ℕ) (hj : j ∈ range (n+1)) :
        cyclic (R := R) n i j =
          (if j = a then (1:R) else 0) - (if j = n-i then 1 else 0) := by
      have := mem_range.mp hj
      have h₁ : (i+j = 0 ∨ i+j = n+1) ↔ j = a := by unfold a; split <;> omega
      have h₂ : i+j = n ↔ j = n-i := by omega
      simp only [cyclic, h₁, h₂]
    rw [sum_congr rfl e, sum_sub_distrib]
    simp [Finset.sum_ite_eq', ha, hb]
  refine ⟨rows, ?_⟩
  intro j hj
  simpa only [cyclic, Nat.add_comm j] using rows j hj

lemma corner_balanced (n : ℕ) : Balanced n (corner (R := R) n) := by
  constructor
  · intro i _
    simp only [corner, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  · intro j _
    simp only [corner, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']

/-- At length L-1 the two witnesses vanish on every reachable pair. -/
theorem lower_grid {n : ℕ} (hn : 2 ≤ n) :
    Vanishes n 1 (cyclic (R := R) n) ∧ Vanishes n 1 (corner (R := R) n) := by
  constructor
  · intro i hi j hj h
    obtain ⟨a,b,c,_⟩ := lower_misses hn (by omega) h
    simp only [cyclic, a, b, c, or_self, if_false, sub_zero]
  · intro i hi j hj h
    obtain ⟨a,b,_,d⟩ := lower_misses hn (by omega) h
    by_cases hx : i = 0 ∨ i = n
    · have hj₀ : j ≠ 0 := by omega
      have hjₙ : j ≠ n := by omega
      simp [corner, hj₀, hjₙ]
    · push Not at hx
      simp [corner, hx.1, hx.2]

/-- Independence over any ring, obtained by evaluating two grid positions. -/
theorem lower_independent {n : ℕ} (hn : 2 ≤ n) (a b : R)
    (h : ∀ i ≤ n, ∀ j ≤ n, a * cyclic n i j + b * corner n i j = 0) :
    a = 0 ∧ b = 0 := by
  have h₁ := h 1 (by omega) (n-1) (by omega)
  have h₂ := h 0 (by omega) 0 (by omega)
  have p : 1+(n-1) = n := by omega
  have q : 1 ≠ n := by omega
  have r : 0 ≠ n := by omega
  have s : n ≠ 0 := by omega
  simp [cyclic, corner, p, q, s] at h₁
  simp [cyclic, corner, h₁, r, s] at h₂
  exact ⟨h₁, h₂⟩

end Lower
end Simplex
