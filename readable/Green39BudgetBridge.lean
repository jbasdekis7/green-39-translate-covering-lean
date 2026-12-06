import FormalConjectures.GreensOpenProblems.«39»
import Mathlib

/-! Integer translate budgets at the square-root slice of Green 39.
The five declarations through `G39Theta.bridge` are by @alecsphys. -/
-- uses note #514760

open Filter Topology
open scoped Pointwise

namespace G39Theta

lemma coverable_mono (p k c c' : ℕ) (h : c ≤ c') :
    Green39.proportionCoverable p k c ≤ Green39.proportionCoverable p k c' := by
  unfold Green39.proportionCoverable
  split_ifs with h0 hk
  · exact le_rfl
  · exact le_rfl
  · have : NeZero p := ⟨h0⟩
    dsimp only
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, hA.2.imp fun T hT => ⟨hT.1.trans h, hT.2⟩⟩

lemma coverable_le_one (p k c : ℕ) : Green39.proportionCoverable p k c ≤ 1 := by
  unfold Green39.proportionCoverable
  split_ifs with h0 hk
  · exact zero_le_one
  · exact zero_le_one
  · have : NeZero p := ⟨h0⟩
    dsimp only
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro A hA
    rw [Finset.mem_filter] at hA
    exact hA.1

lemma floor_rpow_half (p : ℕ) : ⌊(p : ℝ) ^ (1 / 2 : ℝ)⌋₊ = Nat.sqrt p := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.nat_floor_real_sqrt_eq_nat_sqrt

lemma budget_le (C : ℝ) (d p : ℕ) (hC0 : 0 ≤ C) (hC : C + 1 ≤ d) (hp : d * d ≤ p) :
    ⌊C * (p : ℝ) ^ (1 - 1 / 2 : ℝ)⌋₊ ≤ d * Nat.sqrt p := by
  have hs : (d : ℝ) ≤ (Nat.sqrt p : ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hp
  have hlt : Real.sqrt (p : ℝ) < (Nat.sqrt p : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' p
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow]
  apply Nat.floor_le_of_le
  push_cast
  have h1 : C * Real.sqrt (p : ℝ) ≤ C * ((Nat.sqrt p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlt.le hC0
  have h2 : C * ((Nat.sqrt p : ℝ) + 1) ≤ ((d : ℝ) - 1) * ((Nat.sqrt p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- If no natural budget constant `d` works for `k = Nat.sqrt p`, then `variant_theta` is false. -/
theorem bridge
    (H : ∀ d : ℕ, ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
        (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ (type_of% @Green39.green_39.variant_theta) := by
  intro h
  obtain ⟨C, hC, hT⟩ := h (1 / 2) (by norm_num) le_rfl
  refine H (⌈C⌉₊ + 1) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT tendsto_const_nhds ?_ ?_
  · obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes ((⌈C⌉₊ + 1) * (⌈C⌉₊ + 1))
    filter_upwards [eventually_ge_atTop (⟨q, hqp⟩ : {q : ℕ // q.Prime})] with p hp
    have hpq : (⌈C⌉₊ + 1) * (⌈C⌉₊ + 1) ≤ (p : ℕ) := hq.trans hp
    dsimp only
    rw [floor_rpow_half]
    have hb := budget_le C (⌈C⌉₊ + 1) p (by linarith) (by push_cast; linarith [Nat.le_ceil C]) hpq
    exact_mod_cast coverable_mono _ _ _ _ hb
  · exact Eventually.of_forall fun p => by exact_mod_cast coverable_le_one _ _ _

/- The following corollaries give the strict real-budget comparison and
   allow a future estimate to cover just a cofinal set of integer budgets. -/

theorem eventually_budget_le_of_lt (C : ℝ) (d : ℕ) (hC : 0 ≤ C) (hCd : C < d) :
    ∀ᶠ p : {q : ℕ // q.Prime} in atTop,
      ⌊C * (p : ℝ) ^ (1 - 1 / 2 : ℝ)⌋₊ ≤ d * Nat.sqrt p := by
  let n := ⌈C / ((d : ℝ) - C)⌉₊
  obtain ⟨q, hnq, hq⟩ := Nat.exists_infinite_primes (n * n)
  filter_upwards [eventually_ge_atTop (⟨q, hq⟩ : {q : ℕ // q.Prime})] with p hp
  have hk : n ≤ Nat.sqrt p := Nat.le_sqrt.mpr (hnq.trans hp)
  have hratio : C / ((d : ℝ) - C) ≤ (Nat.sqrt p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hprod := (div_le_iff₀ (sub_pos.mpr hCd)).mp hratio
  have hs : Real.sqrt (p : ℝ) < (Nat.sqrt p : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' p.val
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  apply Nat.floor_le_of_le
  push_cast
  calc
    C * Real.sqrt (p : ℝ) ≤ C * ((Nat.sqrt p : ℝ) + 1) := mul_le_mul_of_nonneg_left hs.le hC
    _ ≤ (d : ℝ) * (Nat.sqrt p : ℝ) := by linarith only [hprod]

theorem half_failure_of_integer_failure (C : ℝ) (d : ℕ) (hC : 0 ≤ C) (hCd : C < d)
    (hd : ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p ⌊(p : ℝ) ^ (1 / 2 : ℝ)⌋₊
        ⌊C * (p : ℝ) ^ (1 - 1 / 2 : ℝ)⌋₊ : ℝ)) atTop (𝓝 1) := by
  intro h
  apply hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_budget_le_of_lt C d hC hCd] with p hp
    rw [floor_rpow_half]
    exact_mod_cast coverable_mono _ _ _ _ hp
  · exact Eventually.of_forall fun p => by exact_mod_cast coverable_le_one _ _ _

theorem bridge_of_cofinal_failure
    (H : ∀ n : ℕ, ∃ d : ℕ, n ≤ d ∧ ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ (type_of% @Green39.green_39.variant_theta) := by
  apply bridge
  intro n hn
  obtain ⟨d, hnd, hd⟩ := H n
  apply hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hn tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun p => by
      exact_mod_cast coverable_mono _ _ _ _ (Nat.mul_le_mul_right (Nat.sqrt p) hnd)
  · exact Eventually.of_forall fun p => by exact_mod_cast coverable_le_one _ _ _

theorem bridge_of_cofinal_zero
    (H : ∀ n : ℕ, ∃ d : ℕ, n ≤ d ∧ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0)) :
    ¬ (type_of% @Green39.green_39.variant_theta) := by
  let : Nonempty {q : ℕ // q.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  apply bridge_of_cofinal_failure
  intro n
  obtain ⟨d, hnd, hd⟩ := H n
  exact ⟨d, hnd, fun h1 => zero_ne_one (tendsto_nhds_unique hd h1)⟩

end G39Theta
