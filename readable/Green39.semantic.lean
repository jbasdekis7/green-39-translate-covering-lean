import FormalConjectures.GreensOpenProblems.«39»
import Mathlib

/-! Adapted from Jordan's certified fixed-budget Green 39 proof, September 23, 2026.
https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632
Integer-budget bridge through G39Theta.bridge by @alecsphys. -/
-- uses note #514760

section
namespace Green39BudgetPowers

def degree (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 + 1

theorem degree_gates (d : ℕ) :
    2 ≤ degree d ∧ Odd (degree d) ∧ (d + 1) ^ 2 < degree d := by
  have h : 0 < (d + 1) ^ 2 := by positivity
  exact ⟨by unfold degree; omega, ⟨(d + 1) ^ 2, rfl⟩, by unfold degree; omega⟩

noncomputable section

def ell (L : ℝ) : ℝ := 16 * L * (L + 1)
def alpha (L : ℝ) : ℝ := 1 / (2 ^ 20 * L ^ 4)
def delta (L : ℝ) : ℝ := 8 * L * (L + 1) * alpha L
def epsilonRich (L : ℝ) : ℝ := 2 * delta L
def epsilonSparse (L : ℝ) : ℝ := 6 * (L + 1) * alpha L
def etaRich (L : ℝ) : ℝ := 1 / (8 * ell L)
def etaSparse (L : ℝ) : ℝ := 1 / (4 * L)
def richPower (L : ℝ) : ℝ := 1 - delta L + alpha L
def positivePower (L : ℝ) : ℝ := 1 - (2 * L + 1) * alpha L
def deletionPower (L : ℝ) : ℝ := 1 - (2 * L + 2) * alpha L
def negativePower (L : ℝ) : ℝ := 1 - (3 * L + 3) * alpha L

structure PowerGates (L : ℝ) : Prop where
  alpha_pos : 0 < alpha L
  delta_gt_alpha : alpha L < delta L
  epsilon_order : epsilonSparse L < epsilonRich L
  sparse_thinning_pos : 0 < epsilonSparse L
  rich_thinning : epsilonRich L < 3 / 8
  ell_alpha : ell L * alpha L = 2 * delta L
  rich_small : ell L * epsilonRich L < 1 / 1024
  rich_moment_pos : 0 < etaRich L
  sparse_moment_pos : 0 < etaSparse L
  moment_order : etaRich L < etaSparse L
  rich_budget_sublinear : richPower L < 1
  rich_descriptor_centers : 5 / 8 < richPower L
  rich_descriptor_sources : 1 - epsilonRich L < richPower L
  rich_cleanup : -3 / 8 + delta L - alpha L < 0
  rich_bad_targets : -3 / 8 + delta L < 0
  rich_variance_first : -1 + epsilonRich L + delta L - alpha L < 0
  rich_variance_endpoint : -2 + delta L + ell L * (epsilonRich L - alpha L) < 0
  rich_root_first : etaRich L + epsilonRich L - 1 / 4 - alpha L < 0
  rich_root_endpoint : ell L * (etaRich L + epsilonRich L) < 1
  sparse_root_first : etaSparse L + epsilonSparse L - 1 / 4 - alpha L < 0
  sparse_root_endpoint : L * (etaSparse L + epsilonSparse L) < 3 / 8
  sparse_variance : -1 + (2 * L - 1) * epsilonSparse L < 0
  sparse_collision : -1 + 2 * L * epsilonSparse L < 0
  sparse_cleanup : -3 / 8 + (L - 1) * epsilonSparse L < 0
  sparse_alias : -3 / 8 + L * epsilonSparse L < 0
  sparse_mask : -delta L + L * epsilonSparse L < 0
  sparse_external : -epsilonSparse L + (L - 1) * alpha L < 0
  sparse_entropy_gap : negativePower L - (1 - epsilonSparse L) = 3 * (L + 1) * alpha L
  sparse_descriptor_centers : 5 / 8 < negativePower L
  sparse_descriptor_sources : 1 - epsilonSparse L < negativePower L
  sparse_rate_order : negativePower L < deletionPower L
  sparse_positive_entropy : deletionPower L < positivePower L
  sparse_deletion_gap : positivePower L - deletionPower L = alpha L
  sparse_rates_sublinear : positivePower L < 1

theorem degree_power_gates {L : ℝ} (hL : 2 ≤ L) : PowerGates L := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ L = x + 2 :=
    ⟨L - 2, by linarith, by ring⟩
  constructor <;>
    simp only [richPower, positivePower, deletionPower, negativePower,
      etaRich, etaSparse, epsilonRich, epsilonSparse, delta, alpha, ell]
  all_goals
    first
    | apply sub_pos.mp
      field_simp
      ring_nf
      positivity
    | field_simp
      ring

theorem budget_power_gates (d : ℕ) : PowerGates (degree d : ℝ) :=
  degree_power_gates (by exact_mod_cast (degree_gates d).1)

end

end Green39BudgetPowers

end

section
open Finset (mul_sum range)
section
noncomputable section
open scoped BigOperators

namespace Green39Submission.Scalar

def normalizer (L d : ℕ) : ℝ := ((L + d).choose (d + 1) : ℝ)

def coefficientWeight (L d j : ℕ) : ℝ :=
  ((L + d - j).choose (d + 1) : ℝ) +
    (j : ℝ) * ((L + d - j).choose d : ℝ)

def newtonCoeff (L d j : ℕ) : ℝ :=
  if j ≤ L then (-1 : ℝ) ^ j * coefficientWeight L d j / normalizer L d else 0

def poissonShift (L d c : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (L - c + 1),
    newtonCoeff L d (c + i) * t ^ i / (i.factorial : ℝ)

theorem normalizer_pos {L d : ℕ} (hL : 0 < L) : 0 < normalizer L d := by
  unfold normalizer
  exact_mod_cast (Nat.choose_pos (show d + 1 ≤ L + d by omega))

theorem coefficientWeight_zero (L d : ℕ) :
    coefficientWeight L d 0 = normalizer L d := by
  simp [coefficientWeight, normalizer]

theorem coefficientWeight_nonneg (L d j : ℕ) : 0 ≤ coefficientWeight L d j := by
  unfold coefficientWeight
  positivity

theorem coefficientWeight_formula {L d j : ℕ} (hj : j ≤ L) :
    coefficientWeight L d j =
      (((L : ℝ) + (d : ℝ) * (j : ℝ)) * ((L + d - j).choose d : ℝ)) /
        ((d : ℝ) + 1) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsub : L + d - j - d = L - j := by omega
  have hchoose := Nat.choose_succ_right_eq (L + d - j) d
  rw [hsub] at hchoose
  have hchoose' :
      ((L + d - j).choose (d + 1) : ℝ) * ((d : ℝ) + 1) =
        ((L + d - j).choose d : ℝ) * ((L : ℝ) - (j : ℝ)) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hchoose
    push_cast at hcast
    rw [Nat.cast_sub hj] at hcast
    exact hcast
  apply (eq_div_iff hd).2
  unfold coefficientWeight
  nlinarith [hchoose']

theorem coefficientWeight_top (L d : ℕ) : coefficientWeight L d L = (L : ℝ) := by
  have hsub : L + d - L = d := by omega
  simp [coefficientWeight, hsub]

theorem coefficientWeight_reversed {L d j : ℕ} (hj : j ≤ L) :
    coefficientWeight L d j =
      (L : ℝ) * ((L + d - j).choose d : ℝ) -
        (d : ℝ) * ((L + d - j).choose (d + 1) : ℝ) := by
  have hchoose := Nat.choose_succ_right_eq (L + d - j) d
  rw [show L + d - j - d = L - j by omega] at hchoose
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hchoose
  push_cast at hcast
  rw [Nat.cast_sub hj] at hcast
  unfold coefficientWeight
  nlinarith [hcast]

theorem coefficientWeight_step {L d j : ℕ} (hj : j < L) :
    coefficientWeight L (d + 1) j = coefficientWeight L (d + 1) (j + 1) +
      (j : ℝ) * ((L + (d + 1) - (j + 1)).choose d : ℝ) := by
  have hsub : L + (d + 1) - j = (L + (d + 1) - (j + 1)) + 1 := by omega
  unfold coefficientWeight
  rw [hsub]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem coefficientWeight_succ_le {L d j : ℕ} (hj : j < L) :
    coefficientWeight L d (j + 1) ≤ coefficientWeight L d j := by
  cases d with
  | zero =>
      rw [coefficientWeight_formula (show j + 1 ≤ L by omega),
        coefficientWeight_formula (Nat.le_of_lt hj)]
      simp
  | succ d =>
      rw [coefficientWeight_step (d := d) hj]
      have h : 0 ≤ (j : ℝ) * ((L + (d + 1) - (j + 1)).choose d : ℝ) := by
        positivity
      linarith

theorem coefficientWeight_le_normalizer {L d j : ℕ} (hj : j ≤ L) :
    coefficientWeight L d j ≤ normalizer L d := by
  induction j with
  | zero => simp [coefficientWeight_zero]
  | succ j ih =>
      exact (coefficientWeight_succ_le (show j < L by omega)).trans
        (ih (show j ≤ L by omega))

theorem newtonCoeff_zero {L d : ℕ} (hL : 0 < L) : newtonCoeff L d 0 = 1 := by
  rw [newtonCoeff, if_pos (Nat.zero_le _), pow_zero, one_mul, coefficientWeight_zero]
  exact div_self (ne_of_gt (normalizer_pos hL))

theorem newtonCoeff_eq_zero_of_lt {L d j : ℕ} (hj : L < j) : newtonCoeff L d j = 0 := by
  simp [newtonCoeff, Nat.not_le.mpr hj]

theorem newtonCoeff_top (L d : ℕ) :
    newtonCoeff L d L = (-1 : ℝ) ^ L * (L : ℝ) / normalizer L d := by
  simp [newtonCoeff, coefficientWeight_top]

theorem abs_newtonCoeff_le_one {L d : ℕ} (hL : 0 < L) (j : ℕ) :
    |newtonCoeff L d j| ≤ 1 := by
  by_cases hj : j ≤ L
  · rw [newtonCoeff, if_pos hj, abs_div, abs_mul, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (coefficientWeight_nonneg L d j),
      abs_of_pos (normalizer_pos (d := d) hL)]
    apply (div_le_iff₀ (normalizer_pos (d := d) hL)).2
    simpa using coefficientWeight_le_normalizer (d := d) hj
  · simp [newtonCoeff, hj]

def coefficientSequence (d C : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => d + 1 - C
  | n + 2 =>
      ((((n : ℝ) + 2) + d - C) * coefficientSequence d C (n + 1) +
        C * coefficientSequence d C n) / ((n : ℝ) + 2)

theorem coefficientSequence_zero (d C : ℝ) : coefficientSequence d C 0 = 1 := rfl

theorem coefficientSequence_one (d C : ℝ) :
    coefficientSequence d C 1 = d + 1 - C := rfl

theorem coefficientSequence_recurrence (d C : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * coefficientSequence d C (n + 2) =
      (((n : ℝ) + 2) + d - C) * coefficientSequence d C (n + 1) +
        C * coefficientSequence d C n := by
  rw [coefficientSequence]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

theorem coefficientSequence_bounds {d C : ℝ} (hC : 0 ≤ C) (hCd : C ≤ d) (n : ℕ) :
    1 ≤ coefficientSequence d C n ∧
      coefficientSequence d C n ≤ coefficientSequence d C (n + 1) := by
  induction n with
  | zero =>
      simp only [Nat.zero_add, coefficientSequence_zero, coefficientSequence_one]
      constructor
      · rfl
      · linarith
  | succ n ih =>
      have hu : 1 ≤ coefficientSequence d C (n + 1) := ih.1.trans ih.2
      refine ⟨hu, ?_⟩
      change coefficientSequence d C (n + 1) ≤ coefficientSequence d C (n + 2)
      apply le_of_mul_le_mul_left (a := (n : ℝ) + 2) ?_ (by positivity)
      have hrec := coefficientSequence_recurrence d C n
      have hp : 0 ≤ (d - C) * coefficientSequence d C (n + 1) :=
        mul_nonneg (sub_nonneg.mpr hCd) (zero_le_one.trans hu)
      have hq : 0 ≤ C * coefficientSequence d C n :=
        mul_nonneg hC (zero_le_one.trans ih.1)
      nlinarith [hrec, hp, hq]

theorem coefficientSequence_sum_recurrence (d C : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * coefficientSequence d C (n + 1) =
      (d + 1) * (∑ i ∈ range (n + 1), coefficientSequence d C i) -
        C * coefficientSequence d C n := by
  induction n with
  | zero => simp [coefficientSequence]
  | succ n ih =>
      have hrec := coefficientSequence_recurrence d C n
      simp only [Nat.cast_succ]
      rw [Finset.sum_range_succ]
      nlinarith [ih, hrec]

theorem weighted_sum_margin_mul {L d C t u v s : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (htu : t ≤ L) (hvu : v ≤ u) (hu : 0 ≤ u)
    (hrec : t * u = (d + 1) * s - C * v) :
    (L - d * C) * u ≤ (d + 1) * (L * u - d * s) := by
  have hp : 0 ≤ d * (L - t) * u :=
    mul_nonneg (mul_nonneg hd (sub_nonneg.mpr htu)) hu
  have hq : 0 ≤ d * C * (u - v) :=
    mul_nonneg (mul_nonneg hd hC) (sub_nonneg.mpr hvu)
  have hrec' := congrArg (fun z : ℝ => d * z) hrec
  nlinarith [hp, hq, hrec']

theorem coefficientSequence_margin_lower {L d C : ℝ}
    (hC : 0 ≤ C) (hCd : C ≤ d) (hgap : d * C ≤ L)
    (n : ℕ) (hn : (n : ℝ) ≤ L) :
    (L - d * C) / (d + 1) ≤ L * coefficientSequence d C n -
      d * (∑ i ∈ range n, coefficientSequence d C i) := by
  have hd : 0 ≤ d := hC.trans hCd
  have hd1 : 0 < d + 1 := by linarith
  cases n with
  | zero =>
      simp only [coefficientSequence_zero, Finset.sum_range_zero, mul_one, mul_zero, sub_zero]
      apply (div_le_iff₀ hd1).2
      have hL : 0 ≤ L := (mul_nonneg hd hC).trans hgap
      nlinarith [mul_nonneg hd hL, mul_nonneg hd hC]
  | succ n =>
      have hb := coefficientSequence_bounds hC hCd n
      have hu : 1 ≤ coefficientSequence d C (n + 1) := hb.1.trans hb.2
      have ht : (n : ℝ) + 1 ≤ L := by exact_mod_cast hn
      have hrec := coefficientSequence_sum_recurrence d C n
      have hmargin := weighted_sum_margin_mul hd hC ht hb.2 (zero_le_one.trans hu) hrec
      have hunit : L - d * C ≤ (L - d * C) * coefficientSequence d C (n + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (sub_nonneg.mpr hu)]
      apply (div_le_iff₀ hd1).2
      nlinarith [hmargin, hunit]

def exponentialSeries (C : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (-C) ^ n / (n.factorial : ℝ)

def binomialSeries (d : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((d + n).choose d : ℝ)

def scalarSeries (d : ℕ) (C : ℝ) : PowerSeries ℝ :=
  exponentialSeries C * binomialSeries d

def companionSeries (d : ℕ) (C : ℝ) : PowerSeries ℝ :=
  exponentialSeries C * (PowerSeries.X * binomialSeries (d + 1))

theorem derivative_exponentialSeries (C : ℝ) :
    PowerSeries.derivative ℝ (exponentialSeries C) =
      PowerSeries.C (-C) * exponentialSeries C := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    exponentialSeries, PowerSeries.coeff_mk, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hn, hf]

theorem derivative_binomialSeries (d : ℕ) :
    PowerSeries.derivative ℝ (binomialSeries d) =
      PowerSeries.C ((d : ℝ) + 1) * binomialSeries (d + 1) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    binomialSeries, PowerSeries.coeff_mk]
  have hchoose := Nat.choose_succ_right_eq (d + n + 1) d
  rw [show d + n + 1 - d = n + 1 by omega] at hchoose
  have hcast := congrArg (fun m : ℕ => (m : ℝ)) hchoose
  push_cast at hcast
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, mul_comm] using hcast.symm

theorem binomialSeries_step (d : ℕ) :
    (1 - PowerSeries.X) * binomialSeries (d + 1) = binomialSeries d := by
  ext n
  cases n with
  | zero => simp [sub_mul, binomialSeries]
  | succ n =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        binomialSeries, PowerSeries.coeff_mk]
      have hpascal := congrArg (fun m : ℕ => (m : ℝ))
        (Nat.choose_succ_succ (d + n + 1) d)
      push_cast at hpascal
      have h₁ : d + 1 + (n + 1) = (d + n + 1) + 1 := by omega
      have h₂ : d + 1 + n = d + n + 1 := by omega
      have h₃ : d + (n + 1) = d + n + 1 := by omega
      rw [h₁, h₂, h₃]
      linarith

theorem scalarSeries_differential (d : ℕ) (C : ℝ) :
    (1 - PowerSeries.X) * PowerSeries.derivative ℝ (scalarSeries d C) =
      (PowerSeries.C ((d : ℝ) + 1 - C) +
        PowerSeries.C C * PowerSeries.X) * scalarSeries d C := by
  unfold scalarSeries
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_exponentialSeries, derivative_binomialSeries]
  simp only [map_sub, map_neg]
  linear_combination PowerSeries.C ((d:ℝ)+1) * exponentialSeries C * binomialSeries_step d

theorem scalarSeries_coeff_zero (d : ℕ) (C : ℝ) :
    PowerSeries.coeff 0 (scalarSeries d C) = 1 := by
  simp [scalarSeries, PowerSeries.coeff_mul, exponentialSeries, binomialSeries]

theorem scalarSeries_coeff_one (d : ℕ) (C : ℝ) :
    PowerSeries.coeff 1 (scalarSeries d C) = (d : ℝ) + 1 - C := by
  have h := congrArg (PowerSeries.coeff 0) (scalarSeries_differential d C)
  simpa only [sub_mul, one_mul, add_mul, mul_assoc, map_sub, map_add,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, Nat.cast_zero, zero_add, mul_one,
    sub_zero, mul_zero, add_zero, scalarSeries_coeff_zero] using h

theorem scalarSeries_coeff_recurrence (d : ℕ) (C : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * PowerSeries.coeff (n + 2) (scalarSeries d C) =
      (((n : ℝ) + 2) + (d : ℝ) - C) *
          PowerSeries.coeff (n + 1) (scalarSeries d C) +
        C * PowerSeries.coeff n (scalarSeries d C) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (scalarSeries_differential d C)
  simp only [sub_mul, one_mul, add_mul, mul_assoc, map_sub, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one] at h
  nlinarith [h]

theorem scalarSeries_coeff_eq_sequence (d : ℕ) (C : ℝ) (n : ℕ) :
    PowerSeries.coeff n (scalarSeries d C) = coefficientSequence (d : ℝ) C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [scalarSeries_coeff_zero, coefficientSequence_zero]
      | succ n =>
          cases n with
          | zero => simp [scalarSeries_coeff_one, coefficientSequence_one]
          | succ n =>
              have hi₀ := ih n (by omega)
              have hi₁ := ih (n + 1) (by omega)
              have hrec := scalarSeries_coeff_recurrence d C n
              rw [hi₀, hi₁] at hrec
              change PowerSeries.coeff (n + 2) (scalarSeries d C) = _
              rw [coefficientSequence]
              apply (eq_div_iff (show (n : ℝ) + 2 ≠ 0 by positivity)).2
              nlinarith [hrec]

theorem companionSeries_difference (d : ℕ) (C : ℝ) :
    (1 - PowerSeries.X) * companionSeries d C =
      PowerSeries.X * scalarSeries d C := by
  unfold companionSeries scalarSeries
  linear_combination PowerSeries.X * exponentialSeries C * binomialSeries_step d

theorem companionSeries_coeff_eq_sum (d : ℕ) (C : ℝ) (n : ℕ) :
    PowerSeries.coeff n (companionSeries d C) =
      ∑ i ∈ range n, PowerSeries.coeff i (scalarSeries d C) := by
  induction n with
  | zero => simp [companionSeries]
  | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n + 1)) (companionSeries_difference d C)
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at h
      rw [Finset.sum_range_succ, ← ih]
      linarith [h]

theorem scalarSeries_coeff_sum (d : ℕ) (C : ℝ) (n : ℕ) :
    PowerSeries.coeff n (scalarSeries d C) =
      ∑ i ∈ range (n + 1),
        ((-C) ^ i / (i.factorial : ℝ)) * ((d + (n - i)).choose d : ℝ) := by
  rw [scalarSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [exponentialSeries, binomialSeries, PowerSeries.coeff_mk]

theorem coeff_X_binomialSeries (d n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * binomialSeries (d + 1)) =
      ((d + n).choose (d + 1) : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
      simp only [PowerSeries.coeff_succ_X_mul, binomialSeries, PowerSeries.coeff_mk]
      congr 2
      omega

theorem companionSeries_coeff_sum (d : ℕ) (C : ℝ) (n : ℕ) :
    PowerSeries.coeff n (companionSeries d C) =
      ∑ i ∈ range (n + 1),
        ((-C) ^ i / (i.factorial : ℝ)) * ((d + (n - i)).choose (d + 1) : ℝ) := by
  rw [companionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [exponentialSeries, PowerSeries.coeff_mk, coeff_X_binomialSeries]

theorem scaled_newtonCoeff {L d c i : ℕ} (hL : 0 < L) (hi : c + i ≤ L) :
    ((-1 : ℝ) ^ c * normalizer L d) * newtonCoeff L d (c + i) =
      (-1 : ℝ) ^ i * coefficientWeight L d (c + i) := by
  have hs : (-1:ℝ)^c * (-1)^c = 1 := by rw [← mul_pow]; norm_num
  rw [newtonCoeff, if_pos hi, pow_add]
  have hB := (normalizer_pos (d:=d) hL).ne'
  field_simp [hB]
  linear_combination coefficientWeight L d (c+i) * hs

theorem poissonShift_series_identity {L d c : ℕ} (hL : 0 < L) (hc : c ≤ L) (C : ℝ) :
    (-1 : ℝ) ^ c * normalizer L d * poissonShift L d c C =
      (L : ℝ) * PowerSeries.coeff (L - c) (scalarSeries d C) -
        (d : ℝ) * PowerSeries.coeff (L - c) (companionSeries d C) := by
  rw [poissonShift, mul_sum, scalarSeries_coeff_sum, companionSeries_coeff_sum,
    mul_sum, mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hci : c+i ≤ L := by have := Finset.mem_range.mp hi; omega
  have h := scaled_newtonCoeff (d:=d) hL hci
  rw [coefficientWeight_reversed hci, show L+d-(c+i) = d+(L-c-i) by omega] at h
  rw [neg_pow]
  linear_combination C^i / i.factorial * h

theorem poissonShift_sequence_identity {L d c : ℕ} (hL : 0 < L) (hc : c ≤ L) (C : ℝ) :
    (-1 : ℝ) ^ c * normalizer L d * poissonShift L d c C =
      (L : ℝ) * coefficientSequence (d : ℝ) C (L - c) -
        (d : ℝ) * (∑ i ∈ range (L - c), coefficientSequence (d : ℝ) C i) := by
  rw [poissonShift_series_identity hL hc, companionSeries_coeff_eq_sum]
  simp_rw [scalarSeries_coeff_eq_sequence]

theorem poissonShift_signed_lower {L d c : ℕ} {C : ℝ}
    (hL : 0 < L) (hc : c ≤ L) (hC : 0 ≤ C) (hCd : C ≤ (d : ℝ))
    (hgap : (d : ℝ) * C ≤ (L : ℝ)) :
    ((L : ℝ) - (d : ℝ) * C) / (((d : ℝ) + 1) * normalizer L d) ≤
      (-1 : ℝ) ^ c * poissonShift L d c C := by
  rw [← div_div, div_le_iff₀ (normalizer_pos (d:=d) hL), mul_right_comm,
    poissonShift_sequence_identity hL hc]
  exact coefficientSequence_margin_lower hC hCd hgap _ (Nat.cast_le.mpr (Nat.sub_le L c))

def budgetMargin (L u : ℕ) : ℝ :=
  ((L : ℝ) - (u : ℝ) ^ 2) / (((u : ℝ) + 1) * normalizer L u)

theorem budgetMargin_pos {L u : ℕ} (h : u ^ 2 < L) : 0 < budgetMargin L u := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) h
  have h' : (u : ℝ) ^ 2 < L := by exact_mod_cast h
  exact div_pos (sub_pos.mpr h') (mul_pos (by positivity) (normalizer_pos hL))

theorem budgetMargin_le_signed {L u c : ℕ} {t : ℝ} (h : u ^ 2 < L)
    (hc : c ≤ L) (ht : 0 ≤ t) (htu : t ≤ (u : ℝ)) :
    budgetMargin L u ≤ (-1 : ℝ) ^ c * poissonShift L u c t := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) h
  have hs : (u : ℝ) ^ 2 ≤ L := by exact_mod_cast h.le
  have hut : (u : ℝ) * t ≤ (u : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left htu (Nat.cast_nonneg u)
  exact (div_le_div_of_nonneg_right (sub_le_sub_left hut _)
    (mul_nonneg (by positivity) (normalizer_pos hL).le)).trans
    (poissonShift_signed_lower hL hc ht htu (hut.trans hs))

abbrev budgetDegree (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 + 1

theorem budgetDegree_gap (d : ℕ) : (d + 1) ^ 2 < budgetDegree d := by
  unfold budgetDegree
  omega

theorem budget_signed_margin (d : ℕ) {c : ℕ} {t : ℝ} (hc : c ≤ budgetDegree d)
    (ht : 0 ≤ t) (htu : t ≤ ((d + 1 : ℕ) : ℝ)) :
    0 < budgetMargin (budgetDegree d) (d + 1) ∧
      budgetMargin (budgetDegree d) (d + 1) ≤
        (-1 : ℝ) ^ c * poissonShift (budgetDegree d) (d + 1) c t :=
  ⟨budgetMargin_pos (budgetDegree_gap d),
    budgetMargin_le_signed (budgetDegree_gap d) hc ht htu⟩

end Green39Submission.Scalar
end

end

end
section
open Finset (card_powersetCard mem_powersetCard mem_range mul_sum range sum_congr)
section
noncomputable section
open scoped BigOperators

namespace Green39Submission
universe u v

noncomputable def uniformProb {α : Type u} (sample : Finset α)
    (event : α → Prop) : ℝ := by
  classical
  exact ((sample.filter event).card : ℝ) / (sample.card : ℝ)

noncomputable def uniformMean {α : Type u} (sample : Finset α)
    (f : α → ℝ) : ℝ :=
  (∑ a ∈ sample, f a) / (sample.card : ℝ)

def exactSlice {α : Type u} (U : Finset α) (k : ℕ) : Finset (Finset α) :=
  U.powersetCard k

noncomputable def containmentSum {α : Type u} {ι : Type v} (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) (B : Finset α) : ℝ := by
  classical
  exact ∑ i ∈ I, if support i ⊆ B then weight i else 0

theorem sum_le_binomial_mass (m n : ℕ) (hm : m ≤ n+1) {f : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ range m, f i ≤ B * (n.choose i : ℝ)) :
    (∑ i ∈ range m, f i) ≤ B*2^n := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hB
  have total : (∑ i ∈ range (n+1), (n.choose i : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => Nat.cast_nonneg _)

theorem mem_exactSlice {α : Type u} {U A : Finset α} {k : ℕ} :
    A ∈ exactSlice U k ↔ A ⊆ U ∧ A.card = k := by
  exact mem_powersetCard

theorem card_exactSlice {α : Type u} (U : Finset α) (k : ℕ) :
    (exactSlice U k).card = U.card.choose k := by
  exact card_powersetCard k U

theorem card_exactSlice_filter_subset {α : Type u} [DecidableEq α]
    (U S : Finset α) (k : ℕ) (hSU : S ⊆ U) (hSk : S.card ≤ k) :
    ((exactSlice U k).filter (fun B => S ⊆ B)).card =
      (U.card - S.card).choose (k - S.card) := by
  exact Finset.card_filter_powersetCard_subset S U k hSU hSk

variable {α : Type u} {ι : Type v}

theorem uniformProb_eq_card_filter (sample : Finset α) (event : α → Prop)
    [DecidablePred event] :
    uniformProb sample event = ((sample.filter event).card : ℝ) / (sample.card : ℝ) := by
  unfold uniformProb
  congr

theorem uniformProb_false (sample : Finset α) :
    uniformProb sample (fun _ => False) = 0 := by
  classical
  simp [uniformProb]

theorem uniformProb_congr (sample : Finset α) (P Q : α → Prop)
    (h : ∀ a ∈ sample, P a ↔ Q a) :
    uniformProb sample P = uniformProb sample Q := by
  classical
  have hf : sample.filter P = sample.filter Q := Finset.filter_congr h
  simp only [uniformProb, hf]

theorem uniformMean_zero (sample : Finset α) :
    uniformMean sample (fun _ => 0) = 0 := by
  simp [uniformMean]

theorem uniformMean_const_mul (sample : Finset α) (c : ℝ) (f : α → ℝ) :
    uniformMean sample (fun a => c * f a) = c * uniformMean sample f := by
  unfold uniformMean
  rw [← mul_sum, mul_div_assoc]

theorem uniformProb_eq_uniformMean_indicator (sample : Finset α) (event : α → Prop)
    [DecidablePred event] :
    uniformProb sample event = uniformMean sample (fun a => if event a then 1 else 0) := by
  classical
  simp [uniformProb, uniformMean]
  congr

theorem uniformMean_sum (sample : Finset α) (I : Finset ι) (f : ι → α → ℝ) :
    uniformMean sample (fun a => ∑ i ∈ I, f i a) =
      ∑ i ∈ I, uniformMean sample (f i) := by
  simp only [uniformMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem uniformProb_exactSlice_contains [DecidableEq α]
    (U S : Finset α) (k : ℕ) (hSU : S ⊆ U) (hSk : S.card ≤ k) :
    uniformProb (exactSlice U k) (fun B => S ⊆ B) =
      (((U.card - S.card).choose (k - S.card) : ℕ) : ℝ) /
        (U.card.choose k : ℝ) := by
  classical
  rw [uniformProb_eq_card_filter]
  have hc := card_exactSlice_filter_subset U S k hSU hSk
  have hc' : ((exactSlice U k).filter (fun B => S ⊆ B)).card =
      (U.card - S.card).choose (k - S.card) := by
    convert hc using 1
  rw [hc', card_exactSlice]

end Green39Submission

namespace Green39Submission.DisjointSupport

universe u v

noncomputable def fallingRatio (N n j : ℕ) : ℝ :=
  (n.descFactorial j : ℝ) / (N.descFactorial j : ℝ)

theorem fallingRatio_zero (N n : ℕ) : fallingRatio N n 0 = 1 := by
  simp [fallingRatio]

theorem fallingRatio_nonneg (N n j : ℕ) : 0 ≤ fallingRatio N n j := by
  unfold fallingRatio
  positivity

theorem fallingRatio_eq_zero_of_lt {N n j : ℕ} (h : n < j) :
    fallingRatio N n j = 0 := by
  simp [fallingRatio, Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem fallingRatio_succ (N n j : ℕ) :
    fallingRatio N n (j + 1) =
      ((n - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) * fallingRatio N n j := by
  simp only [fallingRatio, Nat.descFactorial_succ, Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

theorem sub_ratio_le_ratio (N n s : ℕ) (hnN : n ≤ N) :
    ((n - s : ℕ) : ℝ) / ((N - s : ℕ) : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
  by_cases hsn : s ≤ n
  · by_cases hsN : s < N
    · have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le s).trans_lt hsN
      have hNs : (0 : ℝ) < (N - s : ℕ) := by
        exact_mod_cast Nat.sub_pos_of_lt hsN
      rw [div_le_div_iff₀ hNs hN]
      rw [Nat.cast_sub hsn, Nat.cast_sub hsN.le]
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      have hs : (0 : ℝ) ≤ s := by positivity
      nlinarith
    · have hEq : s = N := le_antisymm (hsn.trans hnN) (by omega)
      subst s
      simp only [Nat.sub_self, Nat.cast_zero, div_zero]
      positivity
  · have hns : n ≤ s := by omega
    simp only [Nat.sub_eq_zero_of_le hns, Nat.cast_zero, zero_div]
    positivity

theorem fallingRatio_eq_choose (N n j : ℕ) :
    fallingRatio N n j = (n.choose j : ℝ) / (N.choose j : ℝ) := by
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  simp only [fallingRatio, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_mul_left _ _ hj

theorem choose_containment_ratio (N n j : ℕ) (hnN : n ≤ N) (hjn : j ≤ n) :
    ((N - j).choose (n - j) : ℝ) / (N.choose n : ℝ) = fallingRatio N n j := by
  rw [fallingRatio_eq_choose]
  have hNn : (N.choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hnN).ne'
  have hNj : (N.choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hjn.trans hnN)).ne'
  apply (div_eq_div_iff hNn hNj).mpr
  have h : (N.choose n : ℝ) * (n.choose j : ℝ) =
      (N.choose j : ℝ) * ((N - j).choose (n - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := N) (k := n) hjn
  nlinarith

theorem exactSlice_containment_eq_fallingRatio {α : Type u}
    (U S : Finset α) (k : ℕ) (hSU : S ⊆ U) (hk : k ≤ U.card) :
    uniformProb (exactSlice U k) (fun B => S ⊆ B) = fallingRatio U.card k S.card := by
  classical
  by_cases hSk : S.card ≤ k
  · rw [uniformProb_exactSlice_contains U S k hSU hSk]
    exact choose_containment_ratio U.card k S.card hk hSk
  · have hzero : uniformProb (exactSlice U k) (fun B => S ⊆ B) =
        uniformProb (exactSlice U k) (fun _ => False) := by
      apply uniformProb_congr
      intro B hB
      constructor
      · intro hSB
        have hBcard : B.card = k := (mem_exactSlice.mp hB).2
        exact hSk (hBcard ▸ Finset.card_le_card hSB)
      · exact False.elim
    rw [hzero, uniformProb_false]
    exact (fallingRatio_eq_zero_of_lt (N := U.card) (by omega)).symm

theorem uniformMean_indicator_mul {α : Type u} (sample : Finset α)
    (event : α → Prop) [DecidablePred event] (c : ℝ) :
    uniformMean sample (fun a => if event a then c else 0) = c * uniformProb sample event := by
  classical
  have hf : (fun a => if event a then c else (0 : ℝ)) =
      (fun a => c * (if event a then 1 else 0)) := by
    funext a
    split_ifs <;> simp
  rw [hf, uniformMean_const_mul, ← uniformProb_eq_uniformMean_indicator]

theorem uniformMean_containmentSum {α : Type u} {ι : Type v}
    (sample : Finset (Finset α)) (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) :
    uniformMean sample (containmentSum I support weight) =
      ∑ i ∈ I, weight i * uniformProb sample (fun B => support i ⊆ B) := by
  classical
  unfold containmentSum
  rw [uniformMean_sum]
  apply sum_congr rfl
  intro i hi
  exact uniformMean_indicator_mul sample (fun B => support i ⊆ B) (weight i)

end Green39Submission.DisjointSupport

namespace Green39Submission.HypergeometricCalibration

open scoped BigOperators
open Green39Submission.DisjointSupport

universe u

theorem choose_inter_card_eq_containmentSum {α : Type u} [DecidableEq α]
    (B W : Finset α) (j : ℕ) :
    ((B ∩ W).card.choose j : ℝ) =
      containmentSum (W.powersetCard j) id (fun _ => 1) B := by
  classical
  have hf : (W.powersetCard j).filter (fun S => S ⊆ B) = (B ∩ W).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, mem_powersetCard, Finset.subset_inter_iff]
    tauto
  unfold containmentSum
  have hc := congrArg (fun S : Finset (Finset α) => (S.card : ℝ)) hf
  simpa only [id_eq, Finset.sum_boole, card_powersetCard] using hc.symm

theorem uniformMean_choose_inter_card {α : Type u} [DecidableEq α]
    (U W : Finset α) (n j : ℕ) (hWU : W ⊆ U) (hn : n ≤ U.card) :
    uniformMean (exactSlice U n) (fun B => ((B ∩ W).card.choose j : ℝ)) =
      (W.card.choose j : ℝ) * fallingRatio U.card n j := by
  classical
  have hf : (fun B : Finset α => ((B ∩ W).card.choose j : ℝ)) =
      containmentSum (W.powersetCard j) id (fun _ => 1) := by
    funext B
    exact choose_inter_card_eq_containmentSum B W j
  rw [hf, uniformMean_containmentSum]
  calc
    (∑ S ∈ W.powersetCard j,
        (1 : ℝ) * uniformProb (exactSlice U n) (fun B => id S ⊆ B)) =
        ∑ _S ∈ W.powersetCard j, fallingRatio U.card n j := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hSW, hcard⟩ := mem_powersetCard.mp hS
      simp only [one_mul, id_eq]
      rw [exactSlice_containment_eq_fallingRatio U S n (hSW.trans hWU) hn, hcard]
    _ = _ := by simp [card_powersetCard]

def scaledBinomialMoment (v n q : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  (θ⁻¹) ^ j * (q.choose j : ℝ) * fallingRatio v n j

def scaledParameter (v n q : ℕ) (θ : ℝ) : ℝ :=
  (n : ℝ) * (q : ℝ) / ((v : ℝ) * θ)

def scaledFactor (v n q : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  ((q - i : ℕ) : ℝ) * (((n - i : ℕ) : ℝ) / ((v - i : ℕ) : ℝ)) * θ⁻¹

theorem scaledBinomialMoment_nonneg (v n q j : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ scaledBinomialMoment v n q θ j := by
  unfold scaledBinomialMoment
  exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hθ) _) (Nat.cast_nonneg _))
    (fallingRatio_nonneg _ _ _)

theorem product_scaledFactor_eq (v n q : ℕ) (θ : ℝ) (j : ℕ) :
    (∏ i ∈ range j, scaledFactor v n q θ i) =
      (θ⁻¹) ^ j * (q.descFactorial j : ℝ) * fallingRatio v n j := by
  induction j with
  | zero => simp [DisjointSupport.fallingRatio_zero]
  | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul,
        fallingRatio_succ, pow_succ]
      unfold scaledFactor
      ring

theorem scaledBinomialMoment_eq_product (v n q : ℕ) (θ : ℝ) (j : ℕ) :
    scaledBinomialMoment v n q θ j =
      (∏ i ∈ range j, scaledFactor v n q θ i) / (j.factorial : ℝ) := by
  rw [product_scaledFactor_eq, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  unfold scaledBinomialMoment
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hj]

theorem scaledFactor_nonneg (v n q i : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ scaledFactor v n q θ i := by
  unfold scaledFactor
  positivity

theorem scaledParameter_nonneg (v n q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ scaledParameter v n q θ := by
  unfold scaledParameter
  positivity

theorem scaledFactor_le_parameter (v n q i : ℕ) {θ : ℝ}
    (hnv : n ≤ v) (hθ : 0 ≤ θ) :
    scaledFactor v n q θ i ≤ scaledParameter v n q θ := by
  have hq : ((q - i : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q i
  have hr := sub_ratio_le_ratio v n i hnv
  unfold scaledFactor
  calc
    ((q - i : ℕ) : ℝ) * (((n - i : ℕ) : ℝ) / ((v - i : ℕ) : ℝ)) * θ⁻¹ ≤
        (q : ℝ) * ((n : ℝ) / (v : ℝ)) * θ⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hq hr (by positivity) (Nat.cast_nonneg _))
        (inv_nonneg.mpr hθ)
    _ = _ := by simp only [scaledParameter, div_eq_mul_inv, mul_inv_rev]; ring

theorem scaledFactor_loss_le (v n q i : ℕ) {θ : ℝ}
    (hnv : n ≤ v) (hin : i < n) (hθ : 0 < θ) :
    scaledParameter v n q θ - scaledFactor v n q θ i ≤
      (i : ℝ) * ((n : ℝ) + (q : ℝ)) / ((v : ℝ) * θ) := by
  have hv : 0 < (v:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt (hin.trans_le hnv)
  have hvi : 0 < ((v-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (hin.trans_le hnv)
  have hn : ((n-i:ℕ):ℝ) = (n:ℝ)-i := Nat.cast_sub hin.le
  have hqi : (q:ℝ) ≤ ((q-i:ℕ):ℝ) + i := by exact_mod_cast (show q ≤ q-i+i by omega)
  have hnum : (n:ℝ)*q-i*((n:ℝ)+q) ≤ ((q-i:ℕ):ℝ)*((n-i:ℕ):ℝ) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ ((q-i:ℕ):ℝ) + i-q)
      (Nat.cast_nonneg (n-i) (α:=ℝ)), sq_nonneg (i:ℝ)]
  have hr := div_le_div_of_nonneg_left (Nat.cast_nonneg (n-i) (α:=ℝ)) hvi
    (Nat.cast_le.mpr (Nat.sub_le v i))
  have hlo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (q-i))) (inv_nonneg.mpr hθ.le)
  unfold scaledParameter scaledFactor
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/v)*θ⁻¹ + i*((n:ℝ)+q)/(v*θ) := by
      rw [show ((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/v)*θ⁻¹ =
        ((q-i:ℕ):ℝ)*((n-i:ℕ):ℝ)/(v*θ) by ring, ← add_div]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hv.le hθ.le)
      linarith
    _ ≤ _ := by linarith

theorem scaledFactor_loss_le_bounded (v n q i : ℕ) {θ K : ℝ}
    (hnv : n ≤ v) (hin : i < n) (hθ : 0 < θ)
    (hK : scaledParameter v n q θ ≤ K) :
    scaledParameter v n q θ - scaledFactor v n q θ i ≤
      (i : ℝ) * ((n : ℝ) / ((v : ℝ) * θ) + K / (n : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hin
  have hv : (0 : ℝ) < v := hn.trans_le (by exact_mod_cast hnv)
  have hparam : (q : ℝ) / ((v : ℝ) * θ) = scaledParameter v n q θ / (n : ℝ) := by
    unfold scaledParameter
    field_simp [hn.ne', hv.ne', hθ.ne']
  calc
    scaledParameter v n q θ - scaledFactor v n q θ i ≤
        (i : ℝ) * ((n : ℝ) + (q : ℝ)) / ((v : ℝ) * θ) :=
      scaledFactor_loss_le v n q i hnv hin hθ
    _ = (i : ℝ) * ((n : ℝ) / ((v : ℝ) * θ) +
        scaledParameter v n q θ / (n : ℝ)) := by rw [← hparam]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hK hn.le)) (Nat.cast_nonneg i)

private theorem abs_product_error (a b x y : ℝ) :
    |a*x - b*y| ≤ |a-b| * |x| + |b| * |x-y| := by
  calc
    _ = |(a-b)*x + b*(x-y)| := by congr 1; ring
    _ ≤ _ := by simpa only [abs_mul] using abs_add_le ((a-b)*x) (b*(x-y))

theorem pow_sub_product_bound (a : ℕ → ℝ) {t K E : ℝ}
    (ht : 0 ≤ t) (htK : t ≤ K) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (j : ℕ) (ha : ∀ i < j, 0 ≤ a i ∧ a i ≤ t ∧ t - a i ≤ E) :
    0 ≤ t ^ j - ∏ i ∈ range j, a i ∧
      t ^ j - ∏ i ∈ range j, a i ≤ (j : ℝ) * E * K ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ha' (i : ℕ) (hi : i < j) := ha i (hi.trans (Nat.lt_succ_self j))
    obtain ⟨hp, he⟩ := ih ha'
    obtain ⟨hj, hjt, hjE⟩ := ha j (Nat.lt_succ_self j)
    let P := ∏ i ∈ range j, a i
    have hP : 0 ≤ P := Finset.prod_nonneg fun i hi => (ha' i (mem_range.mp hi)).1
    have hPK : P ≤ K ^ j := (sub_nonneg.mp hp).trans (pow_le_pow_left₀ ht htK _)
    rw [pow_succ t, Finset.prod_range_succ, show t^j*t - P*a j =
      (t^j-P)*t + P*(t-a j) by ring]
    refine ⟨add_nonneg (mul_nonneg hp ht) (mul_nonneg hP (sub_nonneg.mpr hjt)), ?_⟩
    calc
      _ ≤ ((j:ℝ)*E*K^j)*K + K^j*E :=
        add_le_add (mul_le_mul he htK ht (by positivity))
          (mul_le_mul hPK hjE (sub_nonneg.mpr hjt) (by positivity))
      _ ≤ _ := by
        rw [pow_succ, Nat.cast_succ]
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hK) j) hE) (sub_nonneg.mpr hK)]

theorem scaledBinomialMoment_le_power (v n q j : ℕ) {θ : ℝ}
    (hnv : n ≤ v) (hθ : 0 ≤ θ) :
    scaledBinomialMoment v n q θ j ≤
      scaledParameter v n q θ ^ j / (j.factorial : ℝ) := by
  rw [scaledBinomialMoment_eq_product]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa using Finset.prod_le_prod (s := range j)
    (fun i _ => scaledFactor_nonneg v n q i hθ)
    (fun i _ => scaledFactor_le_parameter v n q i hnv hθ)

theorem scaledBinomialMoment_le_uniform (v n q L j : ℕ) {θ K : ℝ}
    (hnv : n ≤ v) (hθ : 0 ≤ θ) (hK : 1 ≤ K)
    (htK : scaledParameter v n q θ ≤ K) (hj : j ≤ L) :
    scaledBinomialMoment v n q θ j ≤ K ^ L := by
  have ht := scaledParameter_nonneg v n q hθ
  refine (scaledBinomialMoment_le_power v n q j hnv hθ).trans ?_
  exact (div_le_self (pow_nonneg ht j) (by exact_mod_cast Nat.factorial_pos j)).trans
    ((pow_le_pow_left₀ ht htK j).trans (pow_le_pow_right₀ hK hj))

theorem scaledBinomialMoment_error_le (v n q L j : ℕ) {θ K : ℝ}
    (hn : 0 < n) (hLn : L ≤ n) (hnv : n ≤ v) (_hqv : q ≤ v)
    (hθ : 0 < θ) (hK : 1 ≤ K) (htK : scaledParameter v n q θ ≤ K) (hj : j ≤ L) :
    |scaledBinomialMoment v n q θ j -
        scaledParameter v n q θ ^ j / (j.factorial : ℝ)| ≤
      (L : ℝ) ^ 2 * K ^ L * ((n : ℝ) / ((v : ℝ) * θ) + K / (n : ℝ)) := by
  let B := (n:ℝ)/((v:ℝ)*θ) + K/n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh := pow_sub_product_bound (scaledFactor v n q θ)
    (scaledParameter_nonneg v n q hθ.le) htK hK (mul_nonneg (Nat.cast_nonneg L) hB) j <| by
      intro i hi
      refine ⟨scaledFactor_nonneg _ _ _ _ hθ.le, scaledFactor_le_parameter _ _ _ _ hnv hθ.le, ?_⟩
      exact (scaledFactor_loss_le_bounded v n q i hnv (by omega) hθ htK).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ L by omega)) hB)
  rw [scaledBinomialMoment_eq_product, abs_sub_comm, ← sub_div,
    abs_of_nonneg (div_nonneg hh.1 (Nat.cast_nonneg _))]
  refine (div_le_self hh.1 (by exact_mod_cast Nat.factorial_pos j)).trans (hh.2.trans ?_)
  calc
    _ ≤ (L:ℝ) * (L * B) * K ^ L := by gcongr
    _ = _ := by dsimp [B]; ring

theorem calibration_scale_le (v n k : ℕ) {θ K : ℝ}
    (hk : 0 < k) (hkn : (k : ℝ) ≤ 2 * (n : ℝ)) (hnk : n ≤ k)
    (hkv : (k : ℝ) ^ 2 ≤ 2 * (v : ℝ)) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) :
    (n : ℝ) / ((v : ℝ) * θ) + K / (n : ℝ) ≤
      2 * (K + 1) / ((k : ℝ) * θ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by linarith
  have hv' : (0:ℝ) < v := by nlinarith [sq_pos_of_pos hk']
  have hn : (n:ℝ)*k ≤ 2*v := by
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk : (n:ℝ) ≤ k) hk'.le]
  have ht : (k:ℝ)*θ ≤ 2*n := (mul_le_of_le_one_right hk'.le hθ1).trans hkn
  have h₁ : (n:ℝ)/(v*θ) ≤ 2/(k*θ) := by
    apply (div_le_div_iff₀ (mul_pos hv' hθ) (mul_pos hk' hθ)).2
    nlinarith [mul_le_mul_of_nonneg_right hn hθ.le]
  have h₂ : K/n ≤ (2*K)/(k*θ) := by
    apply (div_le_div_iff₀ hn' (mul_pos hk' hθ)).2
    nlinarith [mul_le_mul_of_nonneg_left ht hK]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def momentErrorConstant (L : ℕ) (K : ℝ) : ℝ :=
  2 * (L : ℝ) ^ 2 * K ^ L * (K + 1)

theorem momentErrorConstant_nonneg (L : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ momentErrorConstant L K := by
  unfold momentErrorConstant
  positivity

theorem scaledBinomialMoment_error_le_inv_scale (v n q k L j : ℕ) {θ K : ℝ}
    (hk : 0 < k) (hkn : (k : ℝ) ≤ 2 * (n : ℝ)) (hnk : n ≤ k)
    (hkv : (k : ℝ) ^ 2 ≤ 2 * (v : ℝ)) (hLn : L ≤ n) (hnv : n ≤ v) (hqv : q ≤ v)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K)
    (htK : scaledParameter v n q θ ≤ K) (hj : j ≤ L) :
    |scaledBinomialMoment v n q θ j -
        scaledParameter v n q θ ^ j / (j.factorial : ℝ)| ≤
      momentErrorConstant L K / ((k : ℝ) * θ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  refine (scaledBinomialMoment_error_le v n q L j hn hLn hnv hqv hθ hK htK hj).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (calibration_scale_le v n k hk hkn hnk hkv hθ hθ1 (zero_le_one.trans hK))
    (by positivity : 0 ≤ (L:ℝ)^2*K^L)).trans_eq (by unfold momentErrorConstant; ring)

def scaledShiftedCoeff (a : ℕ → ℝ) (θ : ℝ) (c j : ℕ) : ℝ :=
  ∑ r ∈ range (c + 1), a (j + r) * θ ^ (c - r) * (c.choose r : ℝ)

def priorInterpolationMean (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (c v n q : ℕ) : ℝ :=
  if c ≤ L then
    ∑ j ∈ range (L - c + 1),
      (∑ r ∈ range (c + 1),
        a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)) *
      (q.choose j : ℝ) * fallingRatio v n j
  else 0

theorem scale_shifted_coefficient (a : ℕ → ℝ) {θ : ℝ} (hθ : θ ≠ 0) (c j : ℕ) :
    θ ^ (c + j) * (∑ r ∈ range (c + 1),
        a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)) =
      scaledShiftedCoeff a θ c j := by
  rw [scaledShiftedCoeff, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrc : r ≤ c := by have := mem_range.mp hr; omega
  have hp : θ ^ (c + j) * (θ⁻¹) ^ (j + r) = θ ^ (c - r) := by
    rw [show c + j = (c - r) + (j + r) by omega, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hθ), mul_one]
  calc
    θ ^ (c + j) * (a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)) =
        (θ ^ (c + j) * (θ⁻¹) ^ (j + r)) * (a (j + r) * (c.choose r : ℝ)) := by ring
    _ = _ := by rw [hp]; ring

theorem scaledShiftedCoeff_split (a : ℕ → ℝ) (θ : ℝ) (c j : ℕ) :
    scaledShiftedCoeff a θ c j = a (c + j) +
      ∑ r ∈ range c, a (j + r) * θ ^ (c - r) * (c.choose r : ℝ) := by
  rw [scaledShiftedCoeff, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  rw [Nat.add_comm j c]
  ring

theorem scaledShiftedCoeff_error_le (a : ℕ → ℝ) {θ : ℝ}
    (ha : ∀ m, |a m| ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (c j : ℕ) :
    |scaledShiftedCoeff a θ c j - a (c + j)| ≤ (2 : ℝ) ^ c * θ := by
  rw [scaledShiftedCoeff_split, add_sub_cancel_left, mul_comm (2 ^ c : ℝ)]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_binomial_mass c c (Nat.le_succ c) hθ ?_)
  intro r hr
  have hp : θ ^ (c-r) ≤ θ := by
    simpa using pow_le_pow_of_le_one hθ hθ1 (Nat.sub_pos_of_lt (mem_range.mp hr))
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hθ, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right (ha _) (pow_nonneg hθ _)).trans (by simpa using hp)

theorem scaledShiftedCoeff_error_le_uniform (a : ℕ → ℝ) {θ : ℝ}
    (ha : ∀ m, |a m| ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (L c j : ℕ) (hc : c ≤ L) :
    |scaledShiftedCoeff a θ c j - a (c + j)| ≤ (2 : ℝ) ^ L * θ := by
  apply (scaledShiftedCoeff_error_le a ha hθ hθ1 c j).trans
  gcongr
  norm_num

theorem uniformMean_factorial_polynomial {α : Type u} [DecidableEq α]
    (U W : Finset α) (n m : ℕ) (b : ℕ → ℝ) (hWU : W ⊆ U) (hn : n ≤ U.card) :
    uniformMean (exactSlice U n)
        (fun B => ∑ j ∈ range m, b j * ((B ∩ W).card.choose j : ℝ)) =
      ∑ j ∈ range m, b j * (W.card.choose j : ℝ) * fallingRatio U.card n j := by
  rw [uniformMean_sum]
  apply sum_congr rfl
  intro j _
  rw [uniformMean_const_mul, uniformMean_choose_inter_card U W n j hWU hn]
  ring

theorem uniformMean_explicit_interpolation {α : Type u} [DecidableEq α]
    (U W : Finset α) (n L c : ℕ) (a : ℕ → ℝ) (θ : ℝ)
    (hWU : W ⊆ U) (hn : n ≤ U.card) :
    uniformMean (exactSlice U n) (fun B => if c ≤ L then
        ∑ j ∈ range (L - c + 1),
          (∑ r ∈ range (c + 1),
            a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)) *
          ((B ∩ W).card.choose j : ℝ)
        else 0) = priorInterpolationMean a L θ c U.card n W.card := by
  by_cases hc : c ≤ L
  · simp only [hc, ↓reduceIte, priorInterpolationMean]
    exact uniformMean_factorial_polynomial U W n (L - c + 1)
      (fun j => ∑ r ∈ range (c + 1),
        a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)) hWU hn
  · simp [hc, priorInterpolationMean, uniformMean_zero]

theorem scale_priorInterpolationMean (a : ℕ → ℝ) (L c v n q : ℕ)
    {θ : ℝ} (hθ : θ ≠ 0) (hc : c ≤ L) :
    θ ^ c * priorInterpolationMean a L θ c v n q =
      ∑ j ∈ range (L - c + 1),
        scaledShiftedCoeff a θ c j * scaledBinomialMoment v n q θ j := by
  rw [priorInterpolationMean, if_pos hc, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← scale_shifted_coefficient a hθ c j]
  simp only [scaledBinomialMoment, pow_add θ c j, inv_pow]
  field_simp [pow_ne_zero j hθ]

def calibrationErrorConstant (L : ℕ) (K : ℝ) : ℝ :=
  ((L : ℝ) + 1) * ((2 : ℝ) ^ L * K ^ L + momentErrorConstant L K)

theorem calibrationErrorConstant_pos (L : ℕ) {K : ℝ} (hK : 0 < K) :
    0 < calibrationErrorConstant L K := by
  unfold calibrationErrorConstant
  exact mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (mul_pos (pow_pos (by norm_num) _) (pow_pos hK _))
      (momentErrorConstant_nonneg L hK.le))

theorem priorInterpolationMean_calibration_error
    (a : ℕ → ℝ) (L c v n q k : ℕ) {θ K : ℝ}
    (ha : ∀ m, |a m| ≤ 1) (hc : c ≤ L)
    (hk : 0 < k) (hkn : (k : ℝ) ≤ 2 * (n : ℝ)) (hnk : n ≤ k)
    (hkv : (k : ℝ) ^ 2 ≤ 2 * (v : ℝ)) (hLn : L ≤ n) (hnv : n ≤ v) (hqv : q ≤ v)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K) (htK : scaledParameter v n q θ ≤ K) :
    |θ ^ c * priorInterpolationMean a L θ c v n q -
        ∑ j ∈ range (L - c + 1),
          a (c + j) * scaledParameter v n q θ ^ j / (j.factorial : ℝ)| ≤
      calibrationErrorConstant L K * (θ + 1 / ((k : ℝ) * θ)) := by
  let D := momentErrorConstant L K
  let z := (k:ℝ)*θ
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) hθ.le
  have hD : 0 ≤ D := momentErrorConstant_nonneg L (zero_le_one.trans hK)
  let E := (2:ℝ)^L * θ * K^L + D/z
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [scale_priorInterpolationMean a L c v n q hθ.ne' hc, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have bound (j : ℕ) (hj : j ∈ range (L-c+1)) :
      |scaledShiftedCoeff a θ c j * scaledBinomialMoment v n q θ j -
        a (c+j) * scaledParameter v n q θ ^ j / j.factorial| ≤ E := by
    have hjL : j ≤ L := by have := mem_range.mp hj; omega
    rw [mul_div_assoc]
    refine (abs_product_error ..).trans ?_
    rw [abs_of_nonneg (scaledBinomialMoment_nonneg v n q j hθ.le)]
    have hb := scaledShiftedCoeff_error_le_uniform a ha hθ.le hθ1 L c j hc
    have hm := scaledBinomialMoment_le_uniform v n q L j hnv hθ.le hK htK hjL
    have he := scaledBinomialMoment_error_le_inv_scale v n q k L j
      hk hkn hnk hkv hLn hnv hqv hθ hθ1 hK htK hjL
    exact add_le_add (mul_le_mul hb hm (scaledBinomialMoment_nonneg v n q j hθ.le) (by positivity))
      ((mul_le_mul (ha _) he (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  calc
    _ ≤ ((L-c+1:ℕ):ℝ) * E := by simpa [nsmul_eq_mul] using
                                    (range (L-c+1)).sum_le_card_nsmul _ E bound
    _ ≤ ((L:ℝ)+1) * E :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le L c) 1) hE
    _ ≤ _ := by
      rw [calibrationErrorConstant, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [E]
      change 2^L*θ*K^L + D/z ≤ (2^L*K^L + D)*(θ+1/z)
      nlinarith [mul_nonneg hD hθ.le, div_nonneg (by positivity : 0 ≤ (2:ℝ)^L*K^L) hz,
        show (2:ℝ)^L*K^L/z = 2^L*K^L*(1/z) by ring,
        show D/z = D*(1/z) by ring]

end Green39Submission.HypergeometricCalibration
end

end

end
section
noncomputable section
open scoped BigOperators

namespace Green39Submission.ProtectedScores

noncomputable def shiftedCoeff (a : ℕ → ℝ) (θ : ℝ) (c j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (c + 1),
    a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)

noncomputable def shiftedInterpolation (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (c n : ℕ) : ℝ :=
  if c ≤ L then
    ∑ j ∈ Finset.range (L - c + 1), shiftedCoeff a θ c j * (n.choose j : ℝ)
  else 0

end Green39Submission.ProtectedScores

namespace Green39Submission.HypergeometricCalibration
open Scalar ProtectedScores

structure SliceBounds (k L v n : ℕ) (θ : ℝ) : Prop where
  k_pos : 0 < k
  half_le : (k : ℝ) ≤ 2 * (n : ℝ)
  n_le_k : n ≤ k
  square_le : (k : ℝ) ^ 2 ≤ 2 * (v : ℝ)
  degree_le : L ≤ n
  n_le_v : n ≤ v
  theta_pos : 0 < θ
  theta_le : θ ≤ 1

def budgetTolerance (d : ℕ) : ℝ :=
  budgetMargin (budgetDegree d) (d + 1) /
    (2 * calibrationErrorConstant (budgetDegree d) (d + 1 : ℕ))

theorem budgetTolerance_pos (d : ℕ) : 0 < budgetTolerance d :=
  div_pos (budgetMargin_pos (budgetDegree_gap d))
    (mul_pos (by norm_num) (calibrationErrorConstant_pos _ (by positivity)))

theorem budget_prior_error {d c v n q k : ℕ} {θ : ℝ}
    (h : SliceBounds k (budgetDegree d) v n θ) (hc : c ≤ budgetDegree d) (hq : q ≤ v)
    (ht : scaledParameter v n q θ ≤ (d + 1 : ℕ)) :
    |θ ^ c * priorInterpolationMean (newtonCoeff (budgetDegree d) (d + 1))
        (budgetDegree d) θ c v n q -
      poissonShift (budgetDegree d) (d + 1) c (scaledParameter v n q θ)| ≤
      calibrationErrorConstant (budgetDegree d) (d + 1 : ℕ) * (θ + 1 / ((k : ℝ) * θ)) := by
  have hL : 0 < budgetDegree d := lt_of_le_of_lt (Nat.zero_le _) (budgetDegree_gap d)
  exact priorInterpolationMean_calibration_error _ _ c v n q k
    (abs_newtonCoeff_le_one hL) hc h.k_pos h.half_le h.n_le_k h.square_le
    h.degree_le h.n_le_v hq h.theta_pos h.theta_le (by exact_mod_cast Nat.le_add_left 1 d) ht

theorem budget_prior_signed_lower {d c v n q k : ℕ} {θ : ℝ}
    (h : SliceBounds k (budgetDegree d) v n θ) (hc : c ≤ budgetDegree d) (hq : q ≤ v)
    (ht : scaledParameter v n q θ ≤ (d + 1 : ℕ))
    (hsmall : θ + 1 / ((k : ℝ) * θ) ≤ budgetTolerance d) :
    budgetMargin (budgetDegree d) (d + 1) / 2 ≤
      (-1 : ℝ) ^ c * (θ ^ c * priorInterpolationMean
        (newtonCoeff (budgetDegree d) (d + 1)) (budgetDegree d) θ c v n q) := by
  let D := calibrationErrorConstant (budgetDegree d) (d + 1 : ℕ)
  let β := budgetMargin (budgetDegree d) (d + 1)
  have hD : 0 < D := calibrationErrorConstant_pos _ (by positivity)
  change θ + 1 / ((k : ℝ) * θ) ≤ β / (2 * D) at hsmall
  have hpay := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hD)).mp hsmall
  have herr : D * (θ + 1 / ((k : ℝ) * θ)) ≤ β / 2 := by linarith
  have habs := (budget_prior_error h hc hq ht).trans herr
  let I := priorInterpolationMean (newtonCoeff (budgetDegree d) (d + 1))
    (budgetDegree d) θ c v n q
  let F := poissonShift (budgetDegree d) (d + 1) c (scaledParameter v n q θ)
  have hs : |(-1 : ℝ) ^ c * (θ ^ c * I) - (-1 : ℝ) ^ c * F| ≤ β / 2 := by
    simpa only [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using habs
  have hm : β ≤ (-1 : ℝ) ^ c * F :=
    (budget_signed_margin d hc (scaledParameter_nonneg _ _ _ h.theta_pos.le) ht).2
  change β / 2 ≤ (-1 : ℝ) ^ c * (θ ^ c * I)
  linarith [(abs_le.mp hs).1]

theorem uniformMean_shiftedInterpolation {α : Type*} [DecidableEq α] (U W : Finset α)
    (n L c : ℕ) (a : ℕ → ℝ) (θ : ℝ) (hW : W ⊆ U) (hn : n ≤ U.card) :
    uniformMean (exactSlice U n) (fun B => shiftedInterpolation a L θ c (W ∩ B).card) =
      priorInterpolationMean a L θ c U.card n W.card := by
  simpa only [shiftedInterpolation, shiftedCoeff, Finset.inter_comm W] using
    uniformMean_explicit_interpolation U W n L c a θ hW hn

theorem budget_exact_slice_signed_lower {α : Type*} [DecidableEq α] {U W : Finset α}
    {d c n k : ℕ} {θ : ℝ} (h : SliceBounds k (budgetDegree d) U.card n θ)
    (hW : W ⊆ U) (hc : c ≤ budgetDegree d)
    (ht : scaledParameter U.card n W.card θ ≤ (d + 1 : ℕ))
    (hsmall : θ + 1 / ((k : ℝ) * θ) ≤ budgetTolerance d) :
    budgetMargin (budgetDegree d) (d + 1) / 2 ≤
      (-1 : ℝ) ^ c * (θ ^ c * uniformMean (exactSlice U n) (fun B =>
        shiftedInterpolation (newtonCoeff (budgetDegree d) (d + 1))
          (budgetDegree d) θ c (W ∩ B).card)) := by
  rw [uniformMean_shiftedInterpolation _ _ _ _ _ _ _ hW h.n_le_v]
  exact budget_prior_signed_lower h hc (Finset.card_le_card hW) ht hsmall

end Green39Submission.HypergeometricCalibration
end

end

section
noncomputable section
open Filter Topology
open scoped Pointwise

namespace Green39Submission
universe v

abbrev SourceDescriptor (G : Type*) := Finset G × Finset G × Finset G × Finset G

def representationCount {G : Type v} [AddCommGroup G] [DecidableEq G]
    (A T : Finset G) (x : G) : ℕ :=
  (T.filter (fun t => x - t ∈ A)).card

end Green39Submission

namespace Green39Submission.DescriptorPrior

universe u
variable {V : Type u} [DecidableEq V]

def freeUniverse (ambient P forbidden : Finset V) : Finset V :=
  ambient \ (P ∪ forbidden)

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

def sourceForbidden (d : SourceDescriptor G) : Finset G :=
  d.2.2.2 - d.1

def sourceFreeUniverse (d : SourceDescriptor G) : Finset G :=
  freeUniverse Finset.univ d.2.2.1 (sourceForbidden d)

def sourcePrior (k : ℕ) (d : SourceDescriptor G) :
    Finset (Finset G) :=
  exactSlice (sourceFreeUniverse d) (k - d.2.2.1.card)

def sourceForcedSet (d : SourceDescriptor G) : Finset G :=
  d.2.2.1 \ d.2.1

def sourceForcedCount (d : SourceDescriptor G) (x : G) : ℕ :=
  representationCount (sourceForcedSet d) d.2.2.2 x

end Green39Submission.DescriptorPrior

namespace Green39Submission.SourceCanonicalMask
open DescriptorPrior
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

def rowInputs (d : SourceDescriptor G) (x : G) : Finset G :=
  (d.2.2.2.image (fun t => x - t)) ∩ sourceFreeUniverse d

theorem rowInputs_subset_free (d : SourceDescriptor G)
    (x : G) : rowInputs d x ⊆ sourceFreeUniverse d := Finset.inter_subset_right

end Green39Submission.SourceCanonicalMask

namespace Green39Submission.Parameters
def H (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (5 / 8 : ℝ)⌋₊

end Green39Submission.Parameters

namespace Green39Submission.Asymptotics
open Parameters

theorem nat_rpow_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ a) atTop atTop :=
  (_root_.tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

theorem nat_rpow_tendsto_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ a) atTop (𝓝 0) := by
  simpa only [neg_neg, Function.comp_def] using
    (_root_.tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem nat_sqrt_tendsto_atTop : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b * b)] with p hp
  exact Nat.le_sqrt.mpr hp

theorem k_mul_rpow_neg_tendsto_atTop {ε : ℝ} (hε : ε < 1) :
    Tendsto (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ (-ε)) atTop atTop := by
  apply (nat_rpow_tendsto_atTop (sub_pos.mpr hε)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [Real.rpow_sub hk0, Real.rpow_one, Real.rpow_neg hk0.le]
  ring

theorem calibrationError_tendsto_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (-ε) +
      1 / ((k : ℝ) * (k : ℝ) ^ (-ε))) atTop (𝓝 0) := by
  have hi : Tendsto (fun k : ℕ => 1 / ((k : ℝ) * (k : ℝ) ^ (-ε))) atTop (𝓝 0) := by
    apply (k_mul_rpow_neg_tendsto_atTop hε1).inv_tendsto_atTop.congr
    intro k
    simp only [Pi.inv_apply, one_div]
  simpa only [add_zero] using (nat_rpow_tendsto_zero (neg_lt_zero.mpr hε0)).add hi

theorem H_equivalent :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (H k : ℝ))
      (fun k : ℕ => (k : ℝ) ^ (5 / 8 : ℝ)) :=
  _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
    (nat_rpow_tendsto_atTop (by norm_num : (0 : ℝ) < 5 / 8))

theorem rpow_ratio_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ a / (k : ℝ) ^ b) atTop (𝓝 0) := by
  apply (nat_rpow_tendsto_zero (sub_neg.mpr hab)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact Real.rpow_sub (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)) a b

end Green39Submission.Asymptotics

namespace Green39Submission.DescriptorAsymptotics
open Parameters Green39Submission.Asymptotics DescriptorPrior HypergeometricCalibration

def sourceScale (ε : ℝ) (k : ℕ) : ℝ := (k : ℝ) * (k : ℝ) ^ (-ε)

def protectedCap (ε C : ℝ) (k : ℕ) : ℝ :=
  30 * (H k : ℝ) + 5 * C * sourceScale ε k

def removedCap (ε C : ℝ) (k : ℕ) : ℝ :=
  protectedCap ε C k + C * sourceScale ε k * (H k : ℝ)

def protectedFraction (ε C : ℝ) (k : ℕ) : ℝ := protectedCap ε C k / (k : ℝ)
def removedFraction (ε C : ℝ) (k : ℕ) : ℝ := removedCap ε C k / (k : ℝ) ^ (2 : ℕ)

theorem sourceScale_nonneg (ε : ℝ) (k : ℕ) : 0 ≤ sourceScale ε k := by
  unfold sourceScale
  positivity

theorem sourceScale_pos (ε : ℝ) {k : ℕ} (hk : 0 < k) : 0 < sourceScale ε k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact mul_pos hk0 (Real.rpow_pos_of_pos hk0 _)

theorem sourceScale_tendsto_atTop {ε : ℝ} (hε : ε < 1) :
    Tendsto (sourceScale ε) atTop atTop :=
  k_mul_rpow_neg_tendsto_atTop hε

theorem H_div_rpow_tendsto_zero {b : ℝ} (hb : (5 / 8 : ℝ) < b) :
    Tendsto (fun k : ℕ => (H k : ℝ) / (k : ℝ) ^ b) atTop (𝓝 0) := by
  have he : _root_.Asymptotics.IsEquivalent atTop
      (fun k : ℕ => (H k : ℝ) / (k : ℝ) ^ b)
      (fun k : ℕ => (k : ℝ) ^ (5 / 8 : ℝ) / (k : ℝ) ^ b) :=
    H_equivalent.div _root_.Asymptotics.IsEquivalent.refl
  exact he.symm.tendsto_nhds (rpow_ratio_tendsto_zero hb)

theorem H_div_k_tendsto_zero :
    Tendsto (fun k : ℕ => (H k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using H_div_rpow_tendsto_zero (by norm_num : (5 / 8 : ℝ) < 1)

theorem removedCap_nonneg {ε C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ removedCap ε C k := by
  unfold removedCap protectedCap
  have hs := sourceScale_nonneg ε k
  positivity

theorem protectedFraction_tendsto_zero {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Tendsto (protectedFraction ε C) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ =>
      30 * ((H k : ℝ) / (k : ℝ)) + (5 * C) * (k : ℝ) ^ (-ε)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (H_div_k_tendsto_zero.const_mul 30).add
        ((nat_rpow_tendsto_zero (neg_lt_zero.mpr hε)).const_mul (5 * C))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
  dsimp [protectedFraction, protectedCap, sourceScale]
  field_simp [hk0]

theorem removedFraction_tendsto_zero {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Tendsto (removedFraction ε C) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := by
    apply (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.congr
    intro k
    rfl
  have htheta := nat_rpow_tendsto_zero (neg_lt_zero.mpr hε)
  have hh : Tendsto (fun k : ℕ => protectedFraction ε C k * (k : ℝ)⁻¹ +
      C * (((H k : ℝ) / (k : ℝ)) * (k : ℝ) ^ (-ε))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      ((protectedFraction_tendsto_zero hε C).mul hinv).add
        ((H_div_k_tendsto_zero.mul htheta).const_mul C)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
  dsimp [protectedFraction, removedFraction, removedCap, sourceScale]
  field_simp [hk0]

universe u

variable {G : Type u}

structure SizeCaps (ε C : ℝ) (k : ℕ)
    (d : SourceDescriptor G) : Prop where
  centers : d.1.card ≤ H k
  exceptional : d.2.1.card ≤ 30 * H k
  protection : d.2.2.1.card ≤ 30 * H k + 5 * d.2.2.2.card
  sources : (d.2.2.2.card : ℝ) ≤ C * sourceScale ε k

theorem SizeCaps.of_actual_protection {ε C : ℝ} {k : ℕ}
    {d : SourceDescriptor G}
    (hD : d.1.card ≤ H k) (hE : d.2.1.card ≤ 30 * H k)
    (hP : d.2.2.1.card ≤ d.2.1.card + 5 * d.2.2.2.card)
    (hS : (d.2.2.2.card : ℝ) ≤ C * sourceScale ε k) : SizeCaps ε C k d :=
  ⟨hD, hE, hP.trans (Nat.add_le_add_right hE _), hS⟩

def remainderSize (k : ℕ) (d : SourceDescriptor G) : ℕ :=
  k - d.2.2.1.card

theorem remainderSize_le (k : ℕ) (d : SourceDescriptor G) :
    remainderSize k d ≤ k := Nat.sub_le _ _

theorem SizeCaps.protected_card_le {ε C : ℝ} {k : ℕ}
    {d : SourceDescriptor G} (h : SizeCaps ε C k d) :
    (d.2.2.1.card : ℝ) ≤ protectedCap ε C k := by
  have hp : (d.2.2.1.card : ℝ) ≤ 30 * (H k : ℝ) + 5 * (d.2.2.2.card : ℝ) := by
    exact_mod_cast h.protection
  have hs := h.sources
  dsimp [protectedCap]
  linarith

variable [AddCommGroup G] [DecidableEq G]

theorem SizeCaps.removed_card_le {ε C : ℝ} {k : ℕ}
    {d : SourceDescriptor G} (h : SizeCaps ε C k d) :
    ((d.2.2.1 ∪ sourceForbidden d).card : ℝ) ≤ removedCap ε C k := by
  have hf : (sourceForbidden d).card ≤ d.2.2.2.card * d.1.card := Finset.card_sub_le
  have hu := (Finset.card_union_le d.2.2.1 (sourceForbidden d)).trans (Nat.add_le_add_left hf _)
  have hc : (d.1.card:ℝ) ≤ H k := by exact_mod_cast h.centers
  refine (Nat.cast_le.mpr hu : ((d.2.2.1 ∪ sourceForbidden d).card:ℝ) ≤ _).trans ?_
  push_cast
  exact add_le_add h.protected_card_le (mul_le_mul h.sources hc
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.sources))

variable [Fintype G]

def freeSize (d : SourceDescriptor G) : ℕ :=
  (sourceFreeUniverse d).card

def priorDensity (k : ℕ) (d : SourceDescriptor G) : ℝ :=
  (remainderSize k d : ℝ) / (freeSize d : ℝ)

theorem translated_free_card_bounds
    (d : SourceDescriptor G) (x : G) :
    ((d.2.2.2.image (fun t => x - t)) ∩ sourceFreeUniverse d).card ≤ d.2.2.2.card ∧
    ((d.2.2.2.image (fun t => x - t)) ∩ sourceFreeUniverse d).card ≤ freeSize d := by
  constructor
  · exact (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
  · exact Finset.card_le_card Finset.inter_subset_right

theorem freeSize_add_removed (d : SourceDescriptor G) :
    freeSize d + (d.2.2.1 ∪ sourceForbidden d).card = Fintype.card G := by
  simpa only [freeSize, sourceFreeUniverse, freeUniverse, Finset.card_univ] using
    Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (d.2.2.1 ∪ sourceForbidden d))

theorem freeSize_le_card (d : SourceDescriptor G) :
    freeSize d ≤ Fintype.card G := by
  have h := freeSize_add_removed d
  omega

theorem freeSize_lower {ε C : ℝ} {k : ℕ}
    {d : SourceDescriptor G}
    (hC : 0 ≤ C) (hk : 0 < k) (hkp : k ^ 2 ≤ Fintype.card G)
    (h : SizeCaps ε C k d) :
    (1 - removedFraction ε C k) * (Fintype.card G : ℝ) ≤ (freeSize d : ℝ) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hp : (k:ℝ)^2 ≤ Fintype.card G := by exact_mod_cast hkp
  have hfrac := div_le_div_of_nonneg_left (removedCap_nonneg (ε:=ε) hC k) (sq_pos_of_pos hk0) hp
  have hcap := (div_le_iff₀ ((sq_pos_of_pos hk0).trans_le hp)).mp hfrac
  change _ ≤ removedFraction ε C k * _ at hcap
  have hsum := congrArg (Nat.cast (R:=ℝ)) (freeSize_add_removed d)
  push_cast at hsum
  linarith [h.removed_card_le]

structure PriorSizeBounds (k : ℕ)
    (d : SourceDescriptor G) : Prop where
  parameter_two : 2 ≤ k
  protected_le : d.2.2.1.card ≤ k
  remainder_half : (k : ℝ) / 2 ≤ (remainderSize k d : ℝ)
  remainder_le : remainderSize k d ≤ k
  free_half : (Fintype.card G : ℝ) / 2 ≤ (freeSize d : ℝ)
  square_le_twice_free : (k : ℝ) ^ (2 : ℕ) ≤ 2 * (freeSize d : ℝ)
  free_le : freeSize d ≤ Fintype.card G
  remainder_le_free : remainderSize k d ≤ freeSize d
  remainder_pos : 0 < remainderSize k d
  free_pos : 0 < freeSize d
  density_pos : 0 < priorDensity k d
  density_le : priorDensity k d ≤ 2 / (k : ℝ)

theorem priorSizeBounds_of_small_errors {ε C : ℝ} {k : ℕ}
    {d : SourceDescriptor G}
    (hC : 0 ≤ C) (hk : 2 ≤ k) (hkp : k ^ 2 ≤ Fintype.card G)
    (h : SizeCaps ε C k d)
    (hPsmall : protectedFraction ε C k ≤ 1 / 2)
    (hRsmall : removedFraction ε C k ≤ 1 / 2) : PriorSizeBounds k d := by
  have hkpos : 0 < k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ^ (2 : ℕ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hkp
  have hp0 : (0 : ℝ) < Fintype.card G := (sq_pos_of_pos hk0).trans_le hkp'
  have hPcap : protectedCap ε C k ≤ (k : ℝ) / 2 := by
    have hh := (div_le_iff₀ hk0).mp hPsmall
    linarith
  have hPr : (d.2.2.1.card : ℝ) ≤ (k : ℝ) / 2 := h.protected_card_le.trans hPcap
  have hPk : d.2.2.1.card ≤ k := by exact_mod_cast (hPr.trans (by linarith : (k : ℝ) / 2 ≤ k))
  have hn : (remainderSize k d : ℝ) = (k : ℝ) - (d.2.2.1.card : ℝ) := Nat.cast_sub hPk
  have hnhalf : (k : ℝ) / 2 ≤ (remainderSize k d : ℝ) := by linarith
  have hvhalf : (Fintype.card G : ℝ) / 2 ≤ (freeSize d : ℝ) := by
    have hlow := freeSize_lower hC hkpos hkp h
    nlinarith
  have hn0 : (0 : ℝ) < remainderSize k d := (div_pos hk0 (by norm_num)).trans_le hnhalf
  have hv0 : (0 : ℝ) < freeSize d := (div_pos hp0 (by norm_num)).trans_le hvhalf
  have hnk : (remainderSize k d : ℝ) ≤ k := by exact_mod_cast remainderSize_le k d
  have hnv : remainderSize k d ≤ freeSize d := by
    have : (remainderSize k d : ℝ) ≤ freeSize d := by nlinarith
    exact_mod_cast this
  have hrho : priorDensity k d ≤ 2 / (k : ℝ) := by
    have hvk : (k : ℝ) ^ (2 : ℕ) / 2 ≤ (freeSize d : ℝ) := by linarith
    calc
      priorDensity k d ≤ (k : ℝ) / (freeSize d : ℝ) :=
        div_le_div_of_nonneg_right hnk hv0.le
      _ ≤ (k : ℝ) / ((k : ℝ) ^ (2 : ℕ) / 2) :=
        div_le_div_of_nonneg_left hk0.le (div_pos (sq_pos_of_pos hk0) (by norm_num)) hvk
      _ = 2 / (k : ℝ) := by field_simp [hk0.ne']
  exact ⟨hk, hPk, hnhalf, remainderSize_le k d, hvhalf, by linarith, freeSize_le_card d, hnv,
    by exact_mod_cast hn0, by exact_mod_cast hv0, div_pos hn0 hv0, hrho⟩

theorem eventually_uniform_prior_size_bounds {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ d : SourceDescriptor G,
      k ^ 2 ≤ Fintype.card G → SizeCaps ε C k d → PriorSizeBounds k d := by
  have hp := (tendsto_order.1 (protectedFraction_tendsto_zero hε C)).2 (1 / 2) (by norm_num)
  have hr := (tendsto_order.1 (removedFraction_tendsto_zero hε C)).2 (1 / 2) (by norm_num)
  filter_upwards [hp, hr, eventually_ge_atTop (2 : ℕ)] with k hpk hrk hk
  intro G _ _ _ d hkp hd
  exact priorSizeBounds_of_small_errors hC hk hkp hd hpk.le hrk.le

theorem source_theta_pos_le_one {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hk : 1 ≤ k) :
    0 < (k : ℝ) ^ (-ε) ∧ (k : ℝ) ^ (-ε) ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  refine ⟨Real.rpow_pos_of_pos hk0 _, ?_⟩
  have hh := Real.rpow_le_rpow_of_exponent_le hk1 (neg_nonpos.mpr hε)
  simpa only [Real.rpow_zero] using hh

def budgetSourceUpper (d : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  let m := (d : ℝ) * sourceScale ε k
  m + m ^ (3 / 4 : ℝ)

def budgetNormalizedUpper (d : ℕ) (ε C : ℝ) (k : ℕ) : ℝ :=
  (budgetSourceUpper d ε k / sourceScale ε k) / (1 - removedFraction ε C k)

theorem budgetNormalizedUpper_tendsto (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (C : ℝ) : Tendsto (budgetNormalizedUpper d ε C) atTop (𝓝 (d : ℝ)) := by
  have hw : Tendsto (fun k => (d : ℝ) ^ (3 / 4 : ℝ) * (sourceScale ε k) ^ (-(1 / 4) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (sourceScale_tendsto_atTop hε1)).const_mul ((d : ℝ) ^ (3 / 4 : ℝ))
  have hnum : Tendsto (fun k => budgetSourceUpper d ε k / sourceScale ε k)
      atTop (𝓝 (d : ℝ)) := by
    have hh := (tendsto_const_nhds (x := (d : ℝ))).add hw
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hs := sourceScale_pos ε (by omega : 0 < k)
    rw [show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
    simp only [budgetSourceUpper, Real.mul_rpow (Nat.cast_nonneg d) hs.le]
    field_simp [hs.ne']
  have hden : Tendsto (fun k => 1 - removedFraction ε C k) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (removedFraction_tendsto_zero hε C)
  have h : Tendsto (fun k => budgetNormalizedUpper d ε C k) atTop (𝓝 ((d : ℝ) / 1)) :=
    (hnum.div hden one_ne_zero).congr (fun _ => rfl)
  simpa only [div_one] using h

theorem budget_scaledParameter_le_upper {G : Type u} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {d k q : ℕ} {ε C : ℝ} {desc : SourceDescriptor G}
    (hC : 0 ≤ C) (hk : 0 < k) (hkp : k ^ 2 ≤ Fintype.card G)
    (caps : SizeCaps ε C k desc) (hw : (desc.2.2.2.card : ℝ) ≤ budgetSourceUpper d ε k)
    (hr : removedFraction ε C k < 1) (hq : q ≤ desc.2.2.2.card) :
    scaledParameter (freeSize desc) (remainderSize k desc) q ((k : ℝ) ^ (-ε)) ≤
      budgetNormalizedUpper d ε C k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hθ := Real.rpow_pos_of_pos hk0 (-ε)
  have hs := sourceScale_pos ε hk
  have hden := sub_pos.mpr hr
  have hkp' : (k : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) := by exact_mod_cast hkp
  have hv : (k : ℝ) ^ 2 * (1 - removedFraction ε C k) ≤ (freeSize desc : ℝ) := by
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left hkp' hden.le).trans (freeSize_lower hC hk hkp caps)
  have hv0 := (mul_pos (sq_pos_of_pos hk0) hden).trans_le hv
  have hq' : (q : ℝ) ≤ budgetSourceUpper d ε k :=
    (show (q : ℝ) ≤ desc.2.2.2.card by exact_mod_cast hq).trans hw
  have hn : (remainderSize k desc : ℝ) ≤ k := by exact_mod_cast remainderSize_le k desc
  have hnq := mul_le_mul hn hq' (Nat.cast_nonneg _) hk0.le
  unfold scaledParameter budgetNormalizedUpper
  rw [div_div, div_le_div_iff₀ (mul_pos hv0 hθ) (mul_pos hs hden)]
  calc
    _ ≤ ((k : ℝ) * budgetSourceUpper d ε k) *
        (sourceScale ε k * (1 - removedFraction ε C k)) :=
      mul_le_mul_of_nonneg_right hnq (mul_nonneg hs.le hden.le)
    _ = budgetSourceUpper d ε k * (((k : ℝ) ^ 2 * (1 - removedFraction ε C k)) *
        (k : ℝ) ^ (-ε)) := by unfold sourceScale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hθ.le)
      ((Nat.cast_nonneg _).trans hq')

end Green39Submission.DescriptorAsymptotics
end

end

section
noncomputable section
open scoped BigOperators fwdDiff

namespace Green39Submission.Scalar

def integerValue (L d r : ℕ) : ℝ :=
  (1 - (r : ℝ)) * Ring.choose ((L : ℝ) + (d : ℝ) - (r : ℝ)) (L - 1) /
    normalizer L d

theorem newtonCoeff_top_neg {L d : ℕ} (hL : Odd L) : newtonCoeff L d L < 0 := by
  have hLpos : 0 < L := hL.pos
  have hLpos' : (0 : ℝ) < L := by exact_mod_cast hLpos
  rw [newtonCoeff_top, hL.neg_one_pow]
  simp only [neg_one_mul]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hLpos') (normalizer_pos hLpos)

theorem choose_nat_sub_nonneg {a r n : ℕ} (hn : Even n) :
    0 ≤ Ring.choose ((a : ℝ) - (r : ℝ)) n := by
  by_cases hr : r ≤ a
  · rw [← Nat.cast_sub hr, Ring.choose_natCast]
    positivity
  · have har : a < r := Nat.lt_of_not_ge hr
    have hs : 0 < r - a := Nat.sub_pos_of_lt har
    have hx : (a : ℝ) - (r : ℝ) = -((r - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_lt har)]
      ring
    have hn' : Even (n : ℤ) := by
      obtain ⟨m, hm⟩ := hn
      refine ⟨(m : ℤ), ?_⟩
      exact_mod_cast hm
    rw [hx, Ring.choose_neg, Int.negOnePow_even _ hn', one_smul]
    have hu : ((r - a : ℕ) : ℝ) + (n : ℝ) - 1 = ((r - a + n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ r - a + n by omega)]
      push_cast
      ring
    rw [hu, Ring.choose_natCast]
    positivity

theorem integerValue_zero {L d : ℕ} (hL : 0 < L) : integerValue L d 0 = 1 := by
  unfold integerValue
  simp only [Nat.cast_zero, sub_zero, one_mul]
  rw [← Nat.cast_add, Ring.choose_natCast]
  have hs : (L + d).choose (L - 1) = (L + d).choose (d + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hs]
  exact div_self (ne_of_gt (normalizer_pos (d := d) hL))

theorem integerValue_nonpos {L d r : ℕ} (hL : Odd L) (hr : 1 ≤ r) :
    integerValue L d r ≤ 0 := by
  have heven : Even (L - 1) := by
    obtain ⟨m, hm⟩ := hL
    refine ⟨m, ?_⟩
    omega
  have hc : 0 ≤ Ring.choose ((L : ℝ) + (d : ℝ) - (r : ℝ)) (L - 1) := by
    simpa only [Nat.cast_add] using
      (choose_nat_sub_nonneg (a := L + d) (r := r) heven)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold integerValue
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr') hc)
    (le_of_lt (normalizer_pos (d := d) hL.pos))

theorem fwdDiff_descending_choose (a : ℝ) (n : ℕ) :
    Δ_[(1 : ℕ)] (fun r : ℕ => Ring.choose (a - (r : ℝ)) (n + 1)) =
      (-1 : ℝ) • (fun r : ℕ => Ring.choose (a - 1 - (r : ℝ)) n) := by
  funext r
  simp only [fwdDiff, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hx : a - ((r : ℝ) + 1) = a - 1 - (r : ℝ) := by ring
  have hy : a - 1 - (r : ℝ) + 1 = a - (r : ℝ) := by ring
  rw [hx]
  have hp := Ring.choose_succ_succ (a - 1 - (r : ℝ)) n
  rw [hy] at hp
  linarith

theorem fwdDiff_iter_descending_choose (a : ℝ) (j n : ℕ) :
    (fwdDiff (1 : ℕ))^[j] (fun r : ℕ => Ring.choose (a - (r : ℝ)) (j + n)) =
      (-1 : ℝ) ^ j • (fun r : ℕ => Ring.choose (a - (j : ℝ) - (r : ℝ)) n) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
      have hindex : (j + 1) + n = (j + n) + 1 := by omega
      rw [hindex, Function.iterate_succ_apply, fwdDiff_descending_choose,
        fwdDiff_iter_const_smul, ih]
      funext r
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_succ, pow_succ]
      have harg : a - 1 - (j : ℝ) - (r : ℝ) =
          a - ((j : ℝ) + 1) - (r : ℝ) := by ring
      rw [harg]
      ring

theorem fwdDiff_iter_descending_choose_eq_zero (a : ℝ) {n j : ℕ} (hj : n < j) :
    (fwdDiff (1 : ℕ))^[j] (fun r : ℕ => Ring.choose (a - (r : ℝ)) n) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have hn : (fwdDiff (1 : ℕ))^[n] (fun r : ℕ => Ring.choose (a - (r : ℝ)) n) =
      fun _ => (-1 : ℝ) ^ n := by
    funext r
    simpa only [Nat.add_zero, Ring.choose_zero_right, Pi.smul_apply, smul_eq_mul,
      mul_one] using congrFun (fwdDiff_iter_descending_choose a n 0) r
  rw [show n + k + 1 = (k + 1) + n by omega, Function.iterate_add_apply, hn,
    Function.iterate_succ_apply, fwdDiff_const]
  funext r
  simp [fwdDiff_iter_eq_sum_shift]

theorem fwdDiff_iter_base_at_zero {L : ℕ} (hL : 0 < L) (d j : ℕ) :
    (fwdDiff (1 : ℕ))^[j]
        (fun r : ℕ => Ring.choose ((L : ℝ) + (d : ℝ) - (r : ℝ)) (L - 1)) 0 =
      (-1 : ℝ) ^ j * ((L + d - j).choose (d + 1) : ℝ) := by
  by_cases hj : j < L
  · have hi : j + (L - 1 - j) = L - 1 := by omega
    have hh := congrFun
      (fwdDiff_iter_descending_choose ((L : ℝ) + (d : ℝ)) j (L - 1 - j)) 0
    simp only [hi, Nat.cast_zero, sub_zero, Pi.smul_apply, smul_eq_mul] at hh
    rw [hh]
    have hja : j ≤ L + d := by omega
    rw [← Nat.cast_add, ← Nat.cast_sub hja, Ring.choose_natCast]
    congr 2
    exact Nat.choose_symm_of_eq_add (by omega)
  · have hz := fwdDiff_iter_descending_choose_eq_zero
      ((L : ℝ) + (d : ℝ)) (n := L - 1) (j := j) (by omega)
    rw [hz, Pi.zero_apply, Nat.choose_eq_zero_of_lt (show L + d - j < d + 1 by omega),
      Nat.cast_zero, mul_zero]

theorem fwdDiff_iter_succ_nat (f : ℕ → ℝ) (j r : ℕ) :
    (fwdDiff (1 : ℕ))^[j + 1] f r =
      (fwdDiff (1 : ℕ))^[j] f (r + 1) - (fwdDiff (1 : ℕ))^[j] f r := by
  rw [Function.iterate_succ_apply']
  rfl

theorem fwdDiff_iter_linear_mul (f : ℕ → ℝ) (j r : ℕ) :
    (fwdDiff (1 : ℕ))^[j + 1] (fun s : ℕ => (1 - (s : ℝ)) * f s) r =
      (-(r : ℝ) - (j : ℝ)) * (fwdDiff (1 : ℕ))^[j + 1] f r -
        ((j : ℝ) + 1) * (fwdDiff (1 : ℕ))^[j] f r := by
  induction j generalizing r with
  | zero =>
      rw [fwdDiff_iter_succ_nat, fwdDiff_iter_succ_nat]
      simp only [Function.iterate_zero_apply,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring
  | succ j ih =>
      rw [fwdDiff_iter_succ_nat, ih, ih, fwdDiff_iter_succ_nat f (j + 1) r]
      simp only [fwdDiff_iter_succ_nat f j (r + 1), fwdDiff_iter_succ_nat f j r]
      push_cast
      ring

theorem fwdDiff_iter_integerValue_at_zero {L : ℕ} (hL : 0 < L) (d j : ℕ) :
    (fwdDiff (1 : ℕ))^[j] (integerValue L d) 0 = newtonCoeff L d j := by
  cases j with
  | zero => simp [integerValue_zero hL, newtonCoeff_zero hL]
  | succ j =>
      have hf : integerValue L d = (normalizer L d)⁻¹ •
          (fun r : ℕ => (1 - (r : ℝ)) *
            Ring.choose ((L : ℝ) + (d : ℝ) - (r : ℝ)) (L - 1)) := by
        funext r
        simp only [integerValue, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [hf, fwdDiff_iter_const_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [fwdDiff_iter_linear_mul, fwdDiff_iter_base_at_zero hL,
        fwdDiff_iter_base_at_zero hL]
      by_cases hj : j + 1 ≤ L
      · have hsub : L + d - j = L + d - (j + 1) + 1 := by omega
        rw [newtonCoeff, if_pos hj, coefficientWeight, hsub, Nat.choose_succ_succ]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero,
          zero_sub, pow_succ, div_eq_mul_inv]
        ring
      · have hz₁ : (L + d - (j + 1)).choose (d + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have hz₀ : (L + d - j).choose (d + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [newtonCoeff, hj, hz₁, hz₀]

theorem integerValue_eq_newton_sum {L : ℕ} (hL : 0 < L) (d r : ℕ) :
    integerValue L d r =
      ∑ j ∈ Finset.range (L + 1), newtonCoeff L d j * (r.choose j : ℝ) := by
  have h := shift_eq_sum_fwdDiff_iter (1:ℕ) (integerValue L d) r 0
  simp only [nsmul_eq_mul, mul_one, zero_add, Nat.cast_id] at h
  rw [h]
  simp_rw [fwdDiff_iter_integerValue_at_zero hL, mul_comm (r.choose _ : ℝ)]
  rcases le_total r L with hr | hLr
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
    intro j _ hj
    exact mul_eq_zero_of_right _ (by simp [Nat.choose_eq_zero_of_lt (show r < j by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj)])
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hLr))
    intro j _ hj
    simp [newtonCoeff_eq_zero_of_lt (show L < j by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj)]

theorem budget_newton_minorizes (d r : ℕ) :
    ∑ j ∈ Finset.range (budgetDegree d + 1),
        newtonCoeff (budgetDegree d) (d + 1) j * (r.choose j : ℝ) ≤
      if r = 0 then 1 else 0 := by
  have ho : Odd (budgetDegree d) := ⟨(d+1)^2, rfl⟩
  rw [← integerValue_eq_newton_sum ho.pos]
  split_ifs with hr
  · simp [hr, integerValue_zero ho.pos]
  · exact integerValue_nonpos ho (by omega)

end Green39Submission.Scalar
end

end

section
noncomputable section
open scoped BigOperators
namespace Green39Submission.ProtectedScores

noncomputable def shiftedCoefficientMass (a : ℕ → ℝ) (c j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (c + 1), |a (j + r) * (c.choose r : ℝ)|

theorem abs_shiftedCoeff_le_fixed_amplitude (a : ℕ → ℝ) (L : ℕ) {θ A : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A)
    (ha : ∀ i, i ≤ L → |a i| ≤ A) (c j : ℕ) (hcj : c + j ≤ L) :
    |shiftedCoeff a θ c j| ≤ (A * (2 : ℝ) ^ L) * (θ⁻¹) ^ (c + j) := by
  have hi := (one_le_inv₀ hθ).mpr hθ1
  unfold shiftedCoeff
  refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_binomial_mass (c+1) c le_rfl
    (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr hθ.le) (c+j))) ?_).trans ?_)
  · intro r hr
    have hr' := Finset.mem_range_succ_iff.mp hr
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr hθ.le), Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ (by omega))
      (pow_le_pow_right₀ hi (by omega)) (by positivity) hA) (Nat.cast_nonneg _)
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (show c ≤ L by omega)) hA)
      (by positivity)

end Green39Submission.ProtectedScores

namespace Green39Submission.ConditionalMean
open ProtectedScores HypergeometricCalibration

def absolutePriorMean (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (c v n q : ℕ) : ℝ :=
  if c ≤ L then
    ∑ j ∈ Finset.range (L - c + 1),
      |ProtectedScores.shiftedCoeff a θ c j| * (q.choose j : ℝ) *
        DisjointSupport.fallingRatio v n j
  else 0

def absoluteRowConstant (L : ℕ) (K : ℝ) : ℝ :=
  ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ L * K ^ L

theorem absoluteRowConstant_nonneg (L : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ absoluteRowConstant L K := by
  unfold absoluteRowConstant
  positivity

theorem absolutePriorMean_le (a : ℕ → ℝ) (L c v n q : ℕ) {θ K : ℝ}
    (ha : ∀ j : ℕ, |a j| ≤ 1) (hnv : n ≤ v)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K)
    (htK : scaledParameter v n q θ ≤ K) :
    absolutePriorMean a L θ c v n q ≤
      absoluteRowConstant L K * (if c ≤ L then (θ⁻¹) ^ c else 0) := by
  by_cases hc : c ≤ L
  · rw [absolutePriorMean, if_pos hc, if_pos hc]
    let B := (2:ℝ)^L * (θ⁻¹)^c
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have term (j : ℕ) (hj : j ∈ Finset.range (L-c+1)) :
        |shiftedCoeff a θ c j| * (q.choose j : ℝ) * DisjointSupport.fallingRatio v n j ≤ B*K^L := by
      have hj' := Finset.mem_range_succ_iff.mp hj
      have ha' := abs_shiftedCoeff_le_fixed_amplitude a L hθ hθ1 zero_le_one (fun i _ => ha i)
        c j (by omega)
      rw [one_mul] at ha'
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (q.choose j)))
        (DisjointSupport.fallingRatio_nonneg v n j)
      refine hm.trans ?_
      calc
        _ = B * scaledBinomialMoment v n q θ j := by unfold B scaledBinomialMoment; rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (scaledBinomialMoment_le_uniform v n q L j hnv hθ.le hK htK (by omega)) hB
    calc
      _ ≤ ((L-c+1:ℕ):ℝ) * (B*K^L) := by simpa [nsmul_eq_mul] using
                                         (Finset.range (L-c+1)).sum_le_card_nsmul _ _ term
      _ ≤ ((L+1:ℕ):ℝ) * (B*K^L) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      _ = _ := by unfold B absoluteRowConstant; ring
  · simp [absolutePriorMean, hc]

end Green39Submission.ConditionalMean
end

end

section
noncomputable section
open Filter Topology
namespace Green39Submission.HypergeometricCalibration
open Scalar ProtectedScores DescriptorPrior SourceCanonicalMask DescriptorAsymptotics
open Green39Submission.Asymptotics

universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

structure BudgetPriorConditions (d k : ℕ) (θ : ℝ)
    (desc : SourceDescriptor G) : Prop where
  slice : SliceBounds k (budgetDegree d) (freeSize desc) (remainderSize k desc) θ
  parameter : ∀ x : G, scaledParameter (freeSize desc) (remainderSize k desc)
    (rowInputs desc x).card θ ≤ (d + 1 : ℕ)
  small : θ + 1 / ((k : ℝ) * θ) ≤ budgetTolerance d

def interpolationRowMean (d k c : ℕ) (θ : ℝ)
    (desc : SourceDescriptor G) (x : G) : ℝ :=
  uniformMean (sourcePrior k desc) (fun B =>
    shiftedInterpolation (newtonCoeff (budgetDegree d) (d + 1))
      (budgetDegree d) θ c (rowInputs desc x ∩ B).card)

theorem interpolationRowMean_eq_zero {d k c : ℕ} {θ : ℝ}
    (desc : SourceDescriptor G) (x : G) (hc : budgetDegree d < c) :
    interpolationRowMean d k c θ desc x = 0 := by
  simp [interpolationRowMean, shiftedInterpolation, Nat.not_le.mpr hc, uniformMean_zero]

theorem BudgetPriorConditions.signed_row {d k c : ℕ} {θ : ℝ}
    {desc : SourceDescriptor G}
    (h : BudgetPriorConditions d k θ desc) (x : G) (hc : c ≤ budgetDegree d) :
    budgetMargin (budgetDegree d) (d + 1) / 2 ≤
      (-1 : ℝ) ^ c * (θ ^ c * interpolationRowMean d k c θ desc x) :=
  budget_exact_slice_signed_lower h.slice (rowInputs_subset_free desc x) hc (h.parameter x) h.small

theorem BudgetPriorConditions.zero_row {d k : ℕ} {θ : ℝ}
    {desc : SourceDescriptor G}
    (h : BudgetPriorConditions d k θ desc) (x : G) :
    budgetMargin (budgetDegree d) (d + 1) / 2 ≤ interpolationRowMean d k 0 θ desc x := by
  simpa only [pow_zero, one_mul] using h.signed_row x (Nat.zero_le _)

theorem BudgetPriorConditions.even_row {d k c : ℕ} {θ : ℝ}
    {desc : SourceDescriptor G}
    (h : BudgetPriorConditions d k θ desc) (x : G) (he : Even c) :
    (if c ≤ budgetDegree d then budgetMargin (budgetDegree d) (d + 1) / 2 else 0) ≤
      interpolationRowMean d k c θ desc x := by
  by_cases hc : c ≤ budgetDegree d
  · rw [if_pos hc]
    have hs := h.signed_row x hc
    rw [he.neg_one_pow, one_mul] at hs
    have hpos := div_pos (budgetMargin_pos (budgetDegree_gap d)) (by norm_num : (0 : ℝ) < 2)
    have hm := nonneg_of_mul_nonneg_right (hpos.le.trans hs) (pow_pos h.slice.theta_pos c)
    exact hs.trans (mul_le_of_le_one_left hm (pow_le_one₀ h.slice.theta_pos.le h.slice.theta_le))
  · rw [if_neg hc, interpolationRowMean_eq_zero desc x (Nat.lt_of_not_ge hc)]

theorem eventually_budget_prior_conditions (d : ℕ) {ε C : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ desc : SourceDescriptor G,
      k ^ 2 ≤ Fintype.card G → SizeCaps ε C k desc →
      (desc.2.2.2.card : ℝ) ≤ budgetSourceUpper d ε k →
      PriorSizeBounds k desc ∧ BudgetPriorConditions d k ((k : ℝ) ^ (-ε)) desc := by
  have hupper := (tendsto_order.1 (budgetNormalizedUpper_tendsto d hε hε1 C)).2
    ((d + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.lt_succ_self d)
  have hremoved := (tendsto_order.1 (removedFraction_tendsto_zero hε C)).2 1 zero_lt_one
  have herr := (tendsto_order.1 (calibrationError_tendsto_zero hε hε1)).2
    (budgetTolerance d) (budgetTolerance_pos d)
  filter_upwards [eventually_uniform_prior_size_bounds hε hC, hupper, hremoved,
    herr, eventually_ge_atTop (2 * budgetDegree d)] with k hb hu hr hs hk
  intro G _ _ _ desc hkp caps hw
  have h := hb G desc hkp caps
  have hk0 : 0 < k := by have := h.parameter_two; omega
  have hkn : (k : ℝ) ≤ 2 * (remainderSize k desc : ℝ) := by linarith [h.remainder_half]
  have hrank : budgetDegree d ≤ remainderSize k desc := by
    have h' : 2 * (budgetDegree d : ℝ) ≤ k := by exact_mod_cast hk
    exact_mod_cast (show (budgetDegree d : ℝ) ≤ remainderSize k desc by linarith)
  obtain ⟨hθ, hθ1⟩ := source_theta_pos_le_one hε.le hk0
  refine ⟨h, ⟨⟨hk0, hkn, h.remainder_le, h.square_le_twice_free, hrank, h.remainder_le_free,
    hθ, hθ1⟩, ?_, hs.le⟩⟩
  intro x
  exact (budget_scaledParameter_le_upper hC hk0 hkp caps hw hr
    (translated_free_card_bounds desc x).1).trans hu.le

theorem eventually_sqrt_budget_prior_conditions (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ p : ℕ in atTop,
      ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ desc : SourceDescriptor G,
      Fintype.card G = p → SizeCaps ε (2 * d) (Nat.sqrt p) desc →
      (desc.2.2.2.card : ℝ) ≤ budgetSourceUpper d ε (Nat.sqrt p) →
      PriorSizeBounds (Nat.sqrt p) desc ∧
        BudgetPriorConditions d (Nat.sqrt p) ((Nat.sqrt p : ℝ) ^ (-ε)) desc := by
  filter_upwards [nat_sqrt_tendsto_atTop.eventually
    (eventually_budget_prior_conditions d hε hε1 (by positivity : (0 : ℝ) ≤ 2 * d))]
    with p hp
  intro G _ _ _ desc hcard hc hw
  exact hp G desc (hcard ▸ Nat.sqrt_le' p) hc hw

end Green39Submission.HypergeometricCalibration
end

end

section
open Filter Topology Green39BudgetPowers
namespace Green39Submission.HypergeometricCalibration
open DescriptorAsymptotics

universe u

theorem eventually_sparse_budget_prior (d : ℕ) :
    let ε := epsilonSparse (degree d : ℝ)
    ∀ᶠ p : ℕ in atTop,
      ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ desc : SourceDescriptor G,
      Fintype.card G = p → SizeCaps ε (2 * d) (Nat.sqrt p) desc →
      (desc.2.2.2.card : ℝ) ≤ budgetSourceUpper d ε (Nat.sqrt p) →
      PriorSizeBounds (Nat.sqrt p) desc ∧
        BudgetPriorConditions d (Nat.sqrt p) ((Nat.sqrt p : ℝ) ^ (-ε)) desc := by
  have h := budget_power_gates d
  exact eventually_sqrt_budget_prior_conditions d h.sparse_thinning_pos
    ((h.epsilon_order.trans h.rich_thinning).trans (by norm_num))

theorem eventually_prime_sparse_budget_prior (d : ℕ) :
    let ε := epsilonSparse (degree d : ℝ)
    ∀ᶠ p : {q : ℕ // q.Prime} in atTop,
      letI : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
      let k := Nat.sqrt (p : ℕ)
      ∀ desc : Finset (ZMod (p : ℕ)) × Finset (ZMod (p : ℕ)) ×
          Finset (ZMod (p : ℕ)) × Finset (ZMod (p : ℕ)),
        SizeCaps ε (2 * d) k desc → (desc.2.2.2.card : ℝ) ≤ budgetSourceUpper d ε k →
        PriorSizeBounds k desc ∧ BudgetPriorConditions d k ((k : ℝ) ^ (-ε)) desc := by

  have hv : Tendsto (fun p : {q : ℕ // q.Prime} => p.val) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes b
    filter_upwards [eventually_ge_atTop (⟨p, hp⟩ : {q : ℕ // q.Prime})] with q hq
    exact hbp.trans hq
  filter_upwards [hv.eventually (eventually_sparse_budget_prior.{0} d)] with p hp
  let : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
  exact fun desc hs hw => hp (ZMod (p : ℕ)) desc (ZMod.card _) hs hw

end Green39Submission.HypergeometricCalibration

end

section
namespace G39Count

theorem card_filter_powerset {G : Type*} [DecidableEq G] (U : Finset G) (h : ℕ) :
    (U.powerset.filter (fun Y => Y.card ≤ h)).card =
      ∑ j ∈ Finset.range (h + 1), U.card.choose j := by
  have splitRanks : U.powerset.filter (fun Y => Y.card ≤ h) =
      (Finset.range (h + 1)).biUnion (fun j => U.powersetCard j) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Nat.lt_succ_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hY, hc⟩
      exact ⟨_, hc, hY, rfl⟩
    · rintro ⟨j, hj, hY, rfl⟩
      exact ⟨hY, hj⟩
  rw [splitRanks, Finset.card_biUnion (U.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp only [Finset.card_powersetCard]

theorem choose_sum_le (N h : ℕ) :
    (∑ j ∈ Finset.range (h + 1), N.choose j) ≤ (2 * max 1 N) ^ h := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (h + 1), (max 1 N) ^ h := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Nat.choose_le_pow N j).trans ((pow_le_pow_left' (le_max_right 1 N) j).trans
        (pow_le_pow_right' (le_max_left 1 N) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
    _ = (h + 1) * (max 1 N) ^ h := by simp
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

end G39Count

namespace Green39Submission
abbrev PrimeIndex := {p : ℕ // p.Prime}

end Green39Submission
section PrimeNonzero
instance Green39Submission.primeIndexNeZero (p : Green39Submission.PrimeIndex) :
    NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
section
namespace Green39Submission
open scoped BigOperators Pointwise
universe u v

def holeSet {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A T : Finset G) : Finset G :=
  Finset.univ \ (A + T)

noncomputable def bernoulliWeight {α : Type u} [DecidableEq α]
    (U selected : Finset α) (θ : ℝ) : ℝ :=
  θ ^ selected.card * (1 - θ) ^ (U \ selected).card

noncomputable def bernoulliMean {α : Type u} [DecidableEq α]
    (U : Finset α) (θ : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ selected ∈ U.powerset, bernoulliWeight U selected θ * f selected

def protectedInputs {G : Type v} [AddCommGroup G] [DecidableEq G]
    (A E0 S D : Finset G) : Finset G :=
  E0 ∪ (A ∩ (S - D))

theorem exactSlice_nonempty {α : Type u} {U : Finset α} {k : ℕ} :
    (exactSlice U k).Nonempty ↔ k ≤ U.card := by
  exact Finset.powersetCard_nonempty

end Green39Submission
end
section
namespace Green39Submission
open scoped BigOperators Pointwise
universe u v
variable {α : Type u} {ι : Type v}

theorem uniformProb_nonneg (sample : Finset α) (event : α → Prop) :
    0 ≤ uniformProb sample event := by
  classical
  unfold uniformProb
  positivity

theorem uniformProb_mono (sample : Finset α) (P Q : α → Prop)
    (h : ∀ a ∈ sample, P a → Q a) :
    uniformProb sample P ≤ uniformProb sample Q := by
  classical
  have hf : sample.filter P ⊆ sample.filter Q := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨has, hPa⟩
    exact Finset.mem_filter.mpr ⟨has, h a has hPa⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg sample.card)
  exact_mod_cast Finset.card_le_card hf

theorem uniformProb_or_le (sample : Finset α) (P Q : α → Prop) :
    uniformProb sample (fun a => P a ∨ Q a) ≤
      uniformProb sample P + uniformProb sample Q := by
  classical
  have hf : sample.filter (fun a => P a ∨ Q a) ⊆
      sample.filter P ∪ sample.filter Q := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨has, hPa | hQa⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨has, hPa⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has, hQa⟩)
  have hc : (sample.filter (fun a => P a ∨ Q a)).card ≤
      (sample.filter P).card + (sample.filter Q).card :=
    (Finset.card_le_card hf).trans (Finset.card_union_le _ _)
  have hcr : ((sample.filter (fun a => P a ∨ Q a)).card : ℝ) ≤
      ((sample.filter P).card : ℝ) + ((sample.filter Q).card : ℝ) := by
    exact_mod_cast hc
  simp only [uniformProb_eq_card_filter, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg sample.card)
  exact hcr

theorem uniformProb_union_le (sample : Finset α) (P Q : α → Prop) :
    uniformProb sample (fun a => P a ∨ Q a) ≤
      uniformProb sample P + uniformProb sample Q :=
  uniformProb_or_le sample P Q

theorem uniformProb_exists_mem_le_sum (sample : Finset α) (I : Finset ι)
    (event : ι → α → Prop) :
    uniformProb sample (fun a => ∃ i ∈ I, event i a) ≤
      ∑ i ∈ I, uniformProb sample (event i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [uniformProb]
  | @insert i I hi ih =>
      calc
        uniformProb sample (fun a => ∃ j ∈ insert i I, event j a) =
            uniformProb sample (fun a => event i a ∨ ∃ j ∈ I, event j a) := by
              apply uniformProb_congr
              intro a ha
              simp
        _ ≤ uniformProb sample (event i) +
            uniformProb sample (fun a => ∃ j ∈ I, event j a) :=
              uniformProb_or_le _ _ _
        _ ≤ uniformProb sample (event i) +
            ∑ j ∈ I, uniformProb sample (event j) := add_le_add le_rfl ih
        _ = ∑ j ∈ insert i I, uniformProb sample (event j) := by simp [hi]

theorem uniformProb_add_not (sample : Finset α) (P : α → Prop)
    (hs : sample.Nonempty) :
    uniformProb sample P + uniformProb sample (fun a => ¬ P a) = 1 := by
  classical
  have hc : (sample.card : ℝ) ≠ 0 := by
    exact_mod_cast hs.card_pos.ne'
  unfold uniformProb
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, div_self hc]

theorem uniformProb_not (sample : Finset α) (P : α → Prop)
    (hs : sample.Nonempty) :
    uniformProb sample (fun a => ¬ P a) = 1 - uniformProb sample P := by
  have h := uniformProb_add_not sample P hs
  linarith

theorem uniformMean_nonneg (sample : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ sample, 0 ≤ f a) :
    0 ≤ uniformMean sample f := by
  unfold uniformMean
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg sample.card)

theorem uniformMean_mono (sample : Finset α) (f g : α → ℝ)
    (hfg : ∀ a ∈ sample, f a ≤ g a) :
    uniformMean sample f ≤ uniformMean sample g := by
  unfold uniformMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg sample.card)

theorem uniformMean_const (sample : Finset α) (hs : sample.Nonempty) (c : ℝ) :
    uniformMean sample (fun _ => c) = c := by
  have hc : (sample.card : ℝ) ≠ 0 := by
    exact_mod_cast hs.card_pos.ne'
  simp [uniformMean, nsmul_eq_mul, hc]

theorem uniformProb_mul_le_uniformMean_of_nonneg (sample : Finset α)
    (f : α → ℝ) (t : ℝ) (hf : ∀ a ∈ sample, 0 ≤ f a) (_ht : 0 ≤ t) :
    t * uniformProb sample (fun a => t ≤ f a) ≤ uniformMean sample f := by
  classical
  have hsum : (∑ a ∈ sample, if t ≤ f a then t else 0) ≤ ∑ a ∈ sample, f a := by
    apply Finset.sum_le_sum
    intro a ha
    split_ifs with hta
    · exact hta
    · exact hf a ha
  have hi : (∑ a ∈ sample, if t ≤ f a then t else 0) =
      t * ((sample.filter (fun a => t ≤ f a)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [hi] at hsum
  unfold uniformProb uniformMean
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg sample.card)

theorem uniformProb_le_uniformMean_div (sample : Finset α)
    (f : α → ℝ) (t : ℝ) (hf : ∀ a ∈ sample, 0 ≤ f a) (ht : 0 < t) :
    uniformProb sample (fun a => t ≤ f a) ≤ uniformMean sample f / t := by
  apply (le_div_iff₀ ht).2
  simpa only [mul_comm] using
    uniformProb_mul_le_uniformMean_of_nonneg sample f t hf ht.le

theorem uniformProb_le_uniformMean_div_of_event (sample : Finset α)
    (event : α → Prop) (f : α → ℝ) (t : ℝ)
    (hf : ∀ a ∈ sample, 0 ≤ f a) (ht : 0 < t)
    (hevent : ∀ a ∈ sample, event a → t ≤ f a) :
    uniformProb sample event ≤ uniformMean sample f / t :=
  (uniformProb_mono sample event (fun a => t ≤ f a) hevent).trans
    (uniformProb_le_uniformMean_div sample f t hf ht)

end Green39Submission
end
section
namespace Green39Submission.Integration
open scoped Pointwise
open Filter Topology
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]
def SparseHoleObstruction (A : Finset G) (c : ℕ) (M : ℝ) (e : ℕ) (γ : ℝ) : Prop :=
  ∀ T : Finset G, T.card ≤ c → ∀ X : Finset G, X.card ≤ e →
    (∀ x : G, x ∉ X → (representationCount A T x : ℝ) ≤ M) →
    γ * (Fintype.card G : ℝ) ≤ ((holeSet A T).card : ℝ)

end Green39Submission.Integration
end
section
namespace Green39Submission.RichStarGeometry
open scoped BigOperators Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem representationCount_comm (A D : Finset G) (t : G) :
    representationCount A D t = representationCount D A t := by
  classical
  unfold representationCount
  apply Finset.card_bij (fun d _hd => t - d)
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdD, htdA⟩
    exact Finset.mem_filter.mpr ⟨htdA, by simpa using hdD⟩
  · intro d hd e he hde
    exact sub_right_inj.mp hde
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, htuD⟩
    refine ⟨t - u, Finset.mem_filter.mpr ⟨htuD, ?_⟩, ?_⟩
    · simpa using huA
    · simp

variable [Fintype G]
end Green39Submission.RichStarGeometry
end
section
namespace Green39Submission.SourceProbability
open scoped BigOperators Pointwise Classical
universe u v w
section SourceLaw
variable {α : Type u} [DecidableEq α]
theorem bernoulliWeight_nonneg (T S : Finset α) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ bernoulliWeight T S θ := by
  exact mul_nonneg (pow_nonneg hθ _) (pow_nonneg (sub_nonneg.mpr hθ1) _)

theorem bernoulliWeight_sum (T : Finset α) (θ : ℝ) :
    (∑ S ∈ T.powerset, bernoulliWeight T S θ) = 1 := by
  have hθ : θ + (1 - θ) = 1 := by ring
  simpa [bernoulliWeight, Finset.prod_const, hθ] using
    (Finset.prod_add (fun _ : α => θ) (fun _ : α => 1 - θ) T).symm

theorem bernoulliMean_one (T : Finset α) (θ : ℝ) :
    bernoulliMean T θ (fun _ => 1) = 1 := by
  simpa [bernoulliMean] using bernoulliWeight_sum T θ

theorem bernoulliMean_const (T : Finset α) (θ c : ℝ) :
    bernoulliMean T θ (fun _ => c) = c := by
  unfold bernoulliMean
  rw [← Finset.sum_mul, bernoulliWeight_sum, one_mul]

theorem bernoulliMean_congr (T : Finset α) (θ : ℝ)
    {f g : Finset α → ℝ} (h : ∀ S, S ⊆ T → f S = g S) :
    bernoulliMean T θ f = bernoulliMean T θ g := by
  apply Finset.sum_congr rfl
  intro S hS
  rw [h S (Finset.mem_powerset.mp hS)]

theorem bernoulliMean_const_mul (T : Finset α) (θ c : ℝ)
    (f : Finset α → ℝ) :
    bernoulliMean T θ (fun S => c * f S) = c * bernoulliMean T θ f := by
  simp only [bernoulliMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem bernoulliMean_sum {ι : Type v} (T : Finset α) (θ : ℝ)
    (I : Finset ι) (f : ι → Finset α → ℝ) :
    bernoulliMean T θ (fun S => ∑ i ∈ I, f i S) =
      ∑ i ∈ I, bernoulliMean T θ (f i) := by
  simp only [bernoulliMean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem bernoulliMean_nonneg (T : Finset α) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {f : Finset α → ℝ}
    (hf : ∀ S, S ⊆ T → 0 ≤ f S) :
    0 ≤ bernoulliMean T θ f := by
  apply Finset.sum_nonneg
  intro S hS
  exact mul_nonneg (bernoulliWeight_nonneg T S hθ hθ1)
    (hf S (Finset.mem_powerset.mp hS))

theorem bernoulliMean_mono (T : Finset α) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {f g : Finset α → ℝ}
    (hfg : ∀ S, S ⊆ T → f S ≤ g S) :
    bernoulliMean T θ f ≤ bernoulliMean T θ g := by
  apply Finset.sum_le_sum
  intro S hS
  exact mul_le_mul_of_nonneg_left (hfg S (Finset.mem_powerset.mp hS))
    (bernoulliWeight_nonneg T S hθ hθ1)

theorem bernoulliMean_insert {U : Finset α} {x : α} (hx : x ∉ U) (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean (insert x U) θ f =
      (1-θ) * bernoulliMean U θ f + θ * bernoulliMean U θ (fun B => f (insert x B)) := by
  simp only [bernoulliMean, Finset.sum_powerset_insert hx, Finset.mul_sum]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro B hB
  · have hxB := Finset.notMem_mono (Finset.mem_powerset.mp hB) hx
    have hxD : x ∉ U \ B := fun h => hx (Finset.mem_sdiff.mp h).1
    rw [bernoulliWeight, Finset.insert_sdiff_of_notMem _ hxB, Finset.card_insert_of_notMem hxD]
    simp only [bernoulliWeight, pow_succ]
    ring
  · have hxB := Finset.notMem_mono (Finset.mem_powerset.mp hB) hx
    rw [bernoulliWeight, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hx,
      Finset.card_insert_of_notMem hxB]
    simp only [bernoulliWeight, pow_succ]
    ring

theorem bernoulliMean_disjoint_union (U S : Finset α) (hd : Disjoint U S)
    (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean (U ∪ S) θ f = bernoulliMean U θ
      (fun B => bernoulliMean S θ (fun C => f (B ∪ C))) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [bernoulliMean, bernoulliWeight]
  | @insert x U hx ih =>
    obtain ⟨hxS, hUS⟩ := Finset.disjoint_insert_left.mp hd
    have hxU : x ∉ U ∪ S := by simp [hx, hxS]
    rw [Finset.insert_union, bernoulliMean_insert hxU, bernoulliMean_insert hx,
      ih hUS, ih hUS]
    simp only [Finset.insert_union]

theorem bernoulliMean_pin {U S C : Finset α} (hS : S ⊆ U) (hC : C ⊆ S)
    (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean U θ (fun B => if B ∩ S = C then f B else 0) =
      bernoulliWeight S C θ * bernoulliMean (U \ S) θ (fun B => f (B ∪ C)) := by
  conv_lhs => rw [← Finset.sdiff_union_of_subset hS, bernoulliMean_disjoint_union _ _ Finset.sdiff_disjoint]
  rw [← bernoulliMean_const_mul]
  apply bernoulliMean_congr
  intro B hB
  have hd := (Finset.subset_sdiff.mp hB).2
  have inter (D) (hD : D ⊆ S) : (B ∪ D) ∩ S = D := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd,
      Finset.empty_union, Finset.inter_eq_left.mpr hD]
  unfold bernoulliMean
  rw [Finset.sum_eq_single_of_mem C (Finset.mem_powerset.mpr hC)]
  · simp [inter C hC]
  · intro D hD hne
    simp [inter D (Finset.mem_powerset.mp hD), hne]

theorem bernoulliMean_avoid {T V : Finset α} (hVT : V ⊆ T) (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean T θ (fun B => if Disjoint V B then f B else 0) =
      (1 - θ) ^ V.card * bernoulliMean (T \ V) θ f := by
  simpa only [← Finset.disjoint_iff_inter_eq_empty, disjoint_comm, bernoulliWeight,
    Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty, Finset.union_empty] using
    bernoulliMean_pin hVT (Finset.empty_subset V) θ f

theorem bernoulliMean_selected {T Q : Finset α} (hQT : Q ⊆ T) (θ : ℝ) :
    bernoulliMean T θ (fun B => if Q ⊆ B then 1 else 0) = θ ^ Q.card := by
  simpa [Finset.inter_eq_right, bernoulliWeight, bernoulliMean_one] using
    bernoulliMean_pin hQT (Finset.Subset.refl Q) θ (fun _ => 1)

theorem bernoulliMean_selected_absent {T Q V : Finset α}
    (hQT : Q ⊆ T) (hVT : V ⊆ T) (hQV : Disjoint Q V) (θ : ℝ) :
    bernoulliMean T θ (fun S => if Q ⊆ S ∧ Disjoint V S then 1 else 0) =
      θ ^ Q.card * (1 - θ) ^ V.card := by
  rw [mul_comm, ← bernoulliMean_selected (Finset.subset_sdiff.mpr ⟨hQT,hQV⟩) θ,
    ← bernoulliMean_avoid hVT]
  apply bernoulliMean_congr
  intro S _
  split_ifs <;> simp_all

theorem bernoulliMean_remove (U S : Finset α) (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean U θ (fun B => f (B \ S)) = bernoulliMean (U \ S) θ f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [bernoulliMean]
  | @insert x U hx ih =>
    rw [bernoulliMean_insert hx, ih]
    by_cases h : x ∈ S
    · simp only [Finset.insert_sdiff_of_mem _ h, ih]
      ring
    · rw [Finset.insert_sdiff_of_notMem _ h, bernoulliMean_insert (fun hx' => hx (Finset.mem_sdiff.mp hx').1)]
      simp only [Finset.insert_sdiff_of_notMem _ h]
      rw [ih (fun B => f (insert x B))]

theorem bernoulliMean_containing_independent {U S : Finset α} (hSU : S ⊆ U)
    (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean U θ (fun B => (if S ⊆ B then 1 else 0) * f (B \ S)) =
      θ ^ S.card * bernoulliMean U θ (fun B => f (B \ S)) := by
  have h := bernoulliMean_pin hSU (Finset.Subset.refl S) θ (fun B => f (B \ S))
  simp only [Finset.inter_eq_right, Finset.union_sdiff_distrib, Finset.sdiff_self,
    Finset.union_empty, bernoulliWeight, Finset.card_empty, pow_zero, mul_one] at h
  simp only [ite_mul, one_mul, zero_mul, h, bernoulliMean_remove, Finset.sdiff_idem]

end SourceLaw
end Green39Submission.SourceProbability
end
section
namespace Green39Submission.DisjointSupport
open scoped BigOperators
universe u v w

theorem fallingRatio_shift_le (N n s j : ℕ) (hnN : n ≤ N) :
    fallingRatio (N - s) (n - s) j ≤ fallingRatio N n j := by
  induction j with
  | zero => simp [fallingRatio_zero]
  | succ j ih =>
      rw [fallingRatio_succ, fallingRatio_succ]
      have hfactor :
          (((n - s) - j : ℕ) : ℝ) / (((N - s) - j : ℕ) : ℝ) ≤
            ((n - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) := by
        simpa only [Nat.sub_sub, Nat.add_comm] using
          sub_ratio_le_ratio (N - j) (n - j) s (Nat.sub_le_sub_right hnN j)
      exact mul_le_mul hfactor ih (fallingRatio_nonneg _ _ _) (by positivity)

theorem descFactorial_add (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Nat.add_succ, Nat.descFactorial_succ, ih, Nat.descFactorial_succ,
        Nat.sub_sub]
      ring

theorem fallingRatio_add (N n a b : ℕ) :
    fallingRatio N n (a + b) =
      fallingRatio N n a * fallingRatio (N - a) (n - a) b := by
  simp only [fallingRatio, descFactorial_add, Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

theorem fallingRatio_add_le (N n a b : ℕ) (hnN : n ≤ N) :
    fallingRatio N n (a + b) ≤ fallingRatio N n a * fallingRatio N n b := by
  rw [fallingRatio_add]
  exact mul_le_mul_of_nonneg_left (fallingRatio_shift_le N n a b hnN)
    (fallingRatio_nonneg _ _ _)

theorem fallingRatio_le_pow (N n j : ℕ) (hnN : n ≤ N) :
    fallingRatio N n j ≤ ((n : ℝ) / (N : ℝ)) ^ j := by
  induction j with
  | zero => simp [fallingRatio_zero]
  | succ j ih =>
      rw [fallingRatio_succ, pow_succ']
      exact mul_le_mul (sub_ratio_le_ratio N n j hnN) ih
        (fallingRatio_nonneg _ _ _) (by positivity)

theorem fallingRatio_sum_le_prod {κ : Type w} (J : Finset κ)
    (size : κ → ℕ) (N n : ℕ) (hnN : n ≤ N) :
    fallingRatio N n (∑ j ∈ J, size j) ≤ ∏ j ∈ J, fallingRatio N n (size j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [fallingRatio_zero]
  | @insert a J ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (fallingRatio_add_le N n (size a) (∑ j ∈ J, size j) hnN).trans
        (mul_le_mul_of_nonneg_left ih (fallingRatio_nonneg _ _ _))

theorem exactSlice_containment_le_pow {α : Type u}
    (U S : Finset α) (k : ℕ) (hSU : S ⊆ U) (hk : k ≤ U.card) :
    uniformProb (exactSlice U k) (fun B => S ⊆ B) ≤
      ((k : ℝ) / (U.card : ℝ)) ^ S.card := by
  rw [exactSlice_containment_eq_fallingRatio U S k hSU hk]
  exact fallingRatio_le_pow U.card k S.card hk

theorem exactSlice_disjoint_containment_le_prod {α : Type u} {κ : Type w}
    [DecidableEq α] (U : Finset α) (k : ℕ) (J : Finset κ)
    (support : κ → Finset α) (hk : k ≤ U.card)
    (hsub : ∀ j ∈ J, support j ⊆ U)
    (hdis : (J : Set κ).PairwiseDisjoint support) :
    uniformProb (exactSlice U k) (fun B => J.biUnion support ⊆ B) ≤
      ∏ j ∈ J, uniformProb (exactSlice U k) (fun B => support j ⊆ B) := by
  classical
  have hUnion : J.biUnion support ⊆ U := Finset.biUnion_subset.mpr hsub
  rw [exactSlice_containment_eq_fallingRatio U _ k hUnion hk,
    Finset.card_biUnion hdis]
  calc
    fallingRatio U.card k (∑ j ∈ J, (support j).card) ≤
        ∏ j ∈ J, fallingRatio U.card k (support j).card :=
      fallingRatio_sum_le_prod J (fun j => (support j).card) U.card k hk
    _ = ∏ j ∈ J, uniformProb (exactSlice U k) (fun B => support j ⊆ B) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact (exactSlice_containment_eq_fallingRatio U _ k (hsub j hj) hk).symm

theorem containmentSum_mono {α : Type u} {ι : Type v}
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) {B C : Finset α} (hBC : B ⊆ C) :
    containmentSum I support weight B ≤ containmentSum I support weight C := by
  classical
  unfold containmentSum
  apply Finset.sum_le_sum
  intro i hi
  by_cases hiB : support i ⊆ B
  · simp [hiB, hiB.trans hBC]
  · simp only [hiB, ↓reduceIte]
    split_ifs <;> simp_all

noncomputable def tupleSupport {α : Type u} {ι : Type v} {κ : Type w}
    [Fintype κ] (support : ι → Finset α) (f : κ → ι) : Finset α := by
  classical
  exact Finset.univ.biUnion (fun j => support (f j))

theorem tupleSupport_eq_biUnion {α : Type u} {ι : Type v} {κ : Type w}
    [DecidableEq α] [Fintype κ] (support : ι → Finset α) (f : κ → ι) :
    tupleSupport support f = Finset.univ.biUnion (fun j => support (f j)) := by
  classical
  ext x
  simp [tupleSupport]

def tupleDisjoint {α : Type u} {ι : Type v} {κ : Type w}
    (support : ι → Finset α) (f : κ → ι) : Prop :=
  Pairwise (fun a b => Disjoint (support (f a)) (support (f b)))

noncomputable def orderedMoment {α : Type u} {ι : Type v}
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (r : ℕ) (B : Finset α) : ℝ := by
  classical
  exact ∑ f : Fin r → I,
    if tupleDisjoint (fun i : I => support i) f ∧
        tupleSupport (fun i : I => support i) f ⊆ B then
      ∏ j, weight (f j)
    else 0

theorem orderedMoment_nonneg {α : Type u} {ι : Type v}
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (r : ℕ) (B : Finset α) :
    0 ≤ orderedMoment I support weight r B := by
  classical
  unfold orderedMoment
  apply Finset.sum_nonneg
  intro f hf
  split_ifs
  · exact Finset.prod_nonneg (fun j _ => hw (f j) (f j).property)
  · exact le_rfl

theorem tupleSupport_cons {α : Type u} {ι : Type v}
    [DecidableEq α] (support : ι → Finset α) {r : ℕ} (i : ι) (f : Fin r → ι) :
    tupleSupport support (Fin.cons i f) = support i ∪ tupleSupport support f := by
  classical
  ext x
  simp [tupleSupport, Fin.exists_fin_succ]

theorem tupleDisjoint_cons {α : Type u} {ι : Type v}
    (support : ι → Finset α) {r : ℕ} (i : ι) (f : Fin r → ι) :
    tupleDisjoint support (Fin.cons i f) ↔
      (∀ j, Disjoint (support i) (support (f j))) ∧ tupleDisjoint support f := by
  constructor
  · intro h
    constructor
    · intro j
      exact h (by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_zero, Fin.val_succ] at hv
        omega : (0 : Fin (r + 1)) ≠ j.succ)
    · intro a b hab
      exact h (by simpa using hab : a.succ ≠ b.succ)
  · rintro ⟨hhead, htail⟩ a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab rfl).elim
    · simpa using hhead _
    · simpa using (hhead _).symm
    · exact htail (by simpa using hab)

theorem tuple_retained_cons {α : Type u} {ι : Type v}
    [DecidableEq α] (support : ι → Finset α) {r : ℕ}
    (i : ι) (f : Fin r → ι) (B : Finset α) :
    (tupleDisjoint support (Fin.cons i f) ∧
      tupleSupport support (Fin.cons i f) ⊆ B) ↔
      support i ⊆ B ∧ tupleDisjoint support f ∧ tupleSupport support f ⊆ B \ support i := by
  classical
  rw [tupleDisjoint_cons, tupleSupport_cons, Finset.union_subset_iff, Finset.subset_sdiff]
  have hdis : (∀ j, Disjoint (support i) (support (f j))) ↔
      Disjoint (tupleSupport support f) (support i) := by
    simp only [tupleSupport, Finset.disjoint_biUnion_left, Finset.mem_univ, forall_const]
    simp only [disjoint_comm]
  rw [hdis]
  tauto

theorem orderedMoment_zero {α : Type u} {ι : Type v}
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ) (B : Finset α) :
    orderedMoment I support weight 0 B = 1 := by
  classical
  simp [orderedMoment, tupleDisjoint, Pairwise, tupleSupport]

theorem orderedMoment_succ {α : Type u} {ι : Type v} [DecidableEq α]
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (r : ℕ) (B : Finset α) :
    orderedMoment I support weight (r + 1) B =
      ∑ i ∈ I, if support i ⊆ B then
        weight i * orderedMoment I support weight r (B \ support i) else 0 := by
  classical
  rw [← Finset.sum_coe_sort I]
  unfold orderedMoment
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => I)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  have hcons (f : Fin r → I) :
      (Fin.consEquiv (fun _ : Fin (r + 1) => I)) (i, f) = Fin.cons i f := rfl
  simp only [hcons, tuple_retained_cons]
  by_cases hiB : support i ⊆ B
  · simp only [hiB, true_and, ↓reduceIte]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp_all
  · simp [hiB]

theorem pow_le_orderedMoment_of_robust {α : Type u} {ι : Type v}
    [DecidableEq α] (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (d : ℕ)
    (hd : ∀ i ∈ I, (support i).card ≤ d) (r : ℕ)
    (B : Finset α) (t : ℝ) (ht : 0 ≤ t)
    (hrob : ∀ E ⊆ B, E.card ≤ d * r → t ≤ containmentSum I support weight (B \ E)) :
    t ^ r ≤ orderedMoment I support weight r B := by
  classical
  induction r generalizing B with
  | zero => simp [orderedMoment_zero]
  | succ r ih =>
    have hb : t ≤ containmentSum I support weight B := by
      simpa using hrob ∅ (Finset.empty_subset B) (by simp)
    rw [pow_succ', orderedMoment_succ]
    apply (mul_le_mul_of_nonneg_right hb (pow_nonneg ht r)).trans
    simp only [containmentSum, Finset.sum_mul, ite_mul, zero_mul]
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with hs
    · apply mul_le_mul_of_nonneg_left _ (hw i hi)
      apply ih
      intro E hE hc
      have hcard := (Finset.card_union_le (support i) E).trans (Nat.add_le_add (hd i hi) hc)
      simpa only [sdiff_sdiff_left, Finset.sup_eq_union] using hrob (support i ∪ E)
        (Finset.union_subset hs (hE.trans Finset.sdiff_subset))
        (by simpa [Nat.mul_succ, Nat.add_comm] using hcard)
    · exact le_rfl

theorem orderedMoment_mean_le {α : Type u} {ι : Type v} [DecidableEq α]
    (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i) (r : ℕ) :
    uniformMean (exactSlice U k) (orderedMoment I support weight r) ≤
      (uniformMean (exactSlice U k) (containmentSum I support weight)) ^ r := by
  classical
  have hmean : uniformMean (exactSlice U k) (containmentSum I support weight) =
      ∑ i : I, weight i * uniformProb (exactSlice U k) (fun B => support i ⊆ B) := by
    rw [uniformMean_containmentSum]
    exact (Finset.sum_coe_sort I
      (fun i => weight i * uniformProb (exactSlice U k) (fun B => support i ⊆ B))).symm
  rw [hmean, Fintype.sum_pow]
  unfold orderedMoment
  rw [uniformMean_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hwprod : 0 ≤ ∏ j : Fin r, weight (f j) :=
    Finset.prod_nonneg (fun j _ => hw (f j) (f j).property)
  by_cases hdis : tupleDisjoint (fun i : I => support i) f
  · simp only [hdis, true_and]
    rw [uniformMean_indicator_mul]
    have hprob : uniformProb (exactSlice U k)
        (fun B => tupleSupport (fun i : I => support i) f ⊆ B) ≤
        ∏ j : Fin r, uniformProb (exactSlice U k) (fun B => support (f j) ⊆ B) := by
      rw [tupleSupport_eq_biUnion]
      apply exactSlice_disjoint_containment_le_prod U k Finset.univ
        (fun j : Fin r => support (f j)) hk
      · intro j hj
        exact hsub (f j) (f j).property
      · intro a ha b hb hab
        exact hdis hab
    calc
      (∏ j : Fin r, weight (f j)) *
          uniformProb (exactSlice U k)
            (fun B => tupleSupport (fun i : I => support i) f ⊆ B) ≤
          (∏ j : Fin r, weight (f j)) *
            ∏ j : Fin r, uniformProb (exactSlice U k) (fun B => support (f j) ⊆ B) :=
        mul_le_mul_of_nonneg_left hprob hwprod
      _ = ∏ j : Fin r,
          weight (f j) * uniformProb (exactSlice U k) (fun B => support (f j) ⊆ B) := by
        rw [Finset.prod_mul_distrib]
  · simp only [hdis, false_and, ↓reduceIte, uniformMean_zero]
    exact Finset.prod_nonneg (fun j _ =>
      mul_nonneg (hw (f j) (f j).property) (uniformProb_nonneg _ _))

theorem weighted_deletion_bound {α : Type u} {ι : Type v} [DecidableEq α]
    (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (d : ℕ) (hd : ∀ i ∈ I, (support i).card ≤ d)
    (r : ℕ) (t : ℝ) (ht : 0 < t) :
    uniformProb (exactSlice U k)
      (fun B => ∀ E ⊆ B, E.card ≤ d * r → t < containmentSum I support weight (B \ E)) ≤
      (uniformMean (exactSlice U k) (containmentSum I support weight) / t) ^ r := by
  classical
  calc
    uniformProb (exactSlice U k)
        (fun B => ∀ E ⊆ B, E.card ≤ d * r → t < containmentSum I support weight (B \ E)) ≤
        uniformMean (exactSlice U k) (orderedMoment I support weight r) / t ^ r := by
      apply uniformProb_le_uniformMean_div_of_event
      · intro B hB
        exact orderedMoment_nonneg I support weight hw r B
      · exact pow_pos ht r
      · intro B hB hrob
        apply pow_le_orderedMoment_of_robust I support weight hw d hd r B t ht.le
        intro E hE hcard
        exact (hrob E hE hcard).le
    _ ≤ (uniformMean (exactSlice U k) (containmentSum I support weight)) ^ r / t ^ r :=
      div_le_div_of_nonneg_right (orderedMoment_mean_le U k hk I support weight hsub hw r)
        (pow_nonneg ht.le r)
    _ = (uniformMean (exactSlice U k) (containmentSum I support weight) / t) ^ r :=
      (div_pow _ _ _).symm

end Green39Submission.DisjointSupport
end
section
namespace Green39Submission.CodegreeMultiplicity
open scoped BigOperators Pointwise
universe u v
section SupportPacking
variable {α : Type u} {ι : Type v} [DecidableEq α]
theorem factorial_le_orderedMoment_of_robustDeletion
    (A : Finset α) (I : Finset ι) (support : ι → Finset α) (j r : ℕ)
    (hnonempty : ∀ i ∈ I, (support i).Nonempty)
    (hrank : ∀ i ∈ I, (support i).card ≤ j)
    (hrobust : ∀ E : Finset α, E ⊆ A → E.card ≤ j * r →
      ∃ i ∈ I, support i ⊆ A \ E) :
    (r.factorial : ℝ) ≤
      DisjointSupport.orderedMoment I support (fun _ => 1) r A := by
  classical
  induction r generalizing A with
  | zero => simp [DisjointSupport.orderedMoment_zero]
  | succ r ih =>
    let Q := I.filter (fun i => support i ⊆ A)
    have hQ : r + 1 ≤ Q.card := by
      by_contra! small
      let E := Q.biUnion support
      have hEA : E ⊆ A := Finset.biUnion_subset.mpr fun i hi => (Finset.mem_filter.mp hi).2
      have hb : E.card ≤ j * (r + 1) := calc
        _ ≤ ∑ i ∈ Q, (support i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Q, j := Finset.sum_le_sum fun i hi => hrank i (Finset.mem_filter.mp hi).1
        _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right j small.le
      obtain ⟨i, hi, hret⟩ := hrobust E hEA hb
      obtain ⟨x, hx⟩ := hnonempty i hi
      exact (Finset.mem_sdiff.mp (hret hx)).2 (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hi, hret.trans Finset.sdiff_subset⟩, hx⟩)
    rw [DisjointSupport.orderedMoment_succ]
    simp only [one_mul, ← Finset.sum_filter]
    calc
      ((r + 1).factorial : ℝ) = (r + 1 : ℕ) * (r.factorial : ℝ) := by simp [Nat.factorial_succ]
      _ ≤ (Q.card : ℝ) * (r.factorial : ℝ) := by gcongr
      _ = ∑ _i ∈ Q, (r.factorial : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiI, hsA⟩ := Finset.mem_filter.mp hi
        apply ih
        intro E hE hb
        have hcard := (Finset.card_union_le (support i) E).trans (Nat.add_le_add (hrank i hiI) hb)
        have h := hrobust (support i ∪ E) (Finset.union_subset hsA (hE.trans Finset.sdiff_subset))
          (by simpa [Nat.mul_succ, Nat.add_comm] using hcard)
        simpa only [sdiff_sdiff_left, Finset.sup_eq_union] using h

theorem unitWeight_deletion_bound
    (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (I : Finset ι) (support : ι → Finset α)
    (hsub : ∀ i ∈ I, support i ⊆ U)
    (hnonempty : ∀ i ∈ I, (support i).Nonempty)
    (j : ℕ) (hrank : ∀ i ∈ I, (support i).card ≤ j) (r : ℕ) :
    uniformProb (exactSlice U k)
      (fun A => ∀ E : Finset α, E ⊆ A → E.card ≤ j * r →
        ∃ i ∈ I, support i ⊆ A \ E) ≤
      (uniformMean (exactSlice U k) (containmentSum I support (fun _ => 1))) ^ r /
        (r.factorial : ℝ) := by
  classical
  calc
    uniformProb (exactSlice U k)
        (fun A => ∀ E : Finset α, E ⊆ A → E.card ≤ j * r →
          ∃ i ∈ I, support i ⊆ A \ E) ≤
        uniformMean (exactSlice U k)
            (DisjointSupport.orderedMoment I support (fun _ => 1) r) /
          (r.factorial : ℝ) := by
      apply uniformProb_le_uniformMean_div_of_event
      · intro A hA
        exact DisjointSupport.orderedMoment_nonneg I support (fun _ => 1)
          (fun _ _ => zero_le_one) r A
      · exact_mod_cast Nat.factorial_pos r
      · intro A hA hrobust
        exact factorial_le_orderedMoment_of_robustDeletion A I support j r
          hnonempty hrank hrobust
    _ ≤ (uniformMean (exactSlice U k)
          (containmentSum I support (fun _ => 1))) ^ r / (r.factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (DisjointSupport.orderedMoment_mean_le U k hk I support (fun _ => 1)
          hsub (fun _ _ => zero_le_one) r)
        (Nat.cast_nonneg r.factorial)

end SupportPacking
theorem rankSixMeanFactor_le
    (N k : ℕ) (hkpos : 0 < k) (hk : k ≤ N) (hksq : k ^ 2 ≤ N) :
    (N : ℝ) * DisjointSupport.fallingRatio N k 6 ≤ 1 / (k : ℝ) ^ 4 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hkpos.trans_le hk
  have hsq : (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hksq
  have hratio : (k : ℝ) / (N : ℝ) ≤ 1 / (k : ℝ) := by
    apply (div_le_div_iff₀ hNR hkR).mpr
    simpa only [pow_two, one_mul] using hsq
  have hquad : (k : ℝ) ^ 2 / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr hsq
  calc
    (N : ℝ) * DisjointSupport.fallingRatio N k 6 ≤
        (N : ℝ) * ((k : ℝ) / (N : ℝ)) ^ 6 :=
      mul_le_mul_of_nonneg_left (DisjointSupport.fallingRatio_le_pow N k 6 hk) hNR.le
    _ = ((k : ℝ) ^ 2 / (N : ℝ)) *
        ((k : ℝ) / (N : ℝ)) ^ 4 := by
      field_simp [hNR.ne']
    _ ≤ 1 * (1 / (k : ℝ)) ^ 4 :=
      mul_le_mul hquad
        (pow_le_pow_left₀ (div_nonneg hkR.le hNR.le) hratio 4)
        (by positivity) (by positivity)
    _ = 1 / (k : ℝ) ^ 4 := by simp

theorem multiplicityMean_six_le_half
    (N k H : ℕ) (hkpos : 0 < k) (hk : k ≤ N) (hksq : k ^ 2 ≤ N) :
    (N : ℝ) * (H.choose 6 : ℝ) * DisjointSupport.fallingRatio N k 6 ≤
      (H : ℝ) ^ 6 / (2 * (k : ℝ) ^ 4) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hchoose : (H.choose 6 : ℝ) ≤ (H : ℝ) ^ 6 / 2 := by
    calc
      (H.choose 6 : ℝ) ≤ (H : ℝ) ^ 6 / ((6 : ℕ).factorial : ℝ) :=
        Nat.choose_le_pow_div 6 H
      _ ≤ (H : ℝ) ^ 6 / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  calc
    (N : ℝ) * (H.choose 6 : ℝ) * DisjointSupport.fallingRatio N k 6 =
        ((N : ℝ) * DisjointSupport.fallingRatio N k 6) * (H.choose 6 : ℝ) := by ring
    _ ≤ (1 / (k : ℝ) ^ 4) * ((H : ℝ) ^ 6 / 2) :=
      mul_le_mul (rankSixMeanFactor_le N k hkpos hk hksq) hchoose
        (Nat.cast_nonneg _) (by positivity)
    _ = (H : ℝ) ^ 6 / (2 * (k : ℝ) ^ 4) := by
      field_simp [hkR.ne']

theorem centerDescriptorCount_le (N H : ℕ) (hN : 0 < N) :
    (∑ h ∈ Finset.range (H + 1), (N.choose h : ℝ)) ≤
      ((2 : ℝ) * (N : ℝ)) ^ H := by
  exact_mod_cast (max_eq_right (Nat.succ_le_of_lt hN)) ▸ G39Count.choose_sum_le N H

section Additive
variable {G : Type u} [AddCommGroup G] [DecidableEq G]
def preimageSupport (x : G) (Q : Finset G) : Finset G :=
  Q.image (fun d => x - d)

theorem preimage_map_injective {G : Type u} [AddCommGroup G] (x : G) : Function.Injective (fun d : G => x - d) := by
  intro a b h
  apply neg_injective
  exact add_left_cancel (by simpa only [sub_eq_add_neg] using h)

theorem card_preimageSupport (x : G) (Q : Finset G) :
    (preimageSupport x Q).card = Q.card := by
  exact Finset.card_image_of_injective Q (preimage_map_injective x)

theorem preimageSupport_subset_iff (x : G) (Q A : Finset G) :
    preimageSupport x Q ⊆ A ↔ ∀ d ∈ Q, x - d ∈ A := by
  constructor
  · intro h d hd
    exact h (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  · intro h a ha
    rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    exact h d hd

theorem preimageSupport_card_of_mem_powersetCard
    {D Q : Finset G} {j : ℕ} (hQ : Q ∈ D.powersetCard j) (x : G) :
    (preimageSupport x Q).card = j := by
  rw [card_preimageSupport]
  exact (Finset.mem_powersetCard.mp hQ).2

def NonzeroCodegreeBound (A : Finset G) (J : ℕ) : Prop :=
  ∀ d : G, d ≠ 0 → (A.filter (fun a => a + d ∈ A)).card ≤ J

section Finite
variable [Fintype G]
def multiplicityLabels (D : Finset G) (j : ℕ) : Finset (G × Finset G) :=
  Finset.univ.product (D.powersetCard j)

def multiplicitySupport (i : G × Finset G) : Finset G :=
  preimageSupport i.1 i.2

theorem multiplicitySupport_card
    {D : Finset G} {j : ℕ} {i : G × Finset G}
    (hi : i ∈ multiplicityLabels D j) :
    (multiplicitySupport i).card = j := by
  exact preimageSupport_card_of_mem_powersetCard
    (Finset.mem_product.mp hi).2 i.1

theorem multiplicitySupport_nonempty
    {D : Finset G} {j : ℕ} (hj : 0 < j) {i : G × Finset G}
    (hi : i ∈ multiplicityLabels D j) :
    (multiplicitySupport i).Nonempty := by
  apply Finset.card_pos.mp
  rw [multiplicitySupport_card hi]
  exact hj

theorem uniformMean_multiplicitySupports
    (D : Finset G) (k j : ℕ) (hk : k ≤ Fintype.card G) :
    uniformMean (exactSlice (Finset.univ : Finset G) k)
        (containmentSum (multiplicityLabels D j) multiplicitySupport (fun _ => 1)) =
      (Fintype.card G : ℝ) * (D.card.choose j : ℝ) *
        DisjointSupport.fallingRatio (Fintype.card G) k j := by
  classical
  rw [DisjointSupport.uniformMean_containmentSum]
  calc
    (∑ i ∈ multiplicityLabels D j,
        (1 : ℝ) * uniformProb (exactSlice (Finset.univ : Finset G) k)
          (fun B => multiplicitySupport i ⊆ B)) =
        ∑ i ∈ multiplicityLabels D j,
          DisjointSupport.fallingRatio (Fintype.card G) k j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [one_mul, DisjointSupport.exactSlice_containment_eq_fallingRatio
        Finset.univ (multiplicitySupport i) k (Finset.subset_univ _)
        (by simpa only [Finset.card_univ] using hk)]
      rw [Finset.card_univ, multiplicitySupport_card hi]
    _ = (Fintype.card G : ℝ) * (D.card.choose j : ℝ) *
        DisjointSupport.fallingRatio (Fintype.card G) k j := by
      simp [multiplicityLabels, Finset.card_product, Finset.card_powersetCard,
        nsmul_eq_mul, mul_assoc]

def MultiplicityCleanup (A D : Finset G) (j b : ℕ) : Prop :=
  ∃ E : Finset G, E ⊆ A ∧ E.card ≤ b ∧
    ∀ x : G, representationCount (A \ E) D x < j

theorem not_multiplicityCleanup_iff_robust_supports
    (A D : Finset G) (j b : ℕ) :
    ¬ MultiplicityCleanup A D j b ↔
      ∀ E : Finset G, E ⊆ A → E.card ≤ b →
        ∃ i ∈ multiplicityLabels D j, multiplicitySupport i ⊆ A \ E := by
  classical
  simp only [MultiplicityCleanup, not_exists, not_and, not_forall, not_lt]
  apply forall_congr'
  intro E
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨Q, hQ, hj⟩ := Finset.exists_subset_card_eq hx
    refine ⟨(x, Q), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
      ⟨hQ.trans (Finset.filter_subset _ _), hj⟩⟩, ?_⟩
    exact (preimageSupport_subset_iff ..).2 fun q hq => (Finset.mem_filter.mp (hQ hq)).2
  · rintro ⟨⟨x, Q⟩, hi, hs⟩
    obtain ⟨hQ, rfl⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hi).2
    exact ⟨x, Finset.card_le_card (fun q hq => Finset.mem_filter.mpr
      ⟨hQ hq, (preimageSupport_subset_iff ..).1 hs q hq⟩)⟩

theorem multiplicityCleanup_failure_le
    (D : Finset G) (k j r : ℕ) (hk : k ≤ Fintype.card G) (hj : 0 < j) :
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ MultiplicityCleanup A D j (j * r)) ≤
      ((Fintype.card G : ℝ) * (D.card.choose j : ℝ) *
        DisjointSupport.fallingRatio (Fintype.card G) k j) ^ r /
          (r.factorial : ℝ) := by
  classical
  calc
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ MultiplicityCleanup A D j (j * r)) =
        uniformProb (exactSlice (Finset.univ : Finset G) k)
          (fun A => ∀ E : Finset G, E ⊆ A → E.card ≤ j * r →
            ∃ i ∈ multiplicityLabels D j, multiplicitySupport i ⊆ A \ E) := by
      apply uniformProb_congr
      intro A hA
      exact not_multiplicityCleanup_iff_robust_supports A D j (j * r)
    _ ≤ (uniformMean (exactSlice (Finset.univ : Finset G) k)
          (containmentSum (multiplicityLabels D j) multiplicitySupport
            (fun _ => 1))) ^ r / (r.factorial : ℝ) := by
      apply unitWeight_deletion_bound Finset.univ k
        (by simpa only [Finset.card_univ] using hk)
        (multiplicityLabels D j) multiplicitySupport
      · intro i hi
        exact Finset.subset_univ _
      · intro i hi
        exact multiplicitySupport_nonempty hj hi
      · intro i hi
        exact (multiplicitySupport_card hi).le
    _ = ((Fintype.card G : ℝ) * (D.card.choose j : ℝ) *
          DisjointSupport.fallingRatio (Fintype.card G) k j) ^ r /
            (r.factorial : ℝ) := by
      rw [uniformMean_multiplicitySupports D k j hk]

def smallCenterSets (H : ℕ) : Finset (Finset G) :=
  Finset.univ.powerset.filter (fun D => D.card ≤ H)

theorem mem_smallCenterSets {G : Type u} [Fintype G] (D : Finset G) (H : ℕ) :
    D ∈ smallCenterSets (G := G) H ↔ D.card ≤ H := by
  simp [smallCenterSets]

theorem card_smallCenterSets {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) :
    (smallCenterSets (G := G) H).card = ∑ h ∈ Finset.range (H + 1), (Fintype.card G).choose h := by
  have split : smallCenterSets (G := G) H =
      (Finset.univ : Finset G).powerset.filter (fun Y => Y.card ≤ H) := by
    ext Y
    simp [mem_smallCenterSets]
  rw [split, G39Count.card_filter_powerset, Finset.card_univ]

def UniformMultiplicityCleanup (A : Finset G) (j b H : ℕ) : Prop :=
  ∀ D : Finset G, D.card ≤ H → MultiplicityCleanup A D j b

theorem not_uniformMultiplicityCleanup_iff
    (A : Finset G) (j b H : ℕ) :
    ¬ UniformMultiplicityCleanup A j b H ↔
      ∃ D ∈ smallCenterSets (G := G) H, ¬ MultiplicityCleanup A D j b := by
  classical
  simp [UniformMultiplicityCleanup, mem_smallCenterSets]

theorem uniformMultiplicityCleanup_failure_le
    (k j r H : ℕ) (hk : k ≤ Fintype.card G) (hj : 0 < j) :
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ UniformMultiplicityCleanup A j (j * r) H) ≤
      (∑ h ∈ Finset.range (H + 1), ((Fintype.card G).choose h : ℝ)) *
        ((Fintype.card G : ℝ) * (H.choose j : ℝ) *
          DisjointSupport.fallingRatio (Fintype.card G) k j) ^ r /
            (r.factorial : ℝ) := by
  classical
  let bound : ℝ :=
    ((Fintype.card G : ℝ) * (H.choose j : ℝ) *
      DisjointSupport.fallingRatio (Fintype.card G) k j) ^ r /
        (r.factorial : ℝ)
  have hfixed : ∀ D ∈ smallCenterSets (G := G) H,
      uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ MultiplicityCleanup A D j (j * r)) ≤ bound := by
    intro D hD
    apply (multiplicityCleanup_failure_le D k j r hk hj).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
    apply pow_le_pow_left₀
    · exact mul_nonneg (by positivity) (DisjointSupport.fallingRatio_nonneg _ _ _)
    · apply mul_le_mul_of_nonneg_right _ (DisjointSupport.fallingRatio_nonneg _ _ _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (Fintype.card G))
      exact_mod_cast Nat.choose_le_choose j ((mem_smallCenterSets D H).mp hD)
  calc
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ UniformMultiplicityCleanup A j (j * r) H) =
        uniformProb (exactSlice (Finset.univ : Finset G) k)
          (fun A => ∃ D ∈ smallCenterSets (G := G) H,
            ¬ MultiplicityCleanup A D j (j * r)) := by
      apply uniformProb_congr
      intro A hA
      exact not_uniformMultiplicityCleanup_iff A j (j * r) H
    _ ≤ ∑ D ∈ smallCenterSets (G := G) H,
        uniformProb (exactSlice (Finset.univ : Finset G) k)
          (fun A => ¬ MultiplicityCleanup A D j (j * r)) :=
      uniformProb_exists_mem_le_sum _ _ _
    _ ≤ ∑ D ∈ smallCenterSets (G := G) H, bound :=
      Finset.sum_le_sum hfixed
    _ = (∑ h ∈ Finset.range (H + 1), ((Fintype.card G).choose h : ℝ)) *
        ((Fintype.card G : ℝ) * (H.choose j : ℝ) *
          DisjointSupport.fallingRatio (Fintype.card G) k j) ^ r /
            (r.factorial : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_smallCenterSets, Nat.cast_sum]
      exact (mul_div_assoc _ _ _).symm

def codegreeCount (A : Finset G) (d : G) : ℕ :=
  (A.filter (fun a => a + d ∈ A)).card

def edgeSupport (d x : G) : Finset G := {x, x + d}

theorem edgeSupport_subset_iff {G : Type u} [AddCommGroup G] [DecidableEq G] (d x : G) (A : Finset G) :
    edgeSupport d x ⊆ A ↔ x ∈ A ∧ x + d ∈ A := by
  simp only [edgeSupport, Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem edgeSupport_nonempty {G : Type u} [AddCommGroup G] [DecidableEq G] (d x : G) : (edgeSupport d x).Nonempty := by
  exact ⟨x, by simp [edgeSupport]⟩

theorem edgeSupport_card {G : Type u} [AddCommGroup G] [DecidableEq G] (d x : G) (hd : d ≠ 0) :
    (edgeSupport d x).card = 2 := by
  have hne : x ≠ x + d := by
    intro h
    apply hd
    simpa using congrArg (fun z : G => z - x) h.symm
  simp [edgeSupport, hne]

theorem codegreeCount_pos_iff {G : Type u} [AddCommGroup G] [DecidableEq G] (A : Finset G) (d : G) :
    0 < codegreeCount A d ↔ ∃ x : G, edgeSupport d x ⊆ A := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    exact ⟨x, (edgeSupport_subset_iff d x A).mpr (Finset.mem_filter.mp hx)⟩
  · rintro ⟨x, hx⟩
    exact Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ((edgeSupport_subset_iff d x A).mp hx)⟩

theorem codegreeCount_deletion {G : Type u} [AddCommGroup G] [DecidableEq G] (A E : Finset G) (d : G) :
    codegreeCount A d ≤ codegreeCount (A \ E) d + 2 * E.card := by
  classical
  let original := A.filter (fun a => a + d ∈ A)
  let retained := (A \ E).filter (fun a => a + d ∈ A \ E)
  let otherEndpoints := E.image (fun e => e - d)
  have hsub : original ⊆ retained ∪ (E ∪ otherEndpoints) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxdA⟩
    by_cases hxE : x ∈ E
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxE)
    · by_cases hxdE : x + d ∈ E
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨x + d, hxdE, by simp⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hxA, hxE⟩,
            Finset.mem_sdiff.mpr ⟨hxdA, hxdE⟩⟩
  calc
    codegreeCount A d = original.card := rfl
    _ ≤ (retained ∪ (E ∪ otherEndpoints)).card := Finset.card_le_card hsub
    _ ≤ retained.card + (E ∪ otherEndpoints).card := Finset.card_union_le _ _
    _ ≤ retained.card + (E.card + otherEndpoints.card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ retained.card + (E.card + E.card) :=
      Nat.add_le_add_left (Nat.add_le_add_left Finset.card_image_le _) _
    _ = codegreeCount (A \ E) d + 2 * E.card := by
      change retained.card + (E.card + E.card) = retained.card + 2 * E.card
      omega

theorem codegree_robust_of_large
    (A : Finset G) (d : G) (J r : ℕ) (hJ : 4 * r ≤ J)
    (hlarge : J < codegreeCount A d) :
    ∀ E : Finset G, E ⊆ A → E.card ≤ 2 * r →
      ∃ x ∈ (Finset.univ : Finset G), edgeSupport d x ⊆ A \ E := by
  intro E hEA hEcard
  have hloss := codegreeCount_deletion A E d
  have hpos : 0 < codegreeCount (A \ E) d := by omega
  obtain ⟨x, hx⟩ := (codegreeCount_pos_iff (A \ E) d).mp hpos
  exact ⟨x, Finset.mem_univ x, hx⟩

theorem uniformMean_edgeSupports
    (d : G) (hd : d ≠ 0) (k : ℕ) (hk : k ≤ Fintype.card G) :
    uniformMean (exactSlice (Finset.univ : Finset G) k)
        (containmentSum Finset.univ (edgeSupport d) (fun _ => 1)) =
      (Fintype.card G : ℝ) * DisjointSupport.fallingRatio (Fintype.card G) k 2 := by
  classical
  rw [DisjointSupport.uniformMean_containmentSum]
  calc
    (∑ x : G, (1 : ℝ) * uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun B => edgeSupport d x ⊆ B)) =
        ∑ x : G, DisjointSupport.fallingRatio (Fintype.card G) k 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [one_mul, DisjointSupport.exactSlice_containment_eq_fallingRatio
        Finset.univ (edgeSupport d x) k (Finset.subset_univ _)
        (by simpa only [Finset.card_univ] using hk)]
      rw [Finset.card_univ, edgeSupport_card d x hd]
    _ = (Fintype.card G : ℝ) *
        DisjointSupport.fallingRatio (Fintype.card G) k 2 := by
      simp [nsmul_eq_mul]

theorem fixed_codegree_failure_le
    (d : G) (hd : d ≠ 0) (k J r : ℕ)
    (hk : k ≤ Fintype.card G) (hJ : 4 * r ≤ J) :
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => J < codegreeCount A d) ≤
      ((Fintype.card G : ℝ) *
        DisjointSupport.fallingRatio (Fintype.card G) k 2) ^ r /
          (r.factorial : ℝ) := by
  classical
  calc
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => J < codegreeCount A d) ≤
        uniformProb (exactSlice (Finset.univ : Finset G) k)
          (fun A => ∀ E : Finset G, E ⊆ A → E.card ≤ 2 * r →
            ∃ x ∈ (Finset.univ : Finset G), edgeSupport d x ⊆ A \ E) := by
      apply uniformProb_mono
      intro A hA hlarge
      exact codegree_robust_of_large A d J r hJ hlarge
    _ ≤ (uniformMean (exactSlice (Finset.univ : Finset G) k)
          (containmentSum Finset.univ (edgeSupport d) (fun _ => 1))) ^ r /
            (r.factorial : ℝ) := by
      apply unitWeight_deletion_bound Finset.univ k
        (by simpa only [Finset.card_univ] using hk)
        Finset.univ (edgeSupport d)
      · intro x hx
        exact Finset.subset_univ _
      · intro x hx
        exact edgeSupport_nonempty d x
      · intro x hx
        exact (edgeSupport_card d x hd).le
    _ = ((Fintype.card G : ℝ) *
          DisjointSupport.fallingRatio (Fintype.card G) k 2) ^ r /
            (r.factorial : ℝ) := by
      rw [uniformMean_edgeSupports d hd k hk]

theorem codegreeMean_le_one {G : Type u} [AddCommGroup G] [Fintype G]
    (k : ℕ) (hk : k ≤ Fintype.card G) (hksq : k ^ 2 ≤ Fintype.card G) :
    (Fintype.card G : ℝ) *
      DisjointSupport.fallingRatio (Fintype.card G) k 2 ≤ 1 := by
  have hp : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast (Fintype.card_pos (α := G))
  have hsq : (k : ℝ) ^ 2 ≤ Fintype.card G := by exact_mod_cast hksq
  calc
    (Fintype.card G : ℝ) * DisjointSupport.fallingRatio (Fintype.card G) k 2 ≤
        (Fintype.card G : ℝ) * ((k : ℝ) / (Fintype.card G : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (DisjointSupport.fallingRatio_le_pow _ _ 2 hk) hp.le
    _ = (k : ℝ) ^ 2 / (Fintype.card G : ℝ) := by
      field_simp [hp.ne']
    _ ≤ 1 := (div_le_one hp).mpr hsq

theorem fixed_codegree_failure_le_inv_factorial
    (d : G) (hd : d ≠ 0) (k J r : ℕ)
    (hk : k ≤ Fintype.card G) (hksq : k ^ 2 ≤ Fintype.card G)
    (hJ : 4 * r ≤ J) :
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => J < codegreeCount A d) ≤ 1 / (r.factorial : ℝ) := by
  apply (fixed_codegree_failure_le d hd k J r hk hJ).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
  calc
    ((Fintype.card G : ℝ) *
        DisjointSupport.fallingRatio (Fintype.card G) k 2) ^ r ≤ (1 : ℝ) ^ r :=
      pow_le_pow_left₀
        (mul_nonneg (Nat.cast_nonneg _) (DisjointSupport.fallingRatio_nonneg _ _ _))
        (codegreeMean_le_one k hk hksq) r
    _ = 1 := one_pow r

theorem nonzeroCodegreeBound_failure_le
    (k J r : ℕ) (hk : k ≤ Fintype.card G)
    (hksq : k ^ 2 ≤ Fintype.card G) (hJ : 4 * r ≤ J) :
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ NonzeroCodegreeBound A J) ≤
      (Fintype.card G : ℝ) / (r.factorial : ℝ) := by
  classical
  let shifts : Finset G := Finset.univ.filter (fun d => d ≠ 0)
  have hevent : ∀ A : Finset G,
      (¬ NonzeroCodegreeBound A J) ↔
        ∃ d ∈ shifts, J < codegreeCount A d := by
    intro A
    constructor
    · intro h
      by_contra hnone
      apply h
      intro d hd
      by_contra hbad
      exact hnone ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩,
        Nat.lt_of_not_ge hbad⟩
    · rintro ⟨d, hd, hlarge⟩ hgood
      exact (Nat.not_lt_of_ge (hgood d (Finset.mem_filter.mp hd).2)) hlarge
  have hcard : (shifts.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    have hnat : shifts.card ≤ Fintype.card G := by
      simpa only [Finset.card_univ] using
        (Finset.card_filter_le Finset.univ (fun d : G => d ≠ 0))
    exact_mod_cast hnat
  calc
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ NonzeroCodegreeBound A J) =
        uniformProb (exactSlice (Finset.univ : Finset G) k)
          (fun A => ∃ d ∈ shifts, J < codegreeCount A d) := by
      apply uniformProb_congr
      intro A hA
      exact hevent A
    _ ≤ ∑ d ∈ shifts, uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => J < codegreeCount A d) := uniformProb_exists_mem_le_sum _ _ _
    _ ≤ ∑ d ∈ shifts, (1 : ℝ) / (r.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact fixed_codegree_failure_le_inv_factorial d (Finset.mem_filter.mp hd).2
        k J r hk hksq hJ
    _ = (shifts.card : ℝ) * ((1 : ℝ) / (r.factorial : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card G : ℝ) * ((1 : ℝ) / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Fintype.card G : ℝ) / (r.factorial : ℝ) := by
      rw [← mul_div_assoc, mul_one]

end Finite
end Additive
end Green39Submission.CodegreeMultiplicity
end
section
namespace Green39Submission.ProtectedScores
open scoped BigOperators Pointwise Classical
open Green39Submission.SourceProbability
universe u v w
section Newton
noncomputable def newtonValue (a : ℕ → ℝ) (L n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), a j * (n.choose j : ℝ)

noncomputable def inverseNewton (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  newtonValue (fun j => a j * (θ⁻¹) ^ j) L n

noncomputable def clippedInverseNewton (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  if n ≤ L then inverseNewton a L θ n else 0

theorem newtonValue_truncate (a : ℕ → ℝ) {L n : ℕ} (hnL : n ≤ L) :
    newtonValue a L n = newtonValue a n n := by
  classical
  unfold newtonValue
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnL))
  intro j _ hj
  have hnj : n < j := by
    have hn : ¬j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
    omega
  simp [Nat.choose_eq_zero_of_lt hnj]

theorem newtonValue_succ_sub (a : ℕ → ℝ) (L n : ℕ) :
    newtonValue a (L + 1) (n + 1) - newtonValue a (L + 1) n =
      newtonValue (fun j => a (j + 1)) L n := by
  have hf (m : ℕ) : newtonValue a (L + 1) m =
      (∑ j ∈ Finset.range (L + 1), a (j + 1) * (m.choose (j + 1) : ℝ)) + a 0 := by
    unfold newtonValue
    rw [Finset.sum_range_succ']
    simp
  rw [hf (n + 1), hf n, add_sub_add_right_eq_sub]
  unfold newtonValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.choose_succ_succ', Nat.cast_add]
  ring

theorem fwdDiff_newtonValue (a : ℕ → ℝ) (L : ℕ) :
    fwdDiff (1 : ℕ) (fun n => newtonValue a (L + 1) n) =
      fun n => newtonValue (fun j => a (j + 1)) L n := by
  funext n
  exact newtonValue_succ_sub a L n

theorem fwdDiff_iter_newtonValue (a : ℕ → ℝ) (L j : ℕ) :
    (fwdDiff (1 : ℕ))^[j] (fun n => newtonValue a (L + j) n) =
      fun n => newtonValue (fun r => a (j + r)) L n := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
      rw [show L + (j + 1) = (L + j) + 1 by omega,
        Function.iterate_succ_apply, fwdDiff_newtonValue, ih]
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem shiftedCoeff_eq_fwdDiff (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (c j : ℕ) (hcj : c + j ≤ L) :
    shiftedCoeff a θ c j =
      ((fwdDiff (1 : ℕ))^[j] (fun n => inverseNewton a L θ n)) c := by
  have hjL : j ≤ L := by omega
  have hc : c ≤ L - j := by omega
  have hd := congrFun
    (fwdDiff_iter_newtonValue (fun r => a r * (θ⁻¹) ^ r) (L - j) j) c
  rw [Nat.sub_add_cancel hjL] at hd
  change shiftedCoeff a θ c j =
    ((fwdDiff (1 : ℕ))^[j]
      (fun n => newtonValue (fun r => a r * (θ⁻¹) ^ r) L n)) c
  rw [hd, newtonValue_truncate _ hc]
  rfl

theorem shiftedInterpolation_eq_inverseNewton (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (c n : ℕ) (hcn : c + n ≤ L) :
    shiftedInterpolation a L θ c n = inverseNewton a L θ (c + n) := by
  classical
  have hc : c ≤ L := by omega
  have hn : n ≤ L - c := by omega
  unfold shiftedInterpolation
  rw [if_pos hc]
  have hs :
      (∑ j ∈ Finset.range (L - c + 1), shiftedCoeff a θ c j * (n.choose j : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), shiftedCoeff a θ c j * (n.choose j : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
    intro j _ hj
    have hnj : n < j := by
      have hnot : ¬j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
      omega
    simp [Nat.choose_eq_zero_of_lt hnj]
  rw [hs]
  have hg := shift_eq_sum_fwdDiff_iter (1 : ℕ)
    (fun m => inverseNewton a L θ m) n c
  have hg' : inverseNewton a L θ (c + n) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        ((fwdDiff (1 : ℕ))^[j] (fun m => inverseNewton a L θ m)) c := by
    simpa [nsmul_eq_mul] using hg
  rw [hg']
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  rw [shiftedCoeff_eq_fwdDiff a L θ c j (by omega), mul_comm]

theorem choose_le_choose_mul {j d n : ℕ} (hjd : j ≤ d) (hdn : d ≤ n) :
    (n.choose j : ℝ) ≤ (d.choose j : ℝ) * (n.choose d : ℝ) := by
  have hp : 1 ≤ (n - j).choose (d - j) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  have hm : n.choose j ≤ n.choose d * d.choose j := by
    rw [Nat.choose_mul hjd]
    exact Nat.le_mul_of_pos_right _ hp
  exact_mod_cast (by simpa [Nat.mul_comm] using hm :
    n.choose j ≤ d.choose j * n.choose d)

theorem newtonValue_nonpos_of_top_dominates (b : ℕ → ℝ) (d n : ℕ)
    (hdn : d ≤ n)
    (hdom : b d + ∑ j ∈ Finset.range d, |b j| * (d.choose j : ℝ) ≤ 0) :
    newtonValue b d n ≤ 0 := by
  unfold newtonValue
  rw [Finset.sum_range_succ]
  calc
    (∑ j ∈ Finset.range d, b j * (n.choose j : ℝ)) + b d * (n.choose d : ℝ)
        ≤ (∑ j ∈ Finset.range d,
            |b j| * ((d.choose j : ℝ) * (n.choose d : ℝ))) +
          b d * (n.choose d : ℝ) := by
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (choose_le_choose_mul (Nat.le_of_lt (Finset.mem_range.mp hj)) hdn)
          (abs_nonneg _))
    _ = (b d + ∑ j ∈ Finset.range d, |b j| * (d.choose j : ℝ)) *
        (n.choose d : ℝ) := by
      rw [add_mul, Finset.sum_mul]
      simp only [mul_assoc, add_comm]
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdom (Nat.cast_nonneg _)

noncomputable def shiftedTopExpression (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (c : ℕ) : ℝ :=
  shiftedCoeff a θ c (L - c) +
    ∑ j ∈ Finset.range (L - c),
      |shiftedCoeff a θ c j| * ((L - c).choose j : ℝ)

theorem shiftedInterpolation_le_clippedInverseNewton (a : ℕ → ℝ)
    (L : ℕ) (θ : ℝ)
    (hdom : ∀ c, c ≤ L → shiftedTopExpression a L θ c ≤ 0) (c n : ℕ) :
    shiftedInterpolation a L θ c n ≤ clippedInverseNewton a L θ (c + n) := by
  by_cases hcn : c + n ≤ L
  · rw [shiftedInterpolation_eq_inverseNewton a L θ c n hcn,
      clippedInverseNewton, if_pos hcn]
  · rw [clippedInverseNewton, if_neg hcn]
    by_cases hc : c ≤ L
    · rw [shiftedInterpolation, if_pos hc]
      exact newtonValue_nonpos_of_top_dominates (shiftedCoeff a θ c) (L - c) n
        (by omega) (hdom c hc)
    · simp [shiftedInterpolation, hc]

noncomputable def scaledShiftedCoeff (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (c j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (c + 1),
    a (j + r) * θ ^ (L - (j + r)) * (c.choose r : ℝ)

theorem pow_mul_inv_pow_of_le (θ : ℝ) (hθ : θ ≠ 0) {n L : ℕ} (hn : n ≤ L) :
    θ ^ L * (θ⁻¹) ^ n = θ ^ (L - n) := by
  have hpow : θ ^ L = θ ^ (L - n) * θ ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hθ, one_pow, mul_one]

theorem scaledShiftedCoeff_eq (a : ℕ → ℝ) (L : ℕ) {θ : ℝ}
    (hθ : θ ≠ 0) (c j : ℕ) (hcj : c + j ≤ L) :
    θ ^ L * shiftedCoeff a θ c j = scaledShiftedCoeff a L θ c j := by
  unfold shiftedCoeff scaledShiftedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrL : j + r ≤ L := by
    have := Finset.mem_range.mp hr
    omega
  calc
    θ ^ L * (a (j + r) * (θ⁻¹) ^ (j + r) * (c.choose r : ℝ)) =
        a (j + r) * (θ ^ L * (θ⁻¹) ^ (j + r)) * (c.choose r : ℝ) := by ring
    _ = _ := by rw [pow_mul_inv_pow_of_le θ hθ hrL]

open Filter Topology in
theorem exists_shiftedInterpolation_minorant_radius (a : ℕ → ℝ) (L : ℕ) (haL : a L < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ δ → ∀ c n : ℕ,
      shiftedInterpolation a L θ c n ≤ clippedInverseNewton a L θ (c + n) := by
  let row (c : ℕ) (x : ℝ) := scaledShiftedCoeff a L x c (L-c) +
    ∑ j ∈ Finset.range (L-c), |scaledShiftedCoeff a L x c j| * ((L-c).choose j : ℝ)
  have vanishes (c j : ℕ) (hj : c+j < L) : scaledShiftedCoeff a L 0 c j = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have := Finset.mem_range.mp hr
    simp [zero_pow (show L - (j+r) ≠ 0 by omega)]
  have top (c : ℕ) (hc : c ≤ L) : scaledShiftedCoeff a L 0 c (L-c) = a L := by
    unfold scaledShiftedCoeff
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [Nat.sub_add_cancel hc]
    · intro r hr
      have := Finset.mem_range.mp hr
      simp [zero_pow (show L - (L-c+r) ≠ 0 by omega)]
  have near : ∀ᶠ x : ℝ in 𝓝 0, ∀ c : Fin (L+1), row c x < 0 := by
    apply Filter.eventually_all.mpr
    intro c
    have hc := Nat.le_of_lt_succ c.isLt
    have hc0 : row c 0 = a L := by
      dsimp only [row]
      rw [top c hc, Finset.sum_eq_zero, add_zero]
      intro j hj
      have := Finset.mem_range.mp hj
      simp [vanishes c j (by omega)]
    have cont : Continuous (row c) := by unfold row scaledShiftedCoeff; fun_prop
    exact cont.continuousAt.eventually_lt continuousAt_const (hc0 ▸ haL)
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨ε/2, by positivity, fun x hx hxε => shiftedInterpolation_le_clippedInverseNewton a L x ?_⟩
  intro c hc
  have hrow := hε (y := x) (by rw [Real.dist_0_eq_abs, abs_of_pos hx]; linarith)
    ⟨c, Nat.lt_succ_of_le hc⟩
  apply nonpos_of_mul_nonpos_right _ (pow_pos hx L)
  refine le_trans (le_of_eq ?_) hrow.le
  change x ^ L * shiftedTopExpression a L x c = row c x
  unfold row shiftedTopExpression
  rw [mul_add, Finset.mul_sum, scaledShiftedCoeff_eq a L hx.ne' c (L-c) (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [← scaledShiftedCoeff_eq a L hx.ne' c j (by omega), abs_mul, abs_of_pos (pow_pos hx L)]
  ring
noncomputable def inverseNewtonBound (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1),
    |a j| * |θ⁻¹| ^ j * (L.choose j : ℝ)

theorem inverseNewtonBound_nonneg (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) :
    0 ≤ inverseNewtonBound a L θ := by
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
      (Nat.cast_nonneg _))

theorem abs_clippedInverseNewton_le (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) :
    |clippedInverseNewton a L θ n| ≤ inverseNewtonBound a L θ := by
  by_cases hn : n ≤ L
  · rw [clippedInverseNewton, if_pos hn]
    unfold inverseNewton newtonValue inverseNewtonBound
    calc
      |∑ j ∈ Finset.range (L + 1), a j * (θ⁻¹) ^ j * (n.choose j : ℝ)|
          ≤ ∑ j ∈ Finset.range (L + 1),
            |a j * (θ⁻¹) ^ j * (n.choose j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (n.choose j) : (0 : ℝ) ≤ (n.choose j : ℝ))]
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
        exact_mod_cast Nat.choose_le_choose j hn
  · rw [clippedInverseNewton, if_neg hn, abs_zero]
    exact inverseNewtonBound_nonneg a L θ

end Newton
section ForcedFree
variable {G : Type v} [AddCommGroup G] [DecidableEq G]
noncomputable def fullScore [Fintype G] (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (A S : Finset G) : ℝ :=
  ∑ x : G, clippedInverseNewton a L θ (representationCount A S x)

theorem protectedInputs_subset {A E0 S D : Finset G} (hE0 : E0 ⊆ A) :
    protectedInputs A E0 S D ⊆ A := by
  exact Finset.union_subset hE0 Finset.inter_subset_left

theorem card_aliasInputs_le_sum (A S D : Finset G) :
    (A ∩ (S - D)).card ≤ ∑ s ∈ S, representationCount A D s := by
  classical
  let aliases (s : G) := (D.filter (fun d => s - d ∈ A)).image (fun d => s - d)
  have hsub : A ∩ (S - D) ⊆ S.biUnion aliases := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxSD⟩
    rcases Finset.mem_sub.mp hxSD with ⟨s, hs, d, hd, hsd⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨s, hs, Finset.mem_image.mpr ⟨d, ?_, hsd⟩⟩
    exact Finset.mem_filter.mpr ⟨hd, by simpa only [hsd] using hxA⟩
  calc
    (A ∩ (S - D)).card ≤ (S.biUnion aliases).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S, (aliases s).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ S, representationCount A D s := by
      apply Finset.sum_le_sum
      intro s _
      exact Finset.card_image_le

theorem protectedInputs_eq_clean_union (A E0 S D : Finset G) :
    protectedInputs A E0 S D = E0 ∪ ((A \ E0) ∩ (S - D)) := by
  ext x
  simp only [protectedInputs, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem card_protectedInputs_le (A E0 S D : Finset G) (K : ℕ)
    (hK : ∀ s ∈ S, representationCount (A \ E0) D s ≤ K) :
    (protectedInputs A E0 S D).card ≤ E0.card + K * S.card := by
  rw [protectedInputs_eq_clean_union]
  calc
    (E0 ∪ ((A \ E0) ∩ (S - D))).card ≤ E0.card + ((A \ E0) ∩ (S - D)).card :=
      Finset.card_union_le _ _
    _ ≤ E0.card + ∑ s ∈ S, representationCount (A \ E0) D s :=
      Nat.add_le_add_left (card_aliasInputs_le_sum (A \ E0) S D) _
    _ ≤ E0.card + ∑ _s ∈ S, K :=
      Nat.add_le_add_left (Finset.sum_le_sum hK) _
    _ = E0.card + K * S.card := by simp [Nat.mul_comm]

end ForcedFree
end Green39Submission.ProtectedScores
end
section
namespace Green39Submission
namespace DescriptorPrior
open scoped BigOperators
universe u
variable {V : Type u} [DecidableEq V]
theorem protected_disjoint_freeUniverse (ambient P forbidden : Finset V) :
    Disjoint P (freeUniverse ambient P forbidden) := by
  unfold freeUniverse
  exact Finset.disjoint_left.mpr fun x hx h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
section SourceDescriptor
open scoped Pointwise
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

def sourceConsistent (k : ℕ) (d : Finset G × Finset G × Finset G × Finset G)
    (A : Finset G) : Prop :=
  A ∈ exactSlice Finset.univ k ∧ d.2.2.1 ⊆ A ∧
    Disjoint (A \ d.2.2.1) (sourceForbidden d)

theorem sourceConsistent_protectedInputs (k : ℕ) (A E₀ S D : Finset G)
    (hcard : A.card = k) (hE₀ : E₀ ⊆ A) :
    sourceConsistent k (D, E₀, protectedInputs A E₀ S D, S) A := by
  refine ⟨mem_exactSlice.mpr ⟨Finset.subset_univ _, hcard⟩, ?_, ?_⟩
  · exact Finset.union_subset hE₀ Finset.inter_subset_left
  · apply Finset.disjoint_left.mpr
    intro u hu hforbidden
    rcases Finset.mem_sdiff.mp hu with ⟨huA, huP⟩
    exact huP (Finset.mem_union_right E₀ (Finset.mem_inter.mpr ⟨huA, hforbidden⟩))

theorem sourceForcedSet_protectedInputs {G : Type u} [AddCommGroup G] [DecidableEq G] (A E₀ S D : Finset G) :
    sourceForcedSet (D, E₀, protectedInputs A E₀ S D, S) = (A \ E₀) ∩ (S - D) := by
  ext u
  simp only [sourceForcedSet, protectedInputs, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_inter]
  tauto

theorem sourceConsistent_remainder_mem (k : ℕ)
    (d : Finset G × Finset G × Finset G × Finset G) (A : Finset G)
    (hA : sourceConsistent k d A) : A \ d.2.2.1 ∈ sourcePrior k d := by
  obtain ⟨hcard, hP, hdis⟩ := hA
  apply mem_exactSlice.mpr
  refine ⟨?_, by rw [Finset.card_sdiff_of_subset hP, (mem_exactSlice.mp hcard).2]⟩
  exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, Finset.disjoint_union_right.mpr
    ⟨Finset.sdiff_disjoint, hdis⟩⟩

theorem sourceConsistent_score_input_after_deletion (k : ℕ)
    (d : Finset G × Finset G × Finset G × Finset G) (A E : Finset G)
    (hA : sourceConsistent k d A) (hE₀ : d.2.1 ⊆ d.2.2.1) (hE : E ⊆ A \ d.2.2.1) :
    (A \ d.2.1) \ E = sourceForcedSet d ∪ ((A \ d.2.2.1) \ E) := by
  have hP := hA.2.1
  ext x
  simp only [sourceForcedSet, Finset.mem_union, Finset.mem_sdiff]
  have := @hP x
  have := @hE₀ x
  have h := @hE x
  simp only [Finset.mem_sdiff] at h
  tauto

theorem source_joint_probability_le (k : ℕ)
    (d : Finset G × Finset G × Finset G × Finset G) (hPk : d.2.2.1.card ≤ k)
    (event : Finset G → Prop) :
    uniformProb (exactSlice Finset.univ k)
        (fun A => sourceConsistent k d A ∧ event (A \ d.2.2.1)) ≤
      uniformProb (sourcePrior k d) event := by
  classical
  let P := d.2.2.1
  let sample := exactSlice (Finset.univ : Finset G) k
  let prior := sourcePrior k d
  let joint := fun A => sourceConsistent k d A ∧ event (A \ P)
  have hdis (B) (hB : B ∈ prior) : Disjoint P B :=
    Finset.disjoint_of_subset_right (mem_exactSlice.mp hB).1
      (protected_disjoint_freeUniverse _ _ _)
  have hden : prior.card ≤ sample.card := by
    apply Finset.card_le_card_of_injOn (fun B => P ∪ B)
    · intro B hB
      exact mem_exactSlice.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint (hdis B hB), (mem_exactSlice.mp hB).2]
        exact Nat.add_sub_of_le hPk⟩
    · intro B hB C hC h
      simpa only [Finset.union_sdiff_cancel_left (hdis B hB),
        Finset.union_sdiff_cancel_left (hdis C hC)] using congrArg (· \ P) h
  have hnum : (sample.filter joint).card ≤ (prior.filter event).card := by
    apply Finset.card_le_card_of_injOn (fun A => A \ P)
    · intro A hA
      obtain ⟨hc, he⟩ := (Finset.mem_filter.mp hA).2
      exact Finset.mem_filter.mpr ⟨sourceConsistent_remainder_mem k d A hc, he⟩
    · intro A hA B hB h
      have hPA : P ⊆ A := (Finset.mem_filter.mp hA).2.1.2.1
      have hPB : P ⊆ B := (Finset.mem_filter.mp hB).2.1.2.1
      simpa only [Finset.union_sdiff_of_subset hPA, Finset.union_sdiff_of_subset hPB]
        using congrArg (P ∪ ·) h
  change uniformProb sample joint ≤ uniformProb prior event
  rw [uniformProb_eq_card_filter sample joint, uniformProb_eq_card_filter prior event]
  by_cases hp : prior.card = 0
  · have hz := hnum.trans (Finset.card_filter_le prior event)
    simp_all
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnum) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
        (Nat.cast_le.mpr hden))

end SourceDescriptor
end DescriptorPrior
end Green39Submission
end
section
namespace Green39Submission
namespace DescriptorUnion
open scoped BigOperators
universe u v
section FiniteUnion
variable {α : Type u} {δ : Type v}
theorem probability_le_gate_failure_add_card_mul
    (sample : Finset α) (descriptors : Finset δ)
    (good bad : α → Prop) (joint : δ → α → Prop) (tail : ℝ)
    (hex : ∀ x ∈ sample, good x → bad x → ∃ d ∈ descriptors, joint d x)
    (ht : ∀ d ∈ descriptors, uniformProb sample (joint d) ≤ tail) :
    uniformProb sample bad ≤
      uniformProb sample (fun x => ¬ good x) + (descriptors.card : ℝ) * tail := by
  have h := uniformProb_mono sample bad (fun x => ¬ good x ∨ ∃ d ∈ descriptors, joint d x)
    fun x hx hb => or_iff_not_imp_left.mpr fun h => hex x hx (Classical.not_not.mp h) hb
  refine (h.trans (uniformProb_or_le _ _ _)).trans (add_le_add le_rfl ?_)
  exact (uniformProb_exists_mem_le_sum sample descriptors joint).trans
    ((Finset.sum_le_sum ht).trans_eq (by simp))

end FiniteUnion
end DescriptorUnion
end Green39Submission
end
section
namespace Green39Submission
namespace CanonicalMask
open scoped BigOperators
universe u v w
section Selection
variable {D : Type u} {G : Type v} [DecidableEq G]
def boundedMasks (ambient : Finset G) (allowance : ℕ) : Finset (Finset G) :=
  ambient.powerset.filter (fun Y => Y.card ≤ allowance)

theorem mem_boundedMasks {G : Type v} (ambient Y : Finset G) (allowance : ℕ) :
    Y ∈ boundedMasks ambient allowance ↔ Y ⊆ ambient ∧ Y.card ≤ allowance := by
  simp [boundedMasks]

def Eligible (masks : Finset (Finset G)) (passes : D → Finset G → Prop)
    (d : D) : Prop :=
  ∃ Y ∈ masks, passes d Y

noncomputable def canonical (masks : Finset (Finset G))
    (passes : D → Finset G → Prop) (d : D) : Finset G := by
  classical
  exact if h : Eligible masks passes d then Classical.choose h else ∅

theorem canonical_spec {G : Type v} (masks : Finset (Finset G))
    (passes : D → Finset G → Prop) (d : D) (h : Eligible masks passes d) :
    canonical masks passes d ∈ masks ∧ passes d (canonical masks passes d) := by
  classical
  unfold canonical
  rw [dif_pos h]
  exact Classical.choose_spec h

end Selection
section PriorTests
variable {D : Type u} {G : Type v} {V : Type w} [DecidableEq G]
def passesPriorTests (prior : D → Finset (Finset V))
    (minorant : D → Finset G → Finset V → ℝ)
    (guards : D → Finset G → Prop) (meanFloor : ℝ) (d : D) (Y : Finset G) : Prop :=
  meanFloor ≤ uniformMean (prior d) (minorant d Y) ∧ guards d Y

end PriorTests
end CanonicalMask
end Green39Submission
end
section
namespace Green39Submission
namespace DescriptorCounting
open scoped BigOperators
open CanonicalMask
universe u v
variable {G : Type u} [DecidableEq G]
theorem boundedMasks_card_eq_sum_choose (ambient : Finset G) (h : ℕ) :
    (boundedMasks ambient h).card =
      ∑ j ∈ Finset.range (h + 1), ambient.card.choose j := by
  exact G39Count.card_filter_powerset ambient h

theorem boundedMasks_card_le_power (ambient : Finset G) (h : ℕ) :
    (boundedMasks ambient h).card ≤ (2 * max 1 ambient.card) ^ h := by
  rw [boundedMasks_card_eq_sum_choose]
  exact G39Count.choose_sum_le _ _

def descriptorFamily (ambient : Finset G) (dCap eCap pCap sCap : ℕ) :
    Finset (Finset G × Finset G × Finset G × Finset G) :=
  (boundedMasks ambient dCap).product
    ((boundedMasks ambient eCap).product
      ((boundedMasks ambient pCap).product (boundedMasks ambient sCap)))

theorem mem_descriptorFamily {G : Type u} (ambient D E₀ P S : Finset G) (dCap eCap pCap sCap : ℕ) :
    (D, E₀, P, S) ∈ descriptorFamily ambient dCap eCap pCap sCap ↔
      (D ⊆ ambient ∧ D.card ≤ dCap) ∧
        (E₀ ⊆ ambient ∧ E₀.card ≤ eCap) ∧
          (P ⊆ ambient ∧ P.card ≤ pCap) ∧ (S ⊆ ambient ∧ S.card ≤ sCap) := by
  simp [descriptorFamily, mem_boundedMasks]

theorem descriptorFamily_card {G : Type u} (ambient : Finset G) (dCap eCap pCap sCap : ℕ) :
    (descriptorFamily ambient dCap eCap pCap sCap).card =
      (boundedMasks ambient dCap).card *
        ((boundedMasks ambient eCap).card *
          ((boundedMasks ambient pCap).card * (boundedMasks ambient sCap).card)) := by
  simp [descriptorFamily]

theorem descriptorFamily_card_le_power (ambient : Finset G) (dCap eCap pCap sCap : ℕ) :
    (descriptorFamily ambient dCap eCap pCap sCap).card ≤
      (2 * max 1 ambient.card) ^ (dCap + eCap + pCap + sCap) := by
  rw [descriptorFamily_card]
  calc
    (boundedMasks ambient dCap).card *
        ((boundedMasks ambient eCap).card *
          ((boundedMasks ambient pCap).card * (boundedMasks ambient sCap).card)) ≤
        (2 * max 1 ambient.card) ^ dCap *
          ((2 * max 1 ambient.card) ^ eCap *
            ((2 * max 1 ambient.card) ^ pCap * (2 * max 1 ambient.card) ^ sCap)) :=
      Nat.mul_le_mul (boundedMasks_card_le_power ambient dCap)
        (Nat.mul_le_mul (boundedMasks_card_le_power ambient eCap)
          (Nat.mul_le_mul (boundedMasks_card_le_power ambient pCap)
            (boundedMasks_card_le_power ambient sCap)))
    _ = (2 * max 1 ambient.card) ^ (dCap + eCap + pCap + sCap) := by
      simp only [pow_add, mul_assoc]

def protectedDescriptorFamily (ambient : Finset G) (H s : ℕ) :
    Finset (Finset G × Finset G × Finset G × Finset G) :=
  descriptorFamily ambient H (30 * H) (30 * H + 5 * s) s

theorem mem_protectedDescriptorFamily_of_bounds {G : Type u} [DecidableEq G] (ambient D E₀ P S : Finset G) (H s : ℕ)
    (hDU : D ⊆ ambient) (hE₀U : E₀ ⊆ ambient) (hPU : P ⊆ ambient) (hSU : S ⊆ ambient)
    (hD : D.card ≤ H) (hE₀ : E₀.card ≤ 30 * H)
    (hP : P.card ≤ E₀.card + 5 * S.card) (hS : S.card ≤ s) :
    (D, E₀, P, S) ∈ protectedDescriptorFamily ambient H s := by
  apply (mem_descriptorFamily ambient D E₀ P S H (30 * H) (30 * H + 5 * s) s).mpr
  exact ⟨⟨hDU, hD⟩, ⟨hE₀U, hE₀⟩,
    ⟨hPU, hP.trans (Nat.add_le_add hE₀ (Nat.mul_le_mul_left 5 hS))⟩, ⟨hSU, hS⟩⟩

theorem protectedDescriptorFamily_card_le (ambient : Finset G) (H s : ℕ) :
    (protectedDescriptorFamily ambient H s).card ≤
      (2 * max 1 ambient.card) ^ (61 * H + 6 * s) := by
  have hexponent : H + 30 * H + (30 * H + 5 * s) + s = 61 * H + 6 * s := by ring
  simpa only [protectedDescriptorFamily, hexponent] using
    descriptorFamily_card_le_power ambient H (30 * H) (30 * H + 5 * s) s

theorem protectedDescriptorFamily_card_le_ambient_power (ambient : Finset G) (H s : ℕ)
    (hn : 2 ≤ ambient.card) :
    (protectedDescriptorFamily ambient H s).card ≤ ambient.card ^ (122 * H + 12 * s) := by
  have hn1 : 1 ≤ ambient.card := (by decide : 1 ≤ 2).trans hn
  have hbase : 2 * ambient.card ≤ ambient.card ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right ambient.card hn
  calc
    (protectedDescriptorFamily ambient H s).card ≤
        (2 * max 1 ambient.card) ^ (61 * H + 6 * s) :=
      protectedDescriptorFamily_card_le ambient H s
    _ = (2 * ambient.card) ^ (61 * H + 6 * s) := by rw [max_eq_right hn1]
    _ ≤ (ambient.card ^ 2) ^ (61 * H + 6 * s) :=
      pow_le_pow_left' hbase _
    _ = ambient.card ^ (2 * (61 * H + 6 * s)) := (pow_mul _ _ _).symm
    _ = ambient.card ^ (122 * H + 12 * s) := by congr 1; ring

end DescriptorCounting
end Green39Submission
end
section
namespace Green39Submission.Parameters
noncomputable section

def J (p : ℕ) : ℕ := ⌈10000 * Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))⌉₊

def codegreePackingOrder (p : ℕ) : ℕ := (J p - 1) / 6

theorem four_mul_codegreePackingOrder_le (p : ℕ) :
    4 * codegreePackingOrder p ≤ J p := by
  unfold codegreePackingOrder
  omega

end
end Green39Submission.Parameters
end
section
namespace Green39Submission.Asymptotics
open Filter Topology
open Parameters
noncomputable section

theorem prime_val_tendsto_atTop :
    Tendsto (fun p : {p : ℕ // p.Prime} => p.val) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes b
  filter_upwards [eventually_ge_atTop (⟨p, hp⟩ : {p : ℕ // p.Prime})] with q hq
  exact hbp.trans hq

theorem prime_sqrt_tendsto_atTop :
    Tendsto (fun p : {p : ℕ // p.Prime} => Nat.sqrt p.val) atTop atTop :=
  nat_sqrt_tendsto_atTop.comp prime_val_tendsto_atTop

theorem H_one_le {k : ℕ} (hk : 1 ≤ k) : 1 ≤ H k := by
  apply (Nat.one_le_floor_iff _).mpr
  exact Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

theorem half_pow_le_factorial {q : ℕ} (hq : 2 ≤ q) :
    (q / 2) ^ (q / 2) ≤ q.factorial := by
  have hbase : 1 ≤ q / 2 := by omega
  have he : q / 2 ≤ q - q / 2 := by omega
  calc
    (q / 2) ^ (q / 2) ≤ (q / 2) ^ (q - q / 2) := by gcongr
    _ ≤ (q / 2).factorial * (q / 2) ^ (q - q / 2) := by
      simpa only [Nat.succ_eq_add_one, Nat.zero_add, one_mul] using
        Nat.mul_le_mul_right ((q / 2) ^ (q - q / 2))
        (Nat.succ_le_of_lt (Nat.factorial_pos (q / 2)))
    _ ≤ q.factorial := Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self q 2)

theorem codegree_order_lower {p : ℕ}
    (ht : 1 ≤ Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) :
    1000 * (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) ≤
      (codegreePackingOrder p : ℝ) := by
  have hJ : 10000 * Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) ≤ (J p : ℝ) :=
    Nat.le_ceil _
  have hn : J p ≤ 6 * codegreePackingOrder p + 6 := by
    unfold codegreePackingOrder
    omega
  have hn' : (J p : ℝ) ≤ 6 * (codegreePackingOrder p : ℝ) + 6 := by exact_mod_cast hn
  rw [mul_div_assoc] at hJ
  linarith

theorem factorial_tail_of_log_conditions {p q : ℕ} (hp : 2 ≤ p)
    (hx : 1 ≤ Real.log (p : ℝ))
    (hy : 1 ≤ Real.log (Real.log (p : ℝ)))
    (hsmall : Real.log (Real.log (p : ℝ)) ≤ (Real.log (p : ℝ)) ^ (1 / 2 : ℝ))
    (hq : 1000 * (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) ≤ (q : ℝ)) :
    (p : ℝ) / (q.factorial : ℝ) ≤ (p : ℝ) ^ (-100 : ℝ) := by
  let x : ℝ := Real.log (p : ℝ)
  let y : ℝ := Real.log x
  let m : ℕ := q / 2
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have ht : 1 ≤ x / y := by
    apply (one_le_div hy0).mpr
    have := Real.log_le_sub_one_of_pos hx0
    dsimp [y]
    linarith
  have hq2 : 2 ≤ q := by
    have : (2 : ℝ) ≤ q := by change 1000 * (x / y) ≤ (q : ℝ) at hq; linarith
    exact_mod_cast this
  have hqm : q ≤ 4 * m := by dsimp [m]; omega
  have hqm' : (q : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hqm
  have hm_lower : 250 * (x / y) ≤ (m : ℝ) := by
    change 1000 * (x / y) ≤ (q : ℝ) at hq
    linarith
  have hsqrt0 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsquare : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have htsqrt : x ^ (1 / 2 : ℝ) ≤ x / y := by
    apply (le_div_iff₀ hy0).mpr
    calc
      x ^ (1 / 2 : ℝ) * y ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hsmall (le_of_lt hsqrt0)
      _ = x := hsquare
  have hm_sqrt : x ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := hsqrt0.trans_le hm_sqrt
  have hlogm : y / 2 ≤ Real.log (m : ℝ) := by
    have hh := Real.log_le_log hsqrt0 hm_sqrt
    rw [Real.log_rpow hx0] at hh
    dsimp [y]
    linarith
  have hfac0 : 0 < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hpow : (m : ℝ) ^ m ≤ (q.factorial : ℝ) := by
    exact_mod_cast half_pow_le_factorial hq2
  have hlogfac : (m : ℝ) * Real.log (m : ℝ) ≤ Real.log (q.factorial : ℝ) := by
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos hm0 _) hpow
  have hprod : 125 * x ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc
      125 * x = (250 * (x / y)) * (y / 2) := by field_simp [hy0.ne']; ring
      _ ≤ (m : ℝ) * Real.log (m : ℝ) :=
        mul_le_mul hm_lower hlogm (by positivity) (Nat.cast_nonneg _)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hp)
  have hfac : (p : ℝ) ^ (101 : ℕ) ≤ (q.factorial : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos hp0 _) hfac0).mp
    rw [Real.log_pow]
    change (101 : ℝ) * x ≤ Real.log (q.factorial : ℝ)
    linarith
  calc
    (p : ℝ) / (q.factorial : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ (101 : ℕ) :=
      div_le_div_of_nonneg_left (le_of_lt hp0) (pow_pos hp0 _) hfac
    _ = (p : ℝ) ^ (-100 : ℝ) := by
      have he := (Real.rpow_sub hp0 (1 : ℝ) (101 : ℝ)).symm
      norm_num only [Real.rpow_one, Real.rpow_natCast, sub_eq_add_neg] at he
      simpa using he

theorem eventually_codegree_factorial_tail : ∀ᶠ p : ℕ in atTop,
    (p : ℝ) / ((codegreePackingOrder p).factorial : ℝ) ≤ (p : ℝ) ^ (-100 : ℝ) := by
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hratio : Tendsto (fun p : ℕ =>
      Real.log (Real.log (p : ℝ)) / (Real.log (p : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hlog
  have hratio_lt : ∀ᶠ p : ℕ in atTop,
      Real.log (Real.log (p : ℝ)) / (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) < 1 :=
    (tendsto_order.1 hratio).2 1 (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop 1, hratio_lt] with p hp hx hy hr
  have hx0 : 0 < Real.log (p : ℝ) := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < Real.log (Real.log (p : ℝ)) := lt_of_lt_of_le zero_lt_one hy
  have ht : 1 ≤ Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) := by
    apply (one_le_div hy0).mpr
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have hsmall : Real.log (Real.log (p : ℝ)) ≤ (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) :=
    (div_lt_one (Real.rpow_pos_of_pos hx0 _)).mp hr |>.le
  exact factorial_tail_of_log_conditions hp hx hy hsmall (codegree_order_lower ht)

theorem multiplicity_factorial_lower_sharp (h : ℕ) :
    (h : ℝ) ^ (4 * h) ≤ ((5 * h).factorial : ℝ) := by
  have hn : h ^ (4 * h) ≤ (5 * h).factorial := by
    calc
      h ^ (4 * h) ≤ h.factorial * h ^ (4 * h) := by
        simpa only [Nat.succ_eq_add_one, Nat.zero_add, one_mul] using
          Nat.mul_le_mul_right (h ^ (4 * h))
          (Nat.succ_le_of_lt (Nat.factorial_pos h))
      _ ≤ (5 * h).factorial := by
        simpa only [show 5 * h - h = 4 * h by omega] using
          Nat.factorial_mul_pow_sub_le_factorial (show h ≤ 5 * h by omega)
  exact_mod_cast hn

theorem multiplicity_base_bound_sharp {k v : ℝ} (hk : 1 ≤ k) (hv : 0 ≤ v)
    (hcap : v ≤ k ^ (5 / 8 : ℝ)) : v ^ (26 : ℕ) / (8 * k ^ (18 : ℕ)) ≤ k ^ (-1 : ℝ) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  calc
    v ^ (26 : ℕ) / (8 * k ^ (18 : ℕ))
        ≤ (k ^ (5 / 8 : ℝ)) ^ (26 : ℕ) / (8 * k ^ (18 : ℕ)) := by gcongr
    _ = k ^ (-7 / 4 : ℝ) / 8 := by
      rw [← Real.rpow_mul_natCast hk0.le, ← Real.rpow_natCast k 18]
      calc
        _ = (k ^ ((5 / 8 : ℝ) * 26) / k ^ (18 : ℝ)) / 8 := by
          simp only [div_div, mul_comm, Nat.cast_ofNat]
        _ = _ := by rw [← Real.rpow_sub hk0]; norm_num
    _ ≤ k ^ (-7 / 4 : ℝ) := div_le_self (Real.rpow_nonneg hk0.le _) (by norm_num)
    _ ≤ k ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

theorem multiplicity_numeric_tail_sharp {k μ : ℝ} {h : ℕ}
    (hk : 1 ≤ k) (hh : 0 < h) (hcap : (h : ℝ) ≤ k ^ (5 / 8 : ℝ))
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ (h : ℝ) ^ (6 : ℕ) / (2 * k ^ (4 : ℕ))) :
    (4 * k ^ (2 : ℕ)) ^ h * μ ^ (5 * h) / ((5 * h).factorial : ℝ) ≤
      k ^ (-(h : ℝ)) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast hh
  have hfactorial := multiplicity_factorial_lower_sharp h
  have hbase : 0 ≤ 4 * k ^ (2 : ℕ) := by positivity
  calc
    (4 * k ^ (2 : ℕ)) ^ h * μ ^ (5 * h) / ((5 * h).factorial : ℝ)
        ≤ (4 * k ^ (2 : ℕ)) ^ h * μ ^ (5 * h) / (h : ℝ) ^ (4 * h) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hbase _) (pow_nonneg hμ0 _))
            (pow_pos hh0 _) hfactorial
    _ ≤ (4 * k ^ (2 : ℕ)) ^ h *
          ((h : ℝ) ^ (6 : ℕ) / (2 * k ^ (4 : ℕ))) ^ (5 * h) / (h : ℝ) ^ (4 * h) := by
          gcongr
    _ = ((h : ℝ) ^ (26 : ℕ) / (8 * k ^ (18 : ℕ))) ^ h := by
      rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]
      congr 1
      field_simp [hk0.ne', hh0.ne']
      ring
    _ ≤ (k ^ (-1 : ℝ)) ^ h := by
      gcongr
      exact multiplicity_base_bound_sharp hk hh0.le hcap
    _ = k ^ (-(h : ℝ)) := by
      rw [← Real.rpow_mul_natCast hk0.le]
      congr 1
      ring

def multiplicityFailure (k : ℕ) : ℝ := (k : ℝ) ^ (-(H k : ℝ))

theorem multiplicity_failure_tendsto_zero : Tendsto multiplicityFailure atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (nat_rpow_tendsto_zero (by norm_num : (-1 : ℝ) < 0))
  · exact Eventually.of_forall fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hH : (1 : ℝ) ≤ H k := by exact_mod_cast H_one_le hk
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)

theorem codegree_failure_tendsto_zero :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (-100 : ℝ)) atTop (𝓝 0) :=
  nat_rpow_tendsto_zero (by norm_num)

end
end Green39Submission.Asymptotics
end
section
namespace Green39Submission.CodegreeMultiplicityTail
open scoped BigOperators
open Filter Topology
open CodegreeMultiplicity
universe u
section Finite
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem uniformMultiplicityCleanup_six_failure_le
    (k : ℕ) (hkone : 1 ≤ k) (hk : k ≤ Fintype.card G)
    (hksq : k ^ 2 ≤ Fintype.card G) (hNupper : Fintype.card G ≤ 2 * k ^ 2) :
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ UniformMultiplicityCleanup A 6
          (30 * Parameters.H k) (Parameters.H k)) ≤
      (k : ℝ) ^ (-(Parameters.H k : ℝ)) := by
  classical
  let h := Parameters.H k
  let μ : ℝ := (Fintype.card G : ℝ) * (h.choose 6 : ℝ) *
    DisjointSupport.fallingRatio (Fintype.card G) k 6
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hkone
  have hh : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (Asymptotics.H_one_le hkone)
  have hcap : (h : ℝ) ≤ (k : ℝ) ^ (5 / 8 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hμ0 : 0 ≤ μ :=
    mul_nonneg (by positivity) (DisjointSupport.fallingRatio_nonneg _ _ _)
  have hμ : μ ≤ (h : ℝ) ^ 6 / (2 * (k : ℝ) ^ 4) :=
    multiplicityMean_six_le_half (Fintype.card G) k h hkpos hk hksq
  have hNR : (Fintype.card G : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    exact_mod_cast hNupper
  have hdesc :
      (∑ a ∈ Finset.range (h + 1), ((Fintype.card G).choose a : ℝ)) ≤
        (4 * (k : ℝ) ^ 2) ^ h := by
    calc
      (∑ a ∈ Finset.range (h + 1), ((Fintype.card G).choose a : ℝ)) ≤
          ((2 : ℝ) * (Fintype.card G : ℝ)) ^ h :=
        centerDescriptorCount_le (Fintype.card G) h (Fintype.card_pos (α := G))
      _ ≤ (4 * (k : ℝ) ^ 2) ^ h :=
        pow_le_pow_left₀ (by positivity) (by linarith) h
  have hfinite := uniformMultiplicityCleanup_failure_le
    (G := G) k 6 (5 * h) h hk (by norm_num)
  have hbudget : 6 * (5 * h) = 30 * h := by omega
  rw [hbudget] at hfinite
  calc
    uniformProb (exactSlice (Finset.univ : Finset G) k)
        (fun A => ¬ UniformMultiplicityCleanup A 6 (30 * Parameters.H k)
          (Parameters.H k)) ≤
        (∑ a ∈ Finset.range (h + 1), ((Fintype.card G).choose a : ℝ)) *
          μ ^ (5 * h) / ((5 * h).factorial : ℝ) := hfinite
    _ ≤ (4 * (k : ℝ) ^ 2) ^ h * μ ^ (5 * h) / ((5 * h).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdesc (pow_nonneg hμ0 _)) (Nat.cast_nonneg _)
    _ ≤ (k : ℝ) ^ (-(h : ℝ)) :=
      Asymptotics.multiplicity_numeric_tail_sharp
        (by exact_mod_cast hkone) hh hcap hμ0 hμ

end Finite
noncomputable def primeCodegreeFailure (p : PrimeIndex) : ℝ :=
  uniformProb
    (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (fun A => ¬ NonzeroCodegreeBound A (Parameters.J (p : ℕ)))

noncomputable def primeMultiplicityFailure (p : PrimeIndex) : ℝ :=
  uniformProb
    (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (fun A => ¬ UniformMultiplicityCleanup A 6
      (30 * Parameters.H (Nat.sqrt (p : ℕ))) (Parameters.H (Nat.sqrt (p : ℕ))))

noncomputable def primeCommonInputFailure (p : PrimeIndex) : ℝ :=
  uniformProb
    (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (fun A => ¬ (NonzeroCodegreeBound A (Parameters.J (p : ℕ)) ∧
      UniformMultiplicityCleanup A 6 (30 * Parameters.H (Nat.sqrt (p : ℕ)))
        (Parameters.H (Nat.sqrt (p : ℕ)))))

theorem primeCodegreeFailure_le_factorial (p : PrimeIndex) :
    primeCodegreeFailure p ≤
      ((p : ℕ) : ℝ) / ((Parameters.codegreePackingOrder (p : ℕ)).factorial : ℝ) := by
  unfold primeCodegreeFailure
  have h := nonzeroCodegreeBound_failure_le (G := ZMod (p : ℕ))
    (Nat.sqrt (p : ℕ)) (Parameters.J (p : ℕ))
    (Parameters.codegreePackingOrder (p : ℕ))
    (by simpa only [ZMod.card] using Nat.sqrt_le_self (p : ℕ))
    (by simpa only [ZMod.card] using Nat.sqrt_le' (p : ℕ))
    (Parameters.four_mul_codegreePackingOrder_le (p : ℕ))
  simpa only [ZMod.card] using h

theorem primeMultiplicityFailure_le (p : PrimeIndex) (hk : 3 ≤ Nat.sqrt (p : ℕ)) :
    primeMultiplicityFailure p ≤ Asymptotics.multiplicityFailure (Nat.sqrt (p : ℕ)) := by
  unfold primeMultiplicityFailure Asymptotics.multiplicityFailure
  apply uniformMultiplicityCleanup_six_failure_le
  · omega
  · simpa only [ZMod.card] using Nat.sqrt_le_self (p : ℕ)
  · simpa only [ZMod.card] using Nat.sqrt_le' (p : ℕ)
  · have hs := Nat.lt_succ_sqrt' (p : ℕ)
    have hm := Nat.mul_le_mul_left (Nat.sqrt (p : ℕ)) hk
    have hupper : (p : ℕ) ≤ 2 * (Nat.sqrt (p : ℕ)) ^ 2 := by nlinarith
    simpa only [ZMod.card] using hupper

theorem eventually_primeCodegreeFailure_le :
    ∀ᶠ p : PrimeIndex in atTop,
      primeCodegreeFailure p ≤ ((p : ℕ) : ℝ) ^ (-100 : ℝ) := by
  have htail := Asymptotics.prime_val_tendsto_atTop.eventually
    Asymptotics.eventually_codegree_factorial_tail
  filter_upwards [htail] with p hp
  exact (primeCodegreeFailure_le_factorial p).trans hp

theorem eventually_primeMultiplicityFailure_le :
    ∀ᶠ p : PrimeIndex in atTop,
      primeMultiplicityFailure p ≤ Asymptotics.multiplicityFailure (Nat.sqrt (p : ℕ)) := by
  filter_upwards [Asymptotics.prime_sqrt_tendsto_atTop.eventually_ge_atTop 3] with p hp
  exact primeMultiplicityFailure_le p hp

theorem primeCommonInputFailure_le (p : PrimeIndex) :
    primeCommonInputFailure p ≤ primeCodegreeFailure p + primeMultiplicityFailure p := (uniformProb_mono _ _ _ (fun _ _ => not_and_or.mp)).trans (uniformProb_or_le _ _ _)

theorem eventually_primeCommonInputFailure_le :
    ∀ᶠ p : PrimeIndex in atTop,
      primeCommonInputFailure p ≤ ((p : ℕ) : ℝ) ^ (-100 : ℝ) +
        Asymptotics.multiplicityFailure (Nat.sqrt (p : ℕ)) := by
  filter_upwards [eventually_primeCodegreeFailure_le,
    eventually_primeMultiplicityFailure_le] with p hc hm
  exact (primeCommonInputFailure_le p).trans (add_le_add hc hm)

theorem primeCommonInputFailure_tendsto_zero :
    Tendsto primeCommonInputFailure atTop (𝓝 (0 : ℝ)) := by
  have hupper : Tendsto
      (fun p : PrimeIndex => ((p : ℕ) : ℝ) ^ (-100 : ℝ) +
        Asymptotics.multiplicityFailure (Nat.sqrt (p : ℕ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_add] using
      ((Asymptotics.codegree_failure_tendsto_zero.comp
        Asymptotics.prime_val_tendsto_atTop).add
        (Asymptotics.multiplicity_failure_tendsto_zero.comp
          Asymptotics.prime_sqrt_tendsto_atTop))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall (fun p => uniformProb_nonneg _ _)
  · exact eventually_primeCommonInputFailure_le

end Green39Submission.CodegreeMultiplicityTail
end
section
namespace Green39Submission
namespace WeightedCleanup
open scoped BigOperators FinsetFamily
universe u v
open SourceProbability
section LaplaceCalculus
variable {α : Type u} [DecidableEq α]

theorem bernoulliMean_sub (U : Finset α) (θ : ℝ) (f g : Finset α → ℝ) :
    bernoulliMean U θ (fun B => f B - g B) = bernoulliMean U θ f - bernoulliMean U θ g := by
  simp only [bernoulliMean, mul_sub, Finset.sum_sub_distrib]
theorem hasDerivAt_bernoulliLaplace (U : Finset α) (θ : ℝ)
    (Y : Finset α → ℝ) (s : ℝ) :
    HasDerivAt
      (fun t => bernoulliMean U θ (fun B => Real.exp (-t * Y B)))
      (-bernoulliMean U θ (fun B => Y B * Real.exp (-s * Y B))) s := by
  have hterm (B : Finset α) :
      HasDerivAt (fun t => bernoulliWeight U B θ * Real.exp (-t * Y B))
        (-(bernoulliWeight U B θ * (Y B * Real.exp (-s * Y B)))) s := by
    convert! (((hasDerivAt_id s).neg.mul_const (Y B)).exp).const_mul
      (bernoulliWeight U B θ) using 1; simp [mul_comm]
  simpa only [bernoulliMean, Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (fun B (_ : B ∈ U.powerset) => hterm B))

theorem bernoulliLaplace_le_of_tilted
    (U : Finset α) (θ : ℝ) (Y : Finset α → ℝ) (μ Δ : ℝ)
    (htilt : ∀ s, 0 ≤ s →
      (μ - s * Δ) * bernoulliMean U θ (fun B => Real.exp (-s * Y B)) ≤
        bernoulliMean U θ (fun B => Y B * Real.exp (-s * Y B)))
    {s : ℝ} (hs : 0 ≤ s) :
    bernoulliMean U θ (fun B => Real.exp (-s * Y B)) ≤
      Real.exp (-s * μ + s ^ 2 * Δ / 2) := by
  let L : ℝ → ℝ := fun t => bernoulliMean U θ (fun B => Real.exp (-t * Y B))
  let Q : ℝ → ℝ := fun t => t * μ - t ^ 2 * Δ / 2
  let H : ℝ → ℝ := fun t => L t * Real.exp (Q t)
  let D : ℝ → ℝ := fun t =>
    ((μ - t * Δ) * L t -
      bernoulliMean U θ (fun B => Y B * Real.exp (-t * Y B))) * Real.exp (Q t)
  have hH (t : ℝ) : HasDerivAt H (D t) t := by
    have hL := hasDerivAt_bernoulliLaplace U θ Y t
    have hQ : HasDerivAt Q (μ - t * Δ) t := by
      convert! ((hasDerivAt_id t).mul_const μ).sub
        ((((hasDerivAt_id t).pow 2).mul_const Δ).div_const 2) using 1
      simp [mul_comm]; ring
    convert! hL.mul hQ.exp using 1; simp [D, L, mul_comm]; ring
  have hanti : AntitoneOn H (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hH t).continuousAt.continuousWithinAt)
      (fun t _ => (hH t).hasDerivWithinAt)
    intro t ht
    have ht₀ : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (htilt t ht₀)) (Real.exp_nonneg _)
  have hH0 : H 0 = 1 := by
    simp [H, L, Q, bernoulliMean_one]
  have hbound : L s * Real.exp (Q s) ≤ 1 := by
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    simpa only [hH0] using h
  calc
    _ ≤ 1 / Real.exp (Q s) := (le_div_iff₀ (Real.exp_pos _)).mpr hbound
    _ = _ := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp [Q]
      ring

theorem bernoulli_lower_tail_of_laplace
    (U : Finset α) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (Y : Finset α → ℝ) (μ Δ t : ℝ) (hΔ : 0 < Δ) (ht : 0 < t)
    (hLaplace : ∀ s, 0 ≤ s →
      bernoulliMean U θ (fun B => Real.exp (-s * Y B)) ≤
        Real.exp (-s * μ + s ^ 2 * Δ / 2)) :
    bernoulliMean U θ (fun B => if Y B ≤ μ - t then 1 else 0) ≤
      Real.exp (-(t ^ 2) / (2 * Δ)) := by
  classical
  let s : ℝ := t / Δ
  have hs : 0 ≤ s := (div_pos ht hΔ).le
  have hpoint (B : Finset α) :
      Real.exp (-s * (μ - t)) * (if Y B ≤ μ - t then 1 else 0) ≤
        Real.exp (-s * Y B) := by
    split_ifs with hB
    · simp only [mul_one]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hB (neg_nonpos.mpr hs)
    · simpa using Real.exp_nonneg (-s * Y B)
  have hmean := bernoulliMean_mono U hθ₀ hθ₁ (fun B _ => hpoint B)
  rw [bernoulliMean_const_mul] at hmean
  have hbound := hmean.trans (hLaplace s hs)
  have hratio :
      bernoulliMean U θ (fun B => if Y B ≤ μ - t then 1 else 0) ≤
        Real.exp (-s * μ + s ^ 2 * Δ / 2) / Real.exp (-s * (μ - t)) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simpa only [mul_comm] using hbound
  calc
    _ ≤ _ := hratio
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [s]
      field_simp
      ring

end LaplaceCalculus
section WeightedContainment
variable {α : Type u} {ι : Type v} [DecidableEq α]
noncomputable def monomial (S B : Finset α) : ℝ := if S ⊆ B then 1 else 0

theorem mean_forced {U S : Finset α} (hSU : S ⊆ U) (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean U θ (fun B => monomial S B * f B) =
      θ ^ S.card * bernoulliMean U θ (fun B => f (B ∪ S)) := by
  have h := bernoulliMean_containing_independent hSU θ (fun C => f (C ∪ S))
  simp only [Finset.sdiff_union_self_eq_union] at h
  rw [← h]
  apply bernoulliMean_congr
  intro B _
  by_cases hB : S ⊆ B
  · simp [monomial, hB, Finset.union_eq_left.mpr hB]
  · simp [monomial, hB]

theorem mean_monomial_antitone {U S : Finset α} (hSU : S ⊆ U)
    {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {f : Finset α → ℝ} (hf : Antitone f) :
    bernoulliMean U θ (fun B => monomial S B * f B) ≤ θ ^ S.card * bernoulliMean U θ f := by
  rw [mean_forced hSU]
  exact mul_le_mul_of_nonneg_left (bernoulliMean_mono U h₀ h₁
    fun _ _ => hf Finset.subset_union_left) (pow_nonneg h₀ _)

theorem containmentSum_eq_monomials (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (B : Finset α) :
    containmentSum I support weight B = ∑ i ∈ I, weight i * monomial (support i) B := by
  unfold containmentSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : support i ⊆ B <;> simp [monomial, h]

theorem mean_containment_mul (U : Finset α) (θ : ℝ) (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) (f : Finset α → ℝ) :
    bernoulliMean U θ (fun B => containmentSum I support weight B * f B) =
      ∑ i ∈ I, weight i * bernoulliMean U θ (fun B => monomial (support i) B * f B) := by
  simp only [containmentSum_eq_monomials, Finset.sum_mul, mul_assoc, bernoulliMean_sum,
    bernoulliMean_const_mul]

theorem bernoulliMean_containmentSum (U : Finset α) (θ : ℝ)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) :
    bernoulliMean U θ (containmentSum I support weight) =
      ∑ i ∈ I, weight i * θ ^ (support i).card := by
  have h := mean_containment_mul U θ I support weight (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun i hi => congrArg (weight i * ·) (bernoulliMean_selected (hsub i hi) θ)
noncomputable def localOverlap (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (θ : ℝ) (S : Finset α) : ℝ := by
  classical
  exact ∑ j ∈ I.filter (fun j => ¬ Disjoint S (support j)),
    weight j * θ ^ (S ∪ support j).card

noncomputable def weightedOverlap (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (θ : ℝ) : ℝ :=
  ∑ i ∈ I, weight i * localOverlap I support weight θ (support i)

theorem containment_tilted_component
    (U : Finset α) {θ s : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (hs : 0 ≤ s)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (S : Finset α) (hS : S ⊆ U) :
    (θ ^ S.card - s * localOverlap I support weight θ S) *
        bernoulliMean U θ (fun B => Real.exp (-s * containmentSum I support weight B)) ≤
      bernoulliMean U θ (fun B =>
        monomial S B * Real.exp (-s * containmentSum I support weight B)) := by
  classical
  let Y := containmentSum I support weight
  let F := fun B => Real.exp (-s * Y B)
  let J := I.filter (fun j => ¬ Disjoint S (support j))
  let Z := containmentSum J (fun j => support j \ S) weight
  have hF : Antitone F := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (DisjointSupport.containmentSum_mono I support weight hw h) (neg_nonpos.mpr hs))
  have increase (B : Finset α) : Y (B ∪ S) ≤ Y B + Z B := by
    simp only [Y, Z, J, containmentSum, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : support j ⊆ B ∪ S
    · have hd : support j \ S ⊆ B := fun x hx =>
        (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hx).1)).resolve_right (Finset.mem_sdiff.mp hx).2
      by_cases dis : Disjoint S (support j)
      · have hB : support j ⊆ B := by simpa only [Finset.sdiff_eq_self_of_disjoint dis.symm] using hd
        simp [dis, h, hB]
      · simp only [dis, not_false_eq_true, h, hd, if_true]
        split_ifs <;> linarith [hw j hj]
    · simp only [if_neg h]
      split_ifs <;> linarith [hw j hj]
  have cross : θ ^ S.card * bernoulliMean U θ (fun B => Z B * F B) ≤
      localOverlap I support weight θ S * bernoulliMean U θ F := by
    rw [show Z = containmentSum J (fun j => support j \ S) weight from rfl, mean_containment_mul]
    unfold localOverlap
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hji := (Finset.mem_filter.mp hj).1
    have h := mean_monomial_antitone (Finset.sdiff_subset.trans (hsub j hji) :
      support j \ S ⊆ U) h₀ h₁ hF
    have hp : θ ^ S.card * θ ^ (support j \ S).card = θ ^ (S ∪ support j).card := by
      rw [← pow_add, add_comm, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_self_eq_union, Finset.union_comm]
    calc
      _ = weight j * (θ ^ S.card * _) := by ring
      _ ≤ weight j * (θ ^ S.card * (θ ^ (support j \ S).card * bernoulliMean U θ F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg h₀ _)) (hw j hji)
      _ = _ := by rw [← mul_assoc (θ ^ S.card), hp]; ring
  have pointwise (B : Finset α) : F B - s * (Z B * F B) ≤ F (B ∪ S) := by
    calc
      _ = F B * (1 - s * Z B) := by ring
      _ ≤ F B * Real.exp (-(s * Z B)) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_nonneg _)
      _ = Real.exp (-s * (Y B + Z B)) := by dsimp [F]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (increase B) (neg_nonpos.mpr hs))
  have h := bernoulliMean_mono U h₀ h₁ (fun B _ => pointwise B)
  rw [bernoulliMean_sub, bernoulliMean_const_mul] at h
  change _ * bernoulliMean U θ F ≤ bernoulliMean U θ (fun B => monomial S B * F B)
  rw [mean_forced hS]
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg h₀ S.card),
    mul_le_mul_of_nonneg_left cross hs]

theorem containment_tilted
    (U : Finset α) {θ s : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (hs : 0 ≤ s)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i) :
    (bernoulliMean U θ (containmentSum I support weight) - s * weightedOverlap I support weight θ) *
        bernoulliMean U θ (fun B => Real.exp (-s * containmentSum I support weight B)) ≤
      bernoulliMean U θ (fun B => containmentSum I support weight B *
        Real.exp (-s * containmentSum I support weight B)) := by
  rw [mean_containment_mul, bernoulliMean_containmentSum U θ I support weight hsub]
  simp only [weightedOverlap, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  convert mul_le_mul_of_nonneg_left
    (containment_tilted_component U h₀ h₁ hs I support weight hsub hw _ (hsub i hi)) (hw i hi)
    using 1
  ring
theorem weighted_laplace_bound
    (U : Finset α) {θ s : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hs : 0 ≤ s)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i) :
    bernoulliMean U θ (fun B => Real.exp (-s * containmentSum I support weight B)) ≤
      Real.exp (-s * bernoulliMean U θ (containmentSum I support weight) +
        s ^ 2 * weightedOverlap I support weight θ / 2) := by
  apply bernoulliLaplace_le_of_tilted
      U θ (containmentSum I support weight)
      (bernoulliMean U θ (containmentSum I support weight))
      (weightedOverlap I support weight θ) ?_ hs
  intro t ht
  exact containment_tilted U hθ₀ hθ₁ ht I support weight hsub hw

theorem weighted_lower_tail
    (U : Finset α) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (D t : ℝ) (hD : 0 < D) (ht : 0 < t)
    (hoverlap : weightedOverlap I support weight θ ≤ D) :
    bernoulliMean U θ (fun B => if containmentSum I support weight B ≤
        bernoulliMean U θ (containmentSum I support weight) - t then 1 else 0) ≤
      Real.exp (-(t ^ 2) / (2 * D)) := by
  apply bernoulli_lower_tail_of_laplace U hθ₀ hθ₁
      (containmentSum I support weight)
      (bernoulliMean U θ (containmentSum I support weight)) D t hD ht
  intro s hs
  refine (weighted_laplace_bound U hθ₀ hθ₁ hs I support weight hsub hw).trans ?_
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hoverlap (sq_nonneg s)
  linarith

end WeightedContainment
end WeightedCleanup
end Green39Submission
end
section
namespace Green39Submission.WeightedCleanup
open scoped BigOperators
section BinomialMode
def binomialNumerator (N m j : ℕ) : ℕ :=
  N.choose j * m ^ j * (N - m) ^ (N - j)

theorem binomialNumerator_recurrence (N m j : ℕ) (hj : j < N) :
    binomialNumerator N m (j + 1) * ((j + 1) * (N - m)) =
      binomialNumerator N m j * ((N - j) * m) := by
  have hpow : N - j = (N - (j + 1)) + 1 := by omega
  have hpowers : (N - m) ^ (N - j) =
      (N - m) ^ (N - (j + 1)) * (N - m) := by rw [hpow, pow_succ]
  have hc := Nat.choose_succ_right_eq N j
  unfold binomialNumerator
  rw [pow_succ, hpowers]
  calc
    _ = (N.choose (j + 1) * (j + 1)) * m ^ j * m *
        (N - m) ^ (N - (j + 1)) * (N - m) := by ring
    _ = _ := by rw [hc]; ring

theorem binomialNumerator_max (N m j : ℕ) (hm : m ≤ N) (hj : j ≤ N) :
    binomialNumerator N m j ≤ binomialNumerator N m m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rcases eq_or_lt_of_le hj with rfl | hj
    · rfl
    · simp [binomialNumerator, zero_pow (Nat.sub_pos_of_lt hj).ne']
  let f := binomialNumerator N m
  have cancel (i : ℕ) : 0 < (i+1) * (N-m) := Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hlt)
  rcases le_total j m with hjm | hmj
  · have inc : MonotoneOn f (Set.Iic m) := by
      apply monotoneOn_of_le_succ Set.ordConnected_Iic
      intro i _ _ hi
      have hi' : i+1 ≤ m := hi
      change binomialNumerator N m i ≤ binomialNumerator N m (i+1)
      apply Nat.le_of_mul_le_mul_right _ (cancel i)
      rw [binomialNumerator_recurrence N m i (by omega)]
      apply Nat.mul_le_mul_left
      simpa only [Nat.mul_comm (N-i)] using
        Nat.mul_le_mul hi' (Nat.sub_le_sub_left (Nat.le_of_succ_le hi') N)
    exact inc (Set.mem_Iic.mpr hjm) (Set.mem_Iic.mpr le_rfl) hjm
  · have dec : AntitoneOn f (Set.Icc m N) := by
      apply antitoneOn_of_succ_le Set.ordConnected_Icc
      intro i _ hi hi'
      have hmi : m ≤ i := hi.1
      have hiN : i+1 ≤ N := hi'.2
      change binomialNumerator N m (i+1) ≤ binomialNumerator N m i
      apply Nat.le_of_mul_le_mul_right _ (cancel i)
      rw [binomialNumerator_recurrence N m i (by omega)]
      apply Nat.mul_le_mul_left
      simpa only [Nat.mul_comm (N-i)] using
        Nat.mul_le_mul (hmi.trans (Nat.le_succ _)) (Nat.sub_le_sub_left hmi N)
    exact dec ⟨le_rfl, hm⟩ ⟨hmj, hj⟩ hmj

theorem binomialNumerator_mode_bound (N m : ℕ) (hm : m ≤ N) :
    N ^ N ≤ (N + 1) * binomialNumerator N m m := by
  calc
    _ = ∑ j ∈ Finset.range (N+1), binomialNumerator N m j := by
      simpa only [binomialNumerator, Nat.cast_id, Nat.add_sub_of_le hm, mul_comm, mul_left_comm, mul_assoc]
        using add_pow m (N-m) N
    _ ≤ ∑ _ ∈ Finset.range (N+1), binomialNumerator N m m :=
      Finset.sum_le_sum fun j hj => binomialNumerator_max N m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp
noncomputable def binomialMass (N m j : ℕ) : ℝ :=
  (N.choose j : ℝ) * ((m : ℝ) / N) ^ j * (1 - (m : ℝ) / N) ^ (N - j)

theorem binomial_mode_mass (N m : ℕ) (hm : m ≤ N) :
    1 ≤ ((N + 1 : ℕ) : ℝ) * binomialMass N m m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := Nat.eq_zero_of_le_zero hm
    simp_all [binomialMass]
  have h₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrest : 1 - (m : ℝ)/N = ((N-m : ℕ) : ℝ)/N := by
    rw [Nat.cast_sub hm]
    field_simp
  have hden : (N : ℝ)^m * N^(N-m) = (N : ℝ)^N := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have h : (N : ℝ)^N ≤ ((N+1 : ℕ) : ℝ) * (binomialNumerator N m m : ℝ) := by
    exact_mod_cast binomialNumerator_mode_bound N m hm
  simp only [binomialNumerator, Nat.cast_mul, Nat.cast_pow] at h
  unfold binomialMass
  rw [hrest, div_pow, div_pow]
  field_simp
  nlinarith only [h, hden]
end BinomialMode
end Green39Submission.WeightedCleanup
end
section
namespace Green39Submission.SliceDeletion
open scoped BigOperators Classical
universe u
variable {α : Type u} [DecidableEq α]
theorem uniformProb_exists_le_deletion_le (U : Finset α) (n b : ℕ)
    (bad : Finset α → Prop) (hb : b ≤ n) (hn : n ≤ U.card)
    (hdown : ∀ C B : Finset α, C ⊆ B → bad B → bad C) :
    uniformProb (exactSlice U n) (fun B => ∃ E ⊆ B, E.card ≤ b ∧ bad (B \ E)) ≤
      (n.choose b : ℝ) * uniformProb (exactSlice U (n - b)) bad := by
  classical
  let rows := (exactSlice U (n-b)).filter bad
  have hit := uniformProb_exists_mem_le_sum (exactSlice U n) rows (fun C B => C ⊆ B)
  refine (le_trans (uniformProb_mono _ _ _ ?_) hit).trans_eq ?_
  · rintro B hB ⟨E, hEB, hc, hbad⟩
    obtain ⟨hBU, hBn⟩ := mem_exactSlice.mp hB
    obtain ⟨D, hED, hDB, hD⟩ := Finset.exists_subsuperset_card_eq hEB hc (hBn.symm ▸ hb)
    refine ⟨B \ D, Finset.mem_filter.mpr ⟨mem_exactSlice.mpr ⟨Finset.sdiff_subset.trans hBU,
      by rw [Finset.card_sdiff_of_subset hDB, hBn, hD]⟩,
      hdown _ _ (Finset.sdiff_subset_sdiff_right B hED) hbad⟩, Finset.sdiff_subset⟩
  · have hprob (C) (hC : C ∈ rows) :
        uniformProb (exactSlice U n) (fun B => C ⊆ B) =
        (n.choose b : ℝ) / U.card.choose (n-b) := by
      obtain ⟨hCU, hcard⟩ := mem_exactSlice.mp (Finset.mem_filter.mp hC).1
      rw [DisjointSupport.exactSlice_containment_eq_fallingRatio U C n hCU hn,
        hcard, DisjointSupport.fallingRatio_eq_choose, Nat.choose_symm hb]
    rw [Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul, uniformProb_eq_card_filter,
      card_exactSlice]
    dsimp [rows]
    ring
end Green39Submission.SliceDeletion
end

section
namespace Green39Submission
namespace WeightedCleanup
open scoped BigOperators FinsetFamily
open SourceProbability
universe u v
section ExactSliceTransfer
variable {α : Type u} {ι : Type v} [DecidableEq α]
theorem sliceDensity_nonneg (N m : ℕ) : 0 ≤ (m : ℝ) / N := by positivity

theorem sliceDensity_le_one (N m : ℕ) (hm : m ≤ N) : (m : ℝ) / N ≤ 1 := by
  by_cases hN : N = 0
  · subst N
    simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact (div_le_one hNpos).mpr (by exact_mod_cast hm)

theorem bernoulliMean_card_restrict (U : Finset α) (m : ℕ) (hm : m ≤ U.card)
    (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean U θ (fun B => if B.card = m then f B else 0) =
      ((U.card.choose m : ℝ) * θ ^ m * (1 - θ) ^ (U.card - m)) *
        uniformMean (exactSlice U m) f := by
  classical
  have hc : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  calc
    _ = ∑ B ∈ exactSlice U m, bernoulliWeight U B θ * f B := by
      simp only [bernoulliMean, mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
      rfl
    _ = (θ ^ m * (1 - θ) ^ (U.card - m)) * ∑ B ∈ exactSlice U m, f B := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨hBU, hBm⟩ := mem_exactSlice.mp hB
      simp only [bernoulliWeight, Finset.card_sdiff_of_subset hBU, hBm]
    _ = _ := by
      rw [uniformMean, card_exactSlice]
      field_simp [hc]

theorem bernoulli_slice_event_mass_le (U : Finset α) (m : ℕ) (hm : m ≤ U.card)
    (event : Finset α → Prop) [DecidablePred event] :
    binomialMass U.card m m * uniformProb (exactSlice U m) event ≤
      bernoulliMean U ((m : ℝ) / U.card) (fun B => if event B then 1 else 0) := by
  classical
  let θ : ℝ := (m : ℝ) / U.card
  have hθ₀ : 0 ≤ θ := sliceDensity_nonneg U.card m
  have hθ₁ : θ ≤ 1 := sliceDensity_le_one U.card m hm
  have hrestrict := bernoulliMean_card_restrict U m hm θ
    (fun B => if event B then 1 else 0)
  rw [← uniformProb_eq_uniformMean_indicator] at hrestrict
  have hmono : bernoulliMean U θ
      (fun B => if B.card = m then (if event B then 1 else 0) else 0) ≤
      bernoulliMean U θ (fun B => if event B then 1 else 0) := by
    apply bernoulliMean_mono U hθ₀ hθ₁
    intro B _
    split_ifs <;> norm_num
  rw [hrestrict] at hmono
  exact hmono

theorem exactSlice_probability_le_bernoulli (U : Finset α) (m : ℕ)
    (hm : m ≤ U.card) (event : Finset α → Prop) [DecidablePred event] :
    uniformProb (exactSlice U m) event ≤
      ((U.card + 1 : ℕ) : ℝ) *
        bernoulliMean U ((m : ℝ) / U.card) (fun B => if event B then 1 else 0) := by
  classical
  have hmodes := binomial_mode_mass U.card m hm
  have hP := uniformProb_nonneg (exactSlice U m) event
  have hmass := bernoulli_slice_event_mass_le U m hm event
  calc
    _ = 1 * uniformProb (exactSlice U m) event := by ring
    _ ≤ (((U.card + 1 : ℕ) : ℝ) * binomialMass U.card m m) *
        uniformProb (exactSlice U m) event := mul_le_mul_of_nonneg_right hmodes hP
    _ = ((U.card + 1 : ℕ) : ℝ) *
        (binomialMass U.card m m * uniformProb (exactSlice U m) event) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

theorem exactSlice_mean_le_bernoulli (U : Finset α) (m : ℕ) (hm : m ≤ U.card)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i) :
    uniformMean (exactSlice U m) (containmentSum I support weight) ≤
      bernoulliMean U ((m : ℝ) / U.card) (containmentSum I support weight) := by
  rw [DisjointSupport.uniformMean_containmentSum,
    bernoulliMean_containmentSum U ((m : ℝ) / U.card) I support weight hsub]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (DisjointSupport.exactSlice_containment_le_pow U (support i) m (hsub i hi) hm) (hw i hi)

end ExactSliceTransfer
section PositiveRetention
variable {α : Type u} {ι : Type v} [DecidableEq α]
theorem weightedOverlap_mono_density (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ weight i)
    {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hρθ : ρ ≤ θ) :
    weightedOverlap I support weight ρ ≤ weightedOverlap I support weight θ := by
  classical
  unfold weightedOverlap localOverlap
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (hw j (Finset.mem_filter.mp hj).1)
  exact pow_le_pow_left₀ hρ hρθ _

theorem every_deletion_retention_with_drift
    (U : Finset α) (n b : ℕ) (hnpos : 0 < n) (hb : b ≤ n) (hn : n ≤ U.card)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hsub : ∀ i ∈ I, support i ⊆ U) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (d : ℕ) (hd : ∀ i ∈ I, (support i).card ≤ d)
    (D t : ℝ) (hD : 0 < D) (ht : 0 < t)
    (hoverlap : weightedOverlap I support weight ((n : ℝ) / U.card) ≤ D) :
    uniformProb (exactSlice U n) (fun B => ∃ E ⊆ B, E.card ≤ b ∧
      containmentSum I support weight (B \ E) <
        uniformMean (exactSlice U n) (containmentSum I support weight) -
          (((d : ℝ) * b / n) * uniformMean (exactSlice U n) (containmentSum I support weight) + t)) ≤
      (n.choose b : ℝ) * ((U.card + 1 : ℕ) : ℝ) * Real.exp (-(t ^ 2) / (2 * D)) := by
  classical
  let Y := containmentSum I support weight
  let ρ : ℝ := (n : ℝ) / U.card
  let q : ℝ := (b : ℝ) / n
  let θ : ℝ := ((n-b : ℕ) : ℝ) / U.card
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one (Nat.cast_pos.mpr hnpos)).mpr (Nat.cast_le.mpr hb)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθρ : θ ≤ ρ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have hθ1 := hθρ.trans (sliceDensity_le_one _ _ hn)
  have hscale : θ = (1-q) * ρ := by
    dsimp [θ, q, ρ]
    rw [Nat.cast_sub hb]
    field_simp [Nat.cast_ne_zero.mpr hnpos.ne', Nat.cast_ne_zero.mpr (hnpos.trans_le hn).ne']
  let μ := uniformMean (exactSlice U n) Y
  have drift : (1 - d * q) * μ ≤ bernoulliMean U θ Y := by
    by_cases hsign : 0 ≤ 1 - d * q
    · refine (mul_le_mul_of_nonneg_left (exactSlice_mean_le_bernoulli U n hn I support weight hsub hw) hsign).trans ?_
      simp only [Y, bernoulliMean_containmentSum U _ I support weight hsub, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hdeg : ((support i).card : ℝ) ≤ d := Nat.cast_le.mpr (hd i hi)
      have hpow := one_add_mul_le_pow (a := -q) (by linarith : -2 ≤ -q) (support i).card
      have hcoef : 1 - d * q ≤ (1-q) ^ (support i).card := by
        simp only [← sub_eq_add_neg] at hpow
        linarith [mul_le_mul_of_nonneg_right hdeg hq]
      rw [hscale, mul_pow]
      change _ ≤ weight i * (_ * ρ ^ _)
      calc
        _ = weight i * ((1 - d*q) * ρ ^ (support i).card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hρ _)) (hw i hi)
    · have hY (B) : 0 ≤ Y B := by
        apply Finset.sum_nonneg
        intro i hi
        split_ifs <;> simp_all
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign)
        (uniformMean_nonneg _ _ fun B _ => hY B)).trans
        (bernoulliMean_nonneg U hθ hθ1 fun B _ => hY B)
  let bad := fun B => Y B ≤ bernoulliMean U θ Y - t
  have hdel := SliceDeletion.uniformProb_exists_le_deletion_le U n b bad hb hn
    (fun _ _ hCB hbad => (DisjointSupport.containmentSum_mono I support weight hw hCB).trans hbad)
  have condition := exactSlice_probability_le_bernoulli U (n-b) ((Nat.sub_le _ _).trans hn) bad
  have tail := weighted_lower_tail U hθ hθ1 I support weight hsub hw D t hD ht
    ((weightedOverlap_mono_density I support weight hw hθ hθρ).trans hoverlap)
  rw [mul_assoc]
  refine (le_trans (uniformProb_mono _ _ _ ?_) hdel).trans (mul_le_mul_of_nonneg_left
    (condition.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
  rintro B _ ⟨E, hEB, hc, h⟩
  refine ⟨E, hEB, hc, ?_⟩
  change Y (B \ E) ≤ bernoulliMean U θ Y - t
  change Y (B \ E) < μ - ((d * (b : ℝ) / n) * μ + t) at h
  rw [mul_div_assoc] at h
  change Y (B \ E) < μ - (d * q * μ + t) at h
  linarith
theorem sum_retention_failure_le {κ : Type v}
    (sample : Finset (Finset α)) (blocks : Finset κ) (b : ℕ)
    (Y : κ → Finset α → ℝ) (target : κ → ℝ) :
    uniformProb sample (fun B => ∃ E ⊆ B, E.card ≤ b ∧
        (∑ i ∈ blocks, Y i (B \ E)) < ∑ i ∈ blocks, target i) ≤
      ∑ i ∈ blocks, uniformProb sample
        (fun B => ∃ E ⊆ B, E.card ≤ b ∧ Y i (B \ E) < target i) := by
  refine le_trans ?_ (uniformProb_exists_mem_le_sum sample blocks
    (fun i B => ∃ E ⊆ B, E.card ≤ b ∧ Y i (B \ E) < target i))
  apply uniformProb_mono
  intro B _ hB
  obtain ⟨E, hEB, hcard, hsum⟩ := hB
  obtain ⟨i, hi, hvalue⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨i, hi, E, hEB, hcard, hvalue⟩

end PositiveRetention
section NegativeRate
theorem deletion_ratio_pow_le_exp_of_mean_le (μ M a : ℝ) (r : ℕ)
    (hμ : 0 ≤ μ) (hM : μ ≤ M) (ha : 0 < a) :
    (μ / (μ + a)) ^ r ≤ Real.exp (-(r : ℝ) * a / (M + a)) := by
  have hden := add_pos_of_nonneg_of_pos hμ ha
  have hratio : μ / (μ+a) = 1 - a / (μ+a) := by field_simp; ring
  have hbase : μ / (μ+a) ≤ Real.exp (-(a / (M+a))) := by
    rw [hratio]
    exact (sub_le_sub_left (div_le_div_of_nonneg_left ha.le hden (by linarith : μ+a ≤ M+a)) 1).trans
      (Real.one_sub_le_exp_neg _)
  refine (pow_le_pow_left₀ (div_nonneg hμ hden.le) hbase r).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring
end NegativeRate

end WeightedCleanup
end Green39Submission
end
section
namespace Green39Submission
namespace SourceCanonicalMask
open scoped BigOperators Pointwise
open DescriptorPrior CanonicalMask
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]
def forcedSources (d : Finset G × Finset G × Finset G × Finset G) (x : G) : Finset G :=
  d.2.2.2.filter (fun t => x - t ∈ sourceForcedSet d)

noncomputable def loopTargets (d : Finset G × Finset G × Finset G × Finset G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => ∃ t ∈ forcedSources d x, t + t - x ∈ d.1)

noncomputable def wedgeTargets (d : Finset G × Finset G × Finset G × Finset G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x =>
    ∃ t ∈ forcedSources d x, ∃ q ∈ forcedSources d x, ∃ r ∈ forcedSources d x,
      t ≠ q ∧ t ≠ r ∧ q ≠ r ∧ t + q - x ∈ d.1 ∧ t + r - x ∈ d.1)

noncomputable def badTargets (d : Finset G × Finset G × Finset G × Finset G) : Finset G :=
  loopTargets d ∪ wedgeTargets d

noncomputable def externalTargets (d : Finset G × Finset G × Finset G × Finset G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => ∃ t ∈ forcedSources d x, ∃ q ∈ d.2.2.2,
    q - (x - t) ∈ d.1 ∧ x - q ∉ sourceForcedSet d)

theorem card_rowInputs_inter (d : Finset G × Finset G × Finset G × Finset G)
    (x : G) (B : Finset G) (hBU : B ⊆ sourceFreeUniverse d) :
    (rowInputs d x ∩ B).card = representationCount B d.2.2.2 x := by
  classical
  unfold representationCount
  apply Finset.card_bij (fun u _ => x - u)
  · intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hrow, huB⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hrow).1 with ⟨t, ht, rfl⟩
    simpa using (Finset.mem_filter.mpr ⟨ht, huB⟩ :
      t ∈ d.2.2.2.filter (fun s => x - s ∈ B))
  · intro u hu v hv huv
    exact sub_right_inj.mp huv
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htS, hxtB⟩
    refine ⟨x - t, Finset.mem_inter.mpr ⟨?_, hxtB⟩, by simp⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t, htS, rfl⟩, hBU hxtB⟩

theorem sourceForced_disjoint_free_subset
    (d : Finset G × Finset G × Finset G × Finset G)
    (B : Finset G) (hBU : B ⊆ sourceFreeUniverse d) :
    Disjoint (sourceForcedSet d) B := by
  apply Finset.disjoint_of_subset_left Finset.sdiff_subset
  exact Finset.disjoint_of_subset_right hBU
    (protected_disjoint_freeUniverse Finset.univ d.2.2.1 (sourceForbidden d))

theorem representationCount_source_union
    (d : Finset G × Finset G × Finset G × Finset G)
    (B : Finset G) (hBU : B ⊆ sourceFreeUniverse d) (x : G) :
    representationCount (sourceForcedSet d ∪ B) d.2.2.2 x =
      sourceForcedCount d x + (rowInputs d x ∩ B).card := by
  rw [card_rowInputs_inter d x B hBU]
  unfold sourceForcedCount
  rw [RichStarGeometry.representationCount_comm (sourceForcedSet d ∪ B),
    RichStarGeometry.representationCount_comm (sourceForcedSet d),
    RichStarGeometry.representationCount_comm B]
  unfold representationCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (sourceForced_disjoint_free_subset d B hBU)

def nonemptyRankSubsets (Q : Finset G) (c L : ℕ) : Finset (Finset G) :=
  Q.powerset.filter (fun J => 1 ≤ J.card ∧ c + J.card ≤ L)

theorem constant_add_sum_nonemptyRankSubsets {G : Type u} [DecidableEq G] (Q : Finset G)
    (c L : ℕ) (w : ℕ → ℝ) :
    (if c ≤ L then w 0 else 0) + (∑ J ∈ nonemptyRankSubsets Q c L, w J.card) =
      if c ≤ L then ∑ j ∈ Finset.range (L - c + 1), w j * (Q.card.choose j : ℝ) else 0 := by
  classical
  by_cases hc : c ≤ L
  · let F := Q.powerset.filter fun J => c + J.card ≤ L
    have hempty : (∅ : Finset G) ∈ F := by simp [F, hc]
    have herase : nonemptyRankSubsets Q c L = F.erase ∅ := by
      ext J
      simp only [F, nonemptyRankSubsets, Finset.mem_filter, Finset.mem_erase, Finset.one_le_card,
        Finset.nonempty_iff_ne_empty]
      tauto
    simp only [if_pos hc, herase]
    rw [show w 0 + ∑ J ∈ F.erase ∅, w J.card = ∑ J ∈ F, w J.card by
      simpa using Finset.add_sum_erase F (fun J => w J.card) hempty]
    have ranks : ∀ J ∈ F, J.card ∈ Finset.range (L-c+1) := fun J h =>
      Finset.mem_range.mpr (by have := (Finset.mem_filter.mp h).2; omega)
    rw [← Finset.sum_fiberwise_of_maps_to ranks]
    apply Finset.sum_congr rfl
    intro j hj
    have hbound : c+j ≤ L := by have := Finset.mem_range.mp hj; omega
    have fiber : F.filter (fun J => J.card = j) = Q.powersetCard j := by
      ext J
      simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
      grind
    rw [fiber, Finset.sum_powersetCard]
    simp [nsmul_eq_mul, mul_comm]
  · have hempty : nonemptyRankSubsets Q c L = ∅ := Finset.eq_empty_of_forall_notMem fun J h => by
      have := (Finset.mem_filter.mp h).2.2
      omega
    simp [hc, hempty]
def nonconstantLabels (d : Finset G × Finset G × Finset G × Finset G) (L : ℕ) :
    Finset (G × Finset G) :=
  ((Finset.univ : Finset G).product (sourceFreeUniverse d).powerset).filter (fun i =>
    i.2 ⊆ rowInputs d i.1 ∧ 1 ≤ i.2.card ∧ sourceForcedCount d i.1 + i.2.card ≤ L)

theorem mem_nonconstantLabels (d : Finset G × Finset G × Finset G × Finset G)
    (L : ℕ) (i : G × Finset G) :
    i ∈ nonconstantLabels d L ↔ i.2 ⊆ sourceFreeUniverse d ∧
      i.2 ⊆ rowInputs d i.1 ∧ 1 ≤ i.2.card ∧ sourceForcedCount d i.1 + i.2.card ≤ L := by
  simp [nonconstantLabels]

theorem label_support_subset (d : Finset G × Finset G × Finset G × Finset G)
    (L : ℕ) (i : G × Finset G) (hi : i ∈ nonconstantLabels d L) :
    i.2 ⊆ sourceFreeUniverse d := ((mem_nonconstantLabels d L i).mp hi).1

theorem label_support_rank (d : Finset G × Finset G × Finset G × Finset G)
    (L : ℕ) (i : G × Finset G) (hi : i ∈ nonconstantLabels d L) : i.2.card ≤ L := by
  have hc := ((mem_nonconstantLabels d L i).mp hi).2.2.2
  omega

theorem containmentSum_eq_rows
    (d : Finset G × Finset G × Finset G × Finset G) (L : ℕ)
    (w : G × Finset G → ℝ) (B : Finset G) :
    containmentSum (nonconstantLabels d L) Prod.snd w B =
      ∑ x : G, ∑ J ∈ nonemptyRankSubsets (rowInputs d x ∩ B)
        (sourceForcedCount d x) L, w (x, J) := by
  classical
  unfold containmentSum nonconstantLabels
  rw [Finset.sum_filter]
  refine (Finset.sum_product (Finset.univ : Finset G)
    (sourceFreeUniverse d).powerset _).trans ?_
  apply Finset.sum_congr rfl
  intro x hx
  let F := (sourceFreeUniverse d).powerset.filter (fun J =>
    (J ⊆ rowInputs d x ∧ 1 ≤ J.card ∧ sourceForcedCount d x + J.card ≤ L) ∧ J ⊆ B)
  have hF : F = nonemptyRankSubsets (rowInputs d x ∩ B)
      (sourceForcedCount d x) L := by
    ext J
    simp only [F, nonemptyRankSubsets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_inter_iff]
    constructor
    · rintro ⟨hJU, ⟨hJrow, hpos, hbound⟩, hJB⟩
      exact ⟨⟨hJrow, hJB⟩, hpos, hbound⟩
    · rintro ⟨⟨hJrow, hJB⟩, hpos, hbound⟩
      exact ⟨hJrow.trans (rowInputs_subset_free d x), ⟨hJrow, hpos, hbound⟩, hJB⟩
  rw [← hF]
  simp only [F, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases hrow : J ⊆ rowInputs d x ∧ 1 ≤ J.card ∧ sourceForcedCount d x + J.card ≤ L
  · by_cases hJB : J ⊆ B
    · simp only [hrow, true_and, if_true, if_pos hJB]
    · simp only [hrow, true_and, if_true, if_neg hJB]
  · simp only [hrow, false_and, if_false]

noncomputable def signedWeight (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (i : G × Finset G) : ℝ := by
  classical
  let w := ProtectedScores.shiftedCoeff a θ (sourceForcedCount d i.1) i.2.card
  exact if i.1 ∈ Y ∪ badTargets d then 0
    else if i.1 ∈ externalTargets d then min w 0 else w

noncomputable def positiveWeight (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (i : G × Finset G) : ℝ := max (signedWeight a θ d Y i) 0

noncomputable def negativeWeight (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (i : G × Finset G) : ℝ := max (-signedWeight a θ d Y i) 0

theorem positiveWeight_nonneg (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) (i : G × Finset G) :
    0 ≤ positiveWeight a θ d Y i := le_max_right _ _

theorem negativeWeight_nonneg (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) (i : G × Finset G) :
    0 ≤ negativeWeight a θ d Y i := le_max_right _ _

theorem signedWeight_split (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) (i : G × Finset G) :
    positiveWeight a θ d Y i - negativeWeight a θ d Y i = signedWeight a θ d Y i := by
  unfold positiveWeight negativeWeight
  by_cases h : 0 ≤ signedWeight a θ d Y i
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have hn : signedWeight a θ d Y i ≤ 0 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    simp

noncomputable def constantAt (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) (x : G) : ℝ := by
  classical
  let c := sourceForcedCount d x
  exact if x ∈ Y ∪ badTargets d then -bound
    else if c ≤ L then
      if x ∈ externalTargets d then min (ProtectedScores.shiftedCoeff a θ c 0) 0
      else ProtectedScores.shiftedCoeff a θ c 0
    else 0

noncomputable def constantTerm (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) : ℝ :=
  ∑ x : G, constantAt a L θ bound d Y x

noncomputable def positivePart (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) : ℝ :=
  containmentSum (nonconstantLabels d L) Prod.snd (positiveWeight a θ d Y) B

noncomputable def negativePart (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) : ℝ :=
  containmentSum (nonconstantLabels d L) Prod.snd (negativeWeight a θ d Y) B

noncomputable def maskedPolynomial (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) : ℝ :=
  constantTerm a L θ bound d Y + positivePart a L θ d Y B - negativePart a L θ d Y B

noncomputable def sourceFullScore (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (B : Finset G) : ℝ :=
  ProtectedScores.fullScore a L θ (sourceForcedSet d ∪ B) d.2.2.2

theorem actual_fullScore_eq_source (a : ℕ → ℝ) (k L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (A E : Finset G)
    (hA : sourceConsistent k d A) (hE₀ : d.2.1 ⊆ d.2.2.1)
    (hE : E ⊆ A \ d.2.2.1) :
    ProtectedScores.fullScore a L θ ((A \ d.2.1) \ E) d.2.2.2 =
      sourceFullScore a L θ d ((A \ d.2.2.1) \ E) := by
  exact congrArg (fun C : Finset G => ProtectedScores.fullScore a L θ C d.2.2.2)
    (sourceConsistent_score_input_after_deletion k d A E hA hE₀ hE)

theorem maskedPolynomial_eq_signedContainment (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) :
    maskedPolynomial a L θ bound d Y B = constantTerm a L θ bound d Y +
      containmentSum (nonconstantLabels d L) Prod.snd (signedWeight a θ d Y) B := by
  classical
  have hsum : positivePart a L θ d Y B - negativePart a L θ d Y B =
      containmentSum (nonconstantLabels d L) Prod.snd (signedWeight a θ d Y) B := by
    unfold positivePart negativePart containmentSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hsub : i.2 ⊆ B
    · simp only [if_pos hsub, signedWeight_split]
    · simp only [if_neg hsub, sub_self]
  unfold maskedPolynomial
  linarith

theorem maskedPolynomial_priorMean (a : ℕ → ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (hprior : (sourcePrior k d).Nonempty) :
    uniformMean (sourcePrior k d) (maskedPolynomial a L θ bound d Y) =
      constantTerm a L θ bound d Y +
        uniformMean (sourcePrior k d) (positivePart a L θ d Y) -
          uniformMean (sourcePrior k d) (negativePart a L θ d Y) := by
  have hlin : uniformMean (sourcePrior k d) (maskedPolynomial a L θ bound d Y) =
      uniformMean (sourcePrior k d) (fun _ => constantTerm a L θ bound d Y) +
        uniformMean (sourcePrior k d) (positivePart a L θ d Y) -
          uniformMean (sourcePrior k d) (negativePart a L θ d Y) := by
    simp only [maskedPolynomial, uniformMean, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, add_div, sub_div]
  rw [hlin, uniformMean_const (sourcePrior k d) hprior]

theorem negativePart_nonneg (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) :
    0 ≤ negativePart a L θ d Y B := by
  unfold negativePart containmentSum
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact negativeWeight_nonneg _ _ _ _ _
  · exact le_rfl

theorem maskedPolynomial_eq_sum_rows (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) :
    maskedPolynomial a L θ bound d Y B =
      ∑ x : G, (constantAt a L θ bound d Y x +
        ∑ J ∈ nonemptyRankSubsets (rowInputs d x ∩ B)
          (sourceForcedCount d x) L, signedWeight a θ d Y (x, J)) := by
  rw [maskedPolynomial_eq_signedContainment, containmentSum_eq_rows]
  exact (Finset.sum_add_distrib).symm

theorem signedWeight_le_shiftedCoeff_of_not_masked (a : ℕ → ℝ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (x : G) (J : Finset G) (hx : x ∉ Y ∪ badTargets d) :
    signedWeight a θ d Y (x, J) ≤
      ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) J.card := by
  classical
  unfold signedWeight
  simp only [hx, if_false]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem constantAt_le_shiftedCoeff_of_not_masked (a : ℕ → ℝ) (L : ℕ)
    (θ bound : ℝ) (d : Finset G × Finset G × Finset G × Finset G)
    (Y : Finset G) (x : G) (hx : x ∉ Y ∪ badTargets d) :
    constantAt a L θ bound d Y x ≤
      if sourceForcedCount d x ≤ L then
        ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) 0 else 0 := by
  classical
  unfold constantAt
  simp only [hx, if_false]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl
  · exact le_rfl

theorem maskedPolynomial_le_sourceFullScore (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G)
    (hBU : B ⊆ sourceFreeUniverse d)
    (hbound : ProtectedScores.inverseNewtonBound a L θ ≤ bound)
    (hscalar : ∀ c n : ℕ, ProtectedScores.shiftedInterpolation a L θ c n ≤
      ProtectedScores.clippedInverseNewton a L θ (c + n)) :
    maskedPolynomial a L θ bound d Y B ≤ sourceFullScore a L θ d B := by
  classical
  rw [maskedPolynomial_eq_sum_rows]
  unfold sourceFullScore ProtectedScores.fullScore
  apply Finset.sum_le_sum
  intro x hx
  by_cases hmask : x ∈ Y ∪ badTargets d
  · have hlow := (abs_le.mp (ProtectedScores.abs_clippedInverseNewton_le a L θ
        (representationCount (sourceForcedSet d ∪ B) d.2.2.2 x))).1
    simpa [constantAt, signedWeight, hmask] using
      (neg_le_neg hbound).trans hlow
  · calc
      constantAt a L θ bound d Y x +
          (∑ J ∈ nonemptyRankSubsets (rowInputs d x ∩ B)
            (sourceForcedCount d x) L, signedWeight a θ d Y (x, J))
          ≤ (if sourceForcedCount d x ≤ L then
              ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) 0 else 0) +
            (∑ J ∈ nonemptyRankSubsets (rowInputs d x ∩ B)
              (sourceForcedCount d x) L,
              ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) J.card) := by
        apply add_le_add
        · exact constantAt_le_shiftedCoeff_of_not_masked a L θ bound d Y x hmask
        · exact Finset.sum_le_sum (fun J _ =>
            signedWeight_le_shiftedCoeff_of_not_masked a θ d Y x J hmask)
      _ = ProtectedScores.shiftedInterpolation a L θ (sourceForcedCount d x)
          (rowInputs d x ∩ B).card := by
        exact constant_add_sum_nonemptyRankSubsets (rowInputs d x ∩ B)
          (sourceForcedCount d x) L (ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x))
      _ ≤ ProtectedScores.clippedInverseNewton a L θ
          (sourceForcedCount d x + (rowInputs d x ∩ B).card) := hscalar _ _
      _ = _ := by rw [representationCount_source_union d B hBU x]

def positiveBlockLabels (d : Finset G × Finset G × Finset G × Finset G) (L c j : ℕ) :
    Finset (G × Finset G) :=
  (nonconstantLabels d L).filter (fun i => sourceForcedCount d i.1 = c ∧ i.2.card = j)

def positiveBlocks (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (L + 1)).product (Finset.range (L + 1))).filter
    (fun b => 1 ≤ b.2 ∧ b.1 + b.2 ≤ L)

theorem mem_positiveBlocks (L : ℕ) (b : ℕ × ℕ) :
    b ∈ positiveBlocks L ↔ b.1 ∈ Finset.range (L + 1) ∧
      b.2 ∈ Finset.range (L + 1) ∧ 1 ≤ b.2 ∧ b.1 + b.2 ≤ L := by
  simp [positiveBlocks, and_assoc]

theorem positiveBlocks_card_le (L : ℕ) : (positiveBlocks L).card ≤ (L + 1) ^ 2 := by
  calc
    _ ≤ ((Finset.range (L + 1)).product (Finset.range (L + 1))).card :=
      Finset.card_filter_le _ _
    _ = _ := by simp [pow_two]

noncomputable def positiveBlockPart (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (b : ℕ × ℕ) (B : Finset G) : ℝ :=
  containmentSum (positiveBlockLabels d L b.1 b.2) Prod.snd (positiveWeight a θ d Y) B

theorem positivePart_eq_sum_blocks (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y B : Finset G) :
    positivePart a L θ d Y B =
      ∑ b ∈ positiveBlocks L, positiveBlockPart a L θ d Y b B := by
  classical
  let f : G × Finset G → ℕ × ℕ := fun i => (sourceForcedCount d i.1, i.2.card)
  have hmap : ∀ i ∈ nonconstantLabels d L, f i ∈ positiveBlocks L := by
    intro i hi
    obtain ⟨hU, hrow, hpos, hbound⟩ := (mem_nonconstantLabels d L i).mp hi
    apply (mem_positiveBlocks L (f i)).mpr
    dsimp [f]
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega), hpos, hbound⟩
  have hf (b : ℕ × ℕ) :
      (nonconstantLabels d L).filter (fun i => f i = b) =
        positiveBlockLabels d L b.1 b.2 := by
    ext i
    simp [f, positiveBlockLabels, Prod.ext_iff]
  unfold positivePart positiveBlockPart containmentSum
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hf]

theorem positivePart_priorMean_eq_sum (a : ℕ → ℝ) (k L : ℕ) (θ : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) :
    uniformMean (sourcePrior k d) (positivePart a L θ d Y) =
      ∑ b ∈ positiveBlocks L,
        uniformMean (sourcePrior k d) (positiveBlockPart a L θ d Y b) := by
  change uniformMean (sourcePrior k d) (fun B => positivePart a L θ d Y B) = _
  simp_rw [positivePart_eq_sum_blocks]
  exact uniformMean_sum _ _ _

noncomputable def positiveFailureBound (k L b : ℕ) (overlapBound t : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) : ℝ :=
  ((positiveBlocks L).card : ℝ) *
    (((k - d.2.2.1.card).choose b : ℝ) *
      (((sourceFreeUniverse d).card + 1 : ℕ) : ℝ) *
      Real.exp (-(t ^ 2) / (2 * overlapBound)))

def observableGuards (a : ℕ → ℝ) (k L : ℕ) (θ meanBound overlapBound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) : Prop :=
  uniformMean (sourcePrior k d) (positivePart a L θ d Y) ≤ meanBound ∧
  uniformMean (sourcePrior k d) (negativePart a L θ d Y) ≤ meanBound ∧
  ∀ c ∈ Finset.range (L + 1), ∀ j ∈ Finset.range (L + 1), 1 ≤ j → c + j ≤ L →
    WeightedCleanup.weightedOverlap (positiveBlockLabels d L c j) Prod.snd
      (positiveWeight a θ d Y)
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ))
      ≤ overlapBound

theorem positive_retention_failure_probability_le (a : ℕ → ℝ) (k L b : ℕ)
    (θ meanBound overlapBound t errPos : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (hnpos : 0 < k - d.2.2.1.card) (hb : b ≤ k - d.2.2.1.card)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    (hD : 0 < overlapBound) (ht : 0 < t)
    (hguards : observableGuards a k L θ meanBound overlapBound d Y)
    (hmargin : ((L : ℝ) * (b : ℝ) / ((k - d.2.2.1.card : ℕ) : ℝ)) * meanBound +
      ((positiveBlocks L).card : ℝ) * t ≤ errPos) :
    uniformProb (sourcePrior k d) (fun B => ∃ E ⊆ B, E.card ≤ b ∧
      positivePart a L θ d Y (B \ E) <
        uniformMean (sourcePrior k d) (positivePart a L θ d Y) - errPos) ≤
      positiveFailureBound k L b overlapBound t d := by
  classical
  let q : ℝ := (L : ℝ) * (b : ℝ) / ((k - d.2.2.1.card : ℕ) : ℝ)
  let μ : (ℕ × ℕ) → ℝ := fun i =>
    uniformMean (sourcePrior k d) (positiveBlockPart a L θ d Y i)
  let target : (ℕ × ℕ) → ℝ := fun i => μ i - (q * μ i + t)
  let ε : ℝ := ((k - d.2.2.1.card).choose b : ℝ) *
    (((sourceFreeUniverse d).card + 1 : ℕ) : ℝ) * Real.exp (-(t ^ 2) / (2 * overlapBound))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsumμ : (∑ i ∈ positiveBlocks L, μ i) =
      uniformMean (sourcePrior k d) (positivePart a L θ d Y) :=
    (positivePart_priorMean_eq_sum a k L θ d Y).symm
  have hsumtarget : (∑ i ∈ positiveBlocks L, target i) =
      uniformMean (sourcePrior k d) (positivePart a L θ d Y) -
        (q * uniformMean (sourcePrior k d) (positivePart a L θ d Y) +
          ((positiveBlocks L).card : ℝ) * t) := by
    simp only [target, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsumμ]
  have hdrift : q * uniformMean (sourcePrior k d) (positivePart a L θ d Y) +
      ((positiveBlocks L).card : ℝ) * t ≤ errPos :=
    (add_le_add (mul_le_mul_of_nonneg_left hguards.1 hq) le_rfl).trans hmargin
  have hblock : ∀ i ∈ positiveBlocks L,
      uniformProb (sourcePrior k d) (fun B => ∃ E ⊆ B, E.card ≤ b ∧
        positiveBlockPart a L θ d Y i (B \ E) < target i) ≤ ε := by
    intro i hi
    obtain ⟨hc, hj, hjpos, hcj⟩ := (mem_positiveBlocks L i).mp hi
    exact WeightedCleanup.every_deletion_retention_with_drift (sourceFreeUniverse d)
      (k - d.2.2.1.card) b hnpos hb hn
      (positiveBlockLabels d L i.1 i.2) Prod.snd (positiveWeight a θ d Y)
      (fun z hz => label_support_subset d L z (Finset.mem_filter.mp hz).1)
      (fun z _ => positiveWeight_nonneg a θ d Y z) L
      (fun z hz => label_support_rank d L z (Finset.mem_filter.mp hz).1)
      overlapBound t hD ht (hguards.2.2 i.1 hc i.2 hj hjpos hcj)
  calc
    _ ≤ uniformProb (sourcePrior k d) (fun B => ∃ E ⊆ B, E.card ≤ b ∧
        (∑ i ∈ positiveBlocks L, positiveBlockPart a L θ d Y i (B \ E)) <
          ∑ i ∈ positiveBlocks L, target i) := by
      apply uniformProb_mono
      intro B hB hbad
      obtain ⟨E, hEB, hcard, hbad⟩ := hbad
      refine ⟨E, hEB, hcard, ?_⟩
      rw [← positivePart_eq_sum_blocks, hsumtarget]
      exact hbad.trans_le (sub_le_sub_left hdrift _)
    _ ≤ ∑ i ∈ positiveBlocks L, uniformProb (sourcePrior k d)
        (fun B => ∃ E ⊆ B, E.card ≤ b ∧
          positiveBlockPart a L θ d Y i (B \ E) < target i) :=
      WeightedCleanup.sum_retention_failure_le _ _ _ _ _
    _ ≤ ∑ _i ∈ positiveBlocks L, ε := Finset.sum_le_sum hblock
    _ = _ := by simp [positiveFailureBound, ε]

theorem signed_cleanup_failure_probability_le (a : ℕ → ℝ) (k L b r : ℕ)
    (θ bound meanBound overlapBound t errPos errNeg : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G)
    (hnpos : 0 < k - d.2.2.1.card) (hb : b ≤ k - d.2.2.1.card)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    (hbudget : L * r ≤ b) (hD : 0 < overlapBound) (ht : 0 < t) (herrNeg : 0 < errNeg)
    (hguards : observableGuards a k L θ meanBound overlapBound d Y)
    (hmargin : ((L : ℝ) * (b : ℝ) / ((k - d.2.2.1.card : ℕ) : ℝ)) * meanBound +
      ((positiveBlocks L).card : ℝ) * t ≤ errPos) :
    uniformProb (sourcePrior k d) (fun B => ¬ ∃ E ⊆ B, E.card ≤ b ∧
      uniformMean (sourcePrior k d) (maskedPolynomial a L θ bound d Y) -
        (errPos + errNeg) ≤ maskedPolynomial a L θ bound d Y (B \ E)) ≤
      positiveFailureBound k L b overlapBound t d +
        Real.exp (-(r : ℝ) * errNeg / (meanBound + errNeg)) := by
  classical
  let pos := positivePart a L θ d Y
  let neg := negativePart a L θ d Y
  let prior := sourcePrior k d
  let μ := uniformMean prior neg
  have hμ : 0 ≤ μ := uniformMean_nonneg _ _ (fun B _ => negativePart_nonneg a L θ d Y B)
  have hpos := positive_retention_failure_probability_le a k L b θ meanBound overlapBound t
    errPos d Y hnpos hb hn hD ht hguards hmargin
  have hneg := DisjointSupport.weighted_deletion_bound (sourceFreeUniverse d) _ hn
    (nonconstantLabels d L) Prod.snd (negativeWeight a θ d Y)
    (label_support_subset d L) (fun i _ => negativeWeight_nonneg a θ d Y i)
    L (label_support_rank d L) r (μ + errNeg) (add_pos_of_nonneg_of_pos hμ herrNeg)
  let positive := fun B => ∃ E ⊆ B, E.card ≤ b ∧ pos (B \ E) < uniformMean prior pos - errPos
  let negative := fun B => ∀ E ⊆ B, E.card ≤ L * r → μ + errNeg < neg (B \ E)
  refine (le_trans (uniformProb_mono _ _ (fun B => positive B ∨ negative B) ?_)
    (uniformProb_or_le _ _ _)).trans (add_le_add hpos (hneg.trans ?_))
  · intro B _ hfail
    apply or_iff_not_imp_left.mpr
    intro hkeep E hE hc
    have hc' := hc.trans hbudget
    have hp : uniformMean prior pos - errPos ≤ pos (B \ E) :=
      le_of_not_gt fun h => hkeep ⟨E, hE, hc', h⟩
    by_contra! hn'
    apply hfail ⟨E, hE, hc', ?_⟩
    rw [maskedPolynomial_priorMean _ _ _ _ _ _ _ (exactSlice_nonempty.mpr hn)]
    change _ ≤ _ + pos (B \ E) - neg (B \ E)
    change neg (B \ E) ≤ μ + errNeg at hn'
    change _ + uniformMean prior pos - μ - _ ≤ _
    linarith
  · exact WeightedCleanup.deletion_ratio_pow_le_exp_of_mean_le μ meanBound errNeg r hμ hguards.2.1 herrNeg

def priorAdmissible (k : ℕ) (d : Finset G × Finset G × Finset G × Finset G) : Prop :=
  d.2.1 ⊆ d.2.2.1 ∧ sourceForcedSet d ⊆ sourceForbidden d ∧
    d.2.2.1.card ≤ k ∧ k - d.2.2.1.card ≤ (sourceFreeUniverse d).card

def passingMask (a : ℕ → ℝ) (k L : ℕ) (θ bound meanFloor meanBound overlapBound : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) (Y : Finset G) : Prop :=
  passesPriorTests (sourcePrior k) (maskedPolynomial a L θ bound)
    (fun d Y => priorAdmissible k d ∧ observableGuards a k L θ meanBound overlapBound d Y)
    meanFloor d Y


end SourceCanonicalMask
end Green39Submission
end
section
namespace Green39Submission
namespace CanonicalInputTail
open scoped BigOperators Pointwise
open DescriptorPrior CanonicalMask SourceCanonicalMask
universe u
noncomputable def uniformPositiveFailureBound (p k L b : ℕ) (overlapBound t : ℝ) : ℝ :=
  (((L + 1) ^ 2 : ℕ) : ℝ) *
    ((k.choose b : ℝ) * ((p + 1 : ℕ) : ℝ) * Real.exp (-(t ^ 2) / (2 * overlapBound)))

theorem uniformPositiveFailureBound_nonneg (p k L b : ℕ) (overlapBound t : ℝ) :
    0 ≤ uniformPositiveFailureBound p k L b overlapBound t := by
  unfold uniformPositiveFailureBound
  positivity

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem positiveFailureBound_le_uniform (k L b : ℕ) (overlapBound t : ℝ)
    (d : Finset G × Finset G × Finset G × Finset G) :
    positiveFailureBound k L b overlapBound t d ≤
      uniformPositiveFailureBound (Fintype.card G) k L b overlapBound t := by
  unfold positiveFailureBound uniformPositiveFailureBound
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast positiveBlocks_card_le L
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast Nat.choose_le_choose b (Nat.sub_le k d.2.2.1.card)
    · exact_mod_cast Nat.succ_le_succ (Finset.card_le_univ (sourceFreeUniverse d))

theorem original_input_probability_le_card_mul
    (a : ℕ → ℝ) (k L allowance b r : ℕ)
    (θ bound meanFloor meanBound overlapBound t errPos errNeg upper : ℝ)
    (descriptors : Finset (Finset G × Finset G × Finset G × Finset G))
    (good bad : Finset G → Prop)
    (hbound : ProtectedScores.inverseNewtonBound a L θ ≤ bound)
    (hscalar : ∀ c n : ℕ, ProtectedScores.shiftedInterpolation a L θ c n ≤
      ProtectedScores.clippedInverseNewton a L θ (c + n))
    (hbudget : L * r ≤ b) (hD : 0 < overlapBound) (ht : 0 < t) (herrNeg : 0 < errNeg)
    (hgap : upper < meanFloor - (errPos + errNeg))
    (hparameters : ∀ d ∈ descriptors,
      Eligible (boundedMasks Finset.univ allowance)
        (passingMask a k L θ bound meanFloor meanBound overlapBound) d →
      0 < k - d.2.2.1.card ∧ b ≤ k - d.2.2.1.card ∧
        ((L : ℝ) * (b : ℝ) / ((k - d.2.2.1.card : ℕ) : ℝ)) * meanBound +
          ((positiveBlocks L).card : ℝ) * t ≤ errPos)
    (hExtract : ∀ A ∈ exactSlice Finset.univ k, good A → bad A →
      ∃ d ∈ descriptors, ∃ X : Finset G,
        sourceConsistent k d A ∧ X.card ≤ allowance ∧
          passingMask a k L θ bound meanFloor meanBound overlapBound d X ∧
          ∀ E ⊆ A \ d.2.2.1, E.card ≤ b →
            ProtectedScores.fullScore a L θ ((A \ d.2.1) \ E) d.2.2.2 ≤ upper) :
    uniformProb (exactSlice Finset.univ k) bad ≤
      uniformProb (exactSlice Finset.univ k) (fun A => ¬ good A) +
        (descriptors.card : ℝ) *
          (uniformPositiveFailureBound (Fintype.card G) k L b overlapBound t +
            Real.exp (-(r : ℝ) * errNeg / (meanBound + errNeg))) := by
  classical
  let masks := boundedMasks (Finset.univ : Finset G) allowance
  let passes := passingMask (G := G) a k L θ bound meanFloor meanBound overlapBound
  let mask := canonical masks passes
  let W := fun d => maskedPolynomial a L θ bound d (mask d)
  let fails := fun d (B : Finset G) => ¬ ∃ E ⊆ B, E.card ≤ b ∧
    uniformMean (sourcePrior k d) (W d) - (errPos + errNeg) ≤ W d (B \ E)
  let joint := fun d A => Eligible masks passes d ∧ sourceConsistent k d A ∧ fails d (A \ d.2.2.1)
  apply DescriptorUnion.probability_le_gate_failure_add_card_mul _ descriptors good bad joint
  · intro A hA hg hb
    obtain ⟨d, hd, X, hc, hX, hpass, hu⟩ := hExtract A hA hg hb
    have he : Eligible masks passes d := ⟨X, (mem_boundedMasks _ _ _).mpr
      ⟨Finset.subset_univ _, hX⟩, hpass⟩
    refine ⟨d, hd, he, hc, ?_⟩
    rintro ⟨E, hE, hsize, hlo⟩
    have hchosen := (canonical_spec _ _ _ he).2
    have hfree := (mem_exactSlice.mp (sourceConsistent_remainder_mem k d A hc)).1
    have hminor := maskedPolynomial_le_sourceFullScore a L θ bound d (mask d) ((A \ d.2.2.1) \ E)
      (Finset.sdiff_subset.trans hfree) hbound hscalar
    have hupper := hu E hE hsize
    rw [actual_fullScore_eq_source a k L θ d A E hc hpass.2.1.1 hE] at hupper
    exact hgap.not_ge ((sub_le_sub_right hchosen.1 _).trans (hlo.trans (hminor.trans hupper)))
  · intro d hd
    by_cases he : Eligible masks passes d
    · have hp := (canonical_spec _ _ _ he).2
      obtain ⟨hnpos, hb, hm⟩ := hparameters d hd he
      have hj := source_joint_probability_le k d hp.2.1.2.2.1 (fails d)
      have ht' := SourceCanonicalMask.signed_cleanup_failure_probability_le a k L b r
        θ bound meanBound overlapBound t errPos errNeg d (mask d) hnpos hb hp.2.1.2.2.2
        hbudget hD ht herrNeg hp.2.2 hm
      exact (uniformProb_mono _ _ _ (fun A _ h => h.2 : ∀ A ∈ exactSlice Finset.univ k, joint d A → _)).trans
        (hj.trans (ht'.trans (add_le_add (positiveFailureBound_le_uniform k L b overlapBound t d) le_rfl)))
    · have hzero := uniformProb_congr (exactSlice Finset.univ k) (joint d) (fun _ => False)
        fun _ _ => iff_false_intro fun h => he h.1
      rw [hzero, uniformProb_false]
      exact add_nonneg (uniformPositiveFailureBound_nonneg ..) (Real.exp_nonneg _)

end CanonicalInputTail
end Green39Submission
end
section
namespace Green39Submission
namespace SparseObstruction
open scoped BigOperators Pointwise
open Filter Topology
open DescriptorPrior DescriptorCounting
open CanonicalMask SourceCanonicalMask CanonicalInputTail CodegreeMultiplicity
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]
def CommonInputGate (A : Finset G) (J H : ℕ) : Prop :=
  NonzeroCodegreeBound A J ∧ UniformMultiplicityCleanup A 6 (30 * H) H

theorem actual_prior_admissible (k : ℕ) (A E₀ S D : Finset G)
    (hA : A.card = k) (hE₀ : E₀ ⊆ A) :
    priorAdmissible k (D, E₀, protectedInputs A E₀ S D, S) := by
  let d := (D, E₀, protectedInputs A E₀ S D, S)
  have hconsistent : sourceConsistent k d A :=
    sourceConsistent_protectedInputs k A E₀ S D hA hE₀
  have hprior : (sourcePrior k d).Nonempty :=
    ⟨A \ d.2.2.1, sourceConsistent_remainder_mem k d A hconsistent⟩
  refine ⟨Finset.subset_union_left, ?_, ?_, exactSlice_nonempty.mp hprior⟩
  · rw [sourceForcedSet_protectedInputs]
    exact Finset.inter_subset_right
  · calc
      (protectedInputs A E₀ S D).card ≤ A.card :=
        Finset.card_le_card (ProtectedScores.protectedInputs_subset hE₀)
      _ = k := hA

theorem actual_descriptor_mem_protectedFamily (A E₀ S D : Finset G) (H s : ℕ)
    (hD : D.card ≤ H) (hE₀ : E₀.card ≤ 30 * H)
    (hcap : ∀ x : G, representationCount (A \ E₀) D x ≤ 5)
    (hS : S.card ≤ s) :
    (D, E₀, protectedInputs A E₀ S D, S) ∈
      protectedDescriptorFamily Finset.univ H s := by
  exact mem_protectedDescriptorFamily_of_bounds Finset.univ D E₀
    (protectedInputs A E₀ S D) S H s
    (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _)
    hD hE₀ (ProtectedScores.card_protectedInputs_le A E₀ S D 5 (fun x _ => hcap x)) hS

end SparseObstruction
end Green39Submission
end
section
namespace Green39Submission
namespace SparseObstruction
open scoped BigOperators Pointwise
open Filter Topology
open DescriptorPrior DescriptorCounting
open CanonicalMask SourceCanonicalMask CanonicalInputTail CodegreeMultiplicity
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem not_sparseHoleObstruction_iff (A : Finset G) (c : ℕ) (M : ℝ) (e : ℕ) (γ : ℝ) :
    ¬ Integration.SparseHoleObstruction A c M e γ ↔
      ∃ T : Finset G, T.card ≤ c ∧ ∃ X : Finset G, X.card ≤ e ∧
        (∀ x : G, x ∉ X → (representationCount A T x : ℝ) ≤ M) ∧
        ((holeSet A T).card : ℝ) < γ * (Fintype.card G : ℝ) := by
  classical
  simp only [Integration.SparseHoleObstruction, not_forall, not_le, exists_prop]

end SparseObstruction
end Green39Submission
end
end PrimeNonzero

end

section
namespace G39Sparse
open Filter Topology Green39BudgetPowers

noncomputable section

def theta (L k : ℕ) : ℝ := (k : ℝ) ^ (-epsilonSparse L)
def sourceScale (L k : ℕ) : ℝ := (k : ℝ) ^ (1 - epsilonSparse L)
def cap (d L k : ℕ) : ℕ := ⌊2 * (d : ℝ) * sourceScale L k⌋₊
def centers (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (5 / 8 : ℝ)⌋₊
def M (L k : ℕ) : ℕ := ⌈2 * (k : ℝ) ^ alpha L⌉₊
def budget (L k : ℕ) : ℕ := ⌊(k : ℝ) / (M L k : ℝ) ^ (2 * L + 2)⌋₊
def order (L k : ℕ) : ℕ := budget L k / L
def blocks (L : ℕ) : ℕ := (L + 1) ^ 2
def meanBound (L : ℕ) (C : ℝ) (p k : ℕ) : ℝ := C * p * (M L k : ℝ) ^ (L + 1)
def overlapBound (L : ℕ) (C : ℝ) (k : ℕ) : ℝ :=
  C * (k : ℝ) ^ 3 * (M L k : ℝ) ^ (2 * L + 1)
def err (β : ℝ) (p : ℕ) : ℝ := β * p / 32
def blockErr (L : ℕ) (β : ℝ) (p : ℕ) : ℝ := β * p / (64 * blocks L)

def posTail (L : ℕ) (β Cδ : ℝ) (p k : ℕ) : ℝ :=
  (blocks L : ℝ) * ((k.choose (budget L k) : ℝ) * ((p + 1 : ℕ) : ℝ) *
    Real.exp (-(blockErr L β p) ^ 2 / (2 * overlapBound L Cδ k)))
def negTail (L : ℕ) (β Cμ : ℝ) (p k : ℕ) : ℝ :=
  Real.exp (-(order L k : ℝ) * err β p / (meanBound L Cμ p k + err β p))
def countBound (d L p k : ℕ) : ℝ := (p : ℝ) ^ (122 * centers k + 12 * cap d L k)

def posCoeff (L : ℕ) (β Cδ : ℝ) : ℝ :=
  (β ^ 2 / (8192 * (blocks L : ℝ) ^ 2 * Cδ)) / 3 ^ (2 * L + 1)
def negCoeff (L : ℕ) (β Cμ : ℝ) : ℝ :=
  ((β / 32) / (4 * L * (Cμ + β / 32))) / 3 ^ (3 * L + 3)

theorem sourceScale_eq {k : ℕ} (hk : 0 < k) (L : ℕ) :
    sourceScale L k = k * theta L k := by
  rw [sourceScale, sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr hk), Real.rpow_one, theta]

theorem natPower_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

theorem gates {L : ℕ} (hL : 2 ≤ L) : PowerGates (L : ℝ) :=
  degree_power_gates (by exact_mod_cast hL)

theorem M_bounds {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) :
    (k : ℝ) ^ alpha L ≤ M L k ∧ (M L k : ℝ) ≤ 3 * (k : ℝ) ^ alpha L := by
  have hx := Real.one_le_rpow (show (1 : ℝ) ≤ k by exact_mod_cast hk) (gates hL).alpha_pos.le
  have hlo : 2 * (k : ℝ) ^ alpha L ≤ M L k := Nat.le_ceil _
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 2 * (k : ℝ) ^ alpha L by positivity)
  exact ⟨by linarith, by unfold M; linarith⟩

theorem M_one {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) : (1 : ℝ) ≤ M L k :=
  (Real.one_le_rpow (by exact_mod_cast hk) (gates hL).alpha_pos.le).trans (M_bounds hL hk).1

theorem M_top {L : ℕ} (hL : 2 ≤ L) : Tendsto (fun k => (M L k : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop 1] with k hk using (M_bounds hL hk).1)
    (natPower_top (gates hL).alpha_pos)

theorem quotient_bounds {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) (q : ℕ) :
    (k : ℝ) ^ (1 - (q : ℝ) * alpha L) / (3 : ℝ) ^ q ≤ (k : ℝ) / (M L k : ℝ) ^ q ∧
    (k : ℝ) / (M L k : ℝ) ^ q ≤ (k : ℝ) ^ (1 - (q : ℝ) * alpha L) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := Real.rpow_pos_of_pos hk0 (alpha L)
  obtain ⟨hlo,hhi⟩ := M_bounds hL hk
  rw [Real.rpow_sub hk0, Real.rpow_one, mul_comm (q : ℝ) _, Real.rpow_mul hk0.le,
    Real.rpow_natCast, div_div]
  constructor
  · apply div_le_div_of_nonneg_left hk0.le (pow_pos (hx.trans_le hlo) q)
    simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg _) hhi q
  · exact div_le_div_of_nonneg_left hk0.le (pow_pos hx q) (pow_le_pow_left₀ hx.le hlo q)

theorem budget_bounds {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) :
    (budget L k : ℝ) ≤ (k : ℝ) / (M L k : ℝ) ^ (2 * L + 2) ∧
    (budget L k : ℝ) ≤ (k : ℝ) ^ deletionPower L := by
  have hn : (budget L k : ℝ) ≤ (k : ℝ) / (M L k : ℝ) ^ (2 * L + 2) :=
    Nat.floor_le (by positivity)
  refine ⟨hn, hn.trans ?_⟩
  simpa only [deletionPower, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    (quotient_bounds hL hk (2 * L + 2)).2

theorem eventually_order_lower {L : ℕ} (hL : 2 ≤ L) : ∀ᶠ k : ℕ in atTop,
    (k : ℝ) / (4 * (L : ℝ) * (M L k : ℝ) ^ (2 * L + 2)) ≤ (order L k : ℝ) := by
  have g := gates hL
  have hb : 0 < deletionPower L := by linarith [g.sparse_descriptor_centers, g.sparse_rate_order]
  have htop := (natPower_top hb).atTop_div_const (by positivity : 0 < (3 : ℝ) ^ (2 * L + 2))
  filter_upwards [htop.eventually_ge_atTop (4 * (L : ℝ)), eventually_ge_atTop 1] with k hbig hk
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h := (quotient_bounds hL hk (2 * L + 2)).1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have hraw : 4 * (L : ℝ) ≤ (k : ℝ) / (M L k : ℝ) ^ (2 * L + 2) := hbig.trans h
  have hf : (k : ℝ) / (M L k : ℝ) ^ (2 * L + 2) < (budget L k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiv : (budget L k : ℝ) / L < (order L k : ℝ) + 1 := by
    simpa only [order, Nat.floor_div_eq_div, Nat.floor_natCast] using
      Nat.lt_floor_add_one ((budget L k : ℝ) / (L : ℝ))
  rw [div_lt_iff₀ hL0] at hdiv
  rw [show (k : ℝ) / (4 * (L : ℝ) * (M L k : ℝ) ^ (2 * L + 2)) =
    ((k : ℝ) / (M L k : ℝ) ^ (2 * L + 2)) / (4 * L) by rw [div_div, mul_comm]]
  apply (div_le_iff₀ (by positivity)).mpr
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith only [hraw,hf,hdiv,hL1]

theorem centers_le (k : ℕ) : (centers k : ℝ) ≤ (k : ℝ) ^ (5 / 8 : ℝ) :=
  Nat.floor_le (by positivity)

theorem cap_le (d L k : ℕ) : (cap d L k : ℝ) ≤ 2 * d * sourceScale L k :=
  Nat.floor_le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem log_cost_small {x y c : ℝ} (hxy : x < y) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * ((k : ℝ) ^ x * Real.log k) ≤ c * (k : ℝ) ^ y := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr hxy)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hc, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hpos : (0 : ℝ) < k := by exact_mod_cast hk1
  change C * (Real.log k / (k : ℝ) ^ (y - x)) ≤ c at hk
  rw [Real.rpow_sub hpos, div_div_eq_mul_div] at hk
  have H := (div_le_iff₀ (Real.rpow_pos_of_pos hpos y)).mp
    (show C * (Real.log k * (k : ℝ) ^ x) / (k : ℝ) ^ y ≤ c by simpa only [mul_div_assoc] using hk)
  linarith only [show C * ((k : ℝ) ^ x * Real.log k) = C * (Real.log k * (k : ℝ) ^ x) by ring,H]

end
end G39Sparse

end

section
namespace G39Sparse
open Filter Topology Green39BudgetPowers
noncomputable section

def descriptorLog (d L k : ℕ) : ℝ :=
  488 * ((k : ℝ) ^ (5 / 8 : ℝ) * Real.log k) + 96 * d * (sourceScale L k * Real.log k)

theorem count_le_exp {k p : ℕ} (hp : 0 < p) (hpk : p ≤ k ^ 4) (d L : ℕ) :
    countBound d L p k ≤ Real.exp (descriptorLog d L k) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpk' : (p : ℝ) ≤ (k : ℝ) ^ (4 : ℕ) := by exact_mod_cast hpk
  have hlog : Real.log (p : ℝ) ≤ 4 * Real.log k := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hp0 hpk'
  rw [countBound, ← Real.exp_log hp0, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ((122 * centers k + 12 * cap d L k : ℕ) : ℝ) * (4 * Real.log k) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ (122 * (k : ℝ) ^ (5 / 8 : ℝ) + 12 * (2 * d * sourceScale L k)) *
        (4 * Real.log k) := by
      push_cast
      gcongr
      · exact centers_le k
      · exact cap_le d L k
    _ = _ := by unfold descriptorLog; ring

theorem deletion_prefactor_le {L k p : ℕ} (hL : 2 ≤ L) (hk : 2 ≤ k)
    (hB : blocks L ≤ k) (hpk : p ≤ k ^ 4) :
    (blocks L : ℝ) * (k.choose (budget L k) : ℝ) * ((p + 1 : ℕ) : ℝ) ≤
      Real.exp (7 * ((k : ℝ) ^ deletionPower L * Real.log k)) := by
  have h4 : 1 ≤ k ^ 4 := one_le_pow₀ (by omega : 1 ≤ k)
  have hp : p + 1 ≤ k ^ 5 := by
    calc
      _ ≤ k ^ 4 + k ^ 4 := Nat.add_le_add hpk h4
      _ = 2 * k ^ 4 := by ring
      _ ≤ k * k ^ 4 := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have h := Nat.mul_le_mul (Nat.mul_le_mul hB (Nat.choose_le_pow k (budget L k))) hp
  have he : k * k ^ budget L k * k ^ 5 = k ^ (budget L k + 6) := by
    rw [show budget L k + 6 = (budget L k + 5) + 1 by omega, pow_succ, pow_add]; ring
  rw [he] at h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have g := gates hL
  have hb : 0 ≤ deletionPower L := by linarith [g.sparse_descriptor_centers, g.sparse_rate_order]
  have hlow := Real.one_le_rpow (show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)) hb
  calc
    _ ≤ (k : ℝ) ^ (budget L k + 6) := by exact_mod_cast h
    _ = Real.exp (((budget L k : ℝ) + 6) * Real.log k) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Real.exp_log hk0] using
        (Real.exp_nat_mul (Real.log k) (budget L k + 6)).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [(budget_bounds hL (by omega : 1 ≤ k)).2])
        (Real.log_natCast_nonneg _)

theorem posCoeff_pos {L : ℕ} {β Cδ : ℝ} (hβ : 0 < β) (hδ : 0 < Cδ) :
    0 < posCoeff L β Cδ := by unfold posCoeff blocks; positivity

theorem negCoeff_pos {L : ℕ} {β Cμ : ℝ} (hL : 2 ≤ L) (hβ : 0 < β) (hμ : 0 ≤ Cμ) :
    0 < negCoeff L β Cμ := by
  have h : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  unfold negCoeff
  positivity

theorem pos_exponent {L k p : ℕ} {β Cδ : ℝ} (hL : 2 ≤ L) (hk : 1 ≤ k)
    (hkp : k ^ 2 ≤ p) (hβ : 0 < β) (hδ : 0 < Cδ) :
    posCoeff L β Cδ * (k : ℝ) ^ positivePower L ≤
      (blockErr L β p) ^ 2 / (2 * overlapBound L Cδ k) := by
  let C : ℝ := β ^ 2 / (8192 * (blocks L : ℝ) ^ 2 * Cδ)
  have hB : (0 : ℝ) < blocks L := by unfold blocks; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hM := zero_lt_one.trans_le (M_one hL hk)
  have hpow : (k : ℝ) ^ (4 : ℕ) ≤ (p : ℝ) ^ (2 : ℕ) := by
    calc
      _ = ((k : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by exact_mod_cast hkp) _
  have hq : (k : ℝ) ^ positivePower L / 3 ^ (2 * L + 1) ≤
      (k : ℝ) / (M L k : ℝ) ^ (2 * L + 1) := by
    simpa only [positivePower,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      (quotient_bounds hL hk (2 * L + 1)).1
  calc
    _ = C * ((k : ℝ) ^ positivePower L / 3 ^ (2 * L + 1)) := by unfold posCoeff; dsimp [C]; ring
    _ ≤ C * ((k : ℝ) / (M L k : ℝ) ^ (2 * L + 1)) := mul_le_mul_of_nonneg_left hq hC
    _ = (C / ((k : ℝ) ^ 3 * (M L k : ℝ) ^ (2 * L + 1))) * (k : ℝ) ^ 4 := by
      field_simp
    _ ≤ (C / ((k : ℝ) ^ 3 * (M L k : ℝ) ^ (2 * L + 1))) * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      unfold blockErr overlapBound
      dsimp [C]
      field_simp; ring

theorem eventually_neg_exponent {L : ℕ} {β Cμ : ℝ} (hL : 2 ≤ L) (hβ : 0 < β) (hμ : 0 ≤ Cμ) :
    ∀ᶠ k : ℕ in atTop, ∀ p : ℕ, 0 < p →
      negCoeff L β Cμ * (k : ℝ) ^ negativePower L ≤
        (order L k : ℝ) * err β p / (meanBound L Cμ p k + err β p) := by
  let a := β / 32
  let C : ℝ := a / (4 * L * (Cμ + a))
  have ha : 0 < a := by dsimp [a]; positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hCa : 0 < Cμ + a := add_pos_of_nonneg_of_pos hμ ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [eventually_order_lower hL,eventually_ge_atTop (1 : ℕ)] with k hr hk
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hM1 := M_one hL hk
  have hM := zero_lt_one.trans_le hM1
  have hq : (k : ℝ) ^ negativePower L / 3 ^ (3 * L + 3) ≤
      (k : ℝ) / (M L k : ℝ) ^ (3 * L + 3) := by
    simpa only [negativePower,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (quotient_bounds hL hk (3 * L + 3)).1
  have hden : 0 < Cμ * (M L k : ℝ) ^ (L+1) + a := by positivity
  have hfrac : a / ((Cμ+a) * (M L k : ℝ) ^ (L+1)) ≤ a / (Cμ * (M L k : ℝ) ^ (L+1) + a) := by
    apply div_le_div_of_nonneg_left ha.le hden
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hM1 (n := L+1)) ha.le]
  calc
    _ = C * ((k : ℝ) ^ negativePower L / 3 ^ (3 * L + 3)) := by unfold negCoeff; dsimp [C,a]; ring
    _ ≤ C * ((k : ℝ) / (M L k : ℝ) ^ (3 * L + 3)) := mul_le_mul_of_nonneg_left hq hC
    _ = ((k : ℝ) / (4 * (L : ℝ) * (M L k : ℝ) ^ (2*L+2))) *
          (a / ((Cμ+a) * (M L k : ℝ) ^ (L+1))) := by
      dsimp [C]
      rw [show 3*L+3 = (2*L+2)+(L+1) by omega,pow_add]
      field_simp [hL0.ne', hM.ne', hCa.ne']
    _ ≤ (order L k : ℝ) * (a / (Cμ * (M L k : ℝ) ^ (L+1) + a)) :=
      mul_le_mul hr hfrac (by positivity) (Nat.cast_nonneg _)
    _ = _ := by
      unfold meanBound err
      dsimp [a]
      rw [mul_div_assoc]
      congr 1
      field_simp

theorem eventually_costs (d : ℕ) {L : ℕ} (hL : 2 ≤ L) {cp cn : ℝ}
    (hp : 0 < cp) (hm : 0 < cn) : ∀ᶠ k : ℕ in atTop,
    descriptorLog d L k + 7 * ((k : ℝ) ^ deletionPower L * Real.log k) ≤
      (cp / 2) * (k : ℝ) ^ positivePower L ∧
    descriptorLog d L k ≤ (cn / 2) * (k : ℝ) ^ negativePower L := by
  have g := gates hL
  have hnp := g.sparse_rate_order.trans g.sparse_positive_entropy
  filter_upwards [
    log_cost_small (g.sparse_descriptor_centers.trans hnp) (show 0 < cp / 6 by positivity) 488,
    log_cost_small (g.sparse_descriptor_sources.trans hnp) (show 0 < cp / 6 by positivity) (96 * d),
    log_cost_small g.sparse_positive_entropy (show 0 < cp / 6 by positivity) 7,
    log_cost_small g.sparse_descriptor_centers (show 0 < cn / 4 by positivity) 488,
    log_cost_small g.sparse_descriptor_sources (show 0 < cn / 4 by positivity) (96 * d)]
      with k h1 h2 h3 h4 h5
  unfold descriptorLog sourceScale
  constructor <;> linarith

theorem eventually_counted_tails (d : ℕ) {L : ℕ} {β Cμ Cδ : ℝ}
    (hL : 2 ≤ L) (hβ : 0 < β) (hμ : 0 ≤ Cμ) (hδ : 0 < Cδ) :
    ∀ᶠ k : ℕ in atTop, ∀ p : ℕ, k ^ 2 ≤ p → p ≤ k ^ 4 →
      countBound d L p k * posTail L β Cδ p k ≤
        Real.exp (-(posCoeff L β Cδ / 2) * (k : ℝ) ^ positivePower L) ∧
      countBound d L p k * negTail L β Cμ p k ≤
        Real.exp (-(negCoeff L β Cμ / 2) * (k : ℝ) ^ negativePower L) := by
  filter_upwards [eventually_costs d hL (posCoeff_pos (L := L) hβ hδ) (negCoeff_pos hL hβ hμ),
    eventually_neg_exponent hL hβ hμ, eventually_ge_atTop (blocks L), eventually_ge_atTop 2]
    with k hc hn hB hk
  intro p hkp hpk
  have hp : 0 < p := lt_of_lt_of_le (pow_pos (by omega : 0 < k) _) hkp
  have hcnt := count_le_exp hp hpk d L
  have he := pos_exponent hL (by omega : 1 ≤ k) hkp hβ hδ
  have hneg := hn p hp
  constructor
  · have hf := deletion_prefactor_le hL hk hB hpk
    have htail : posTail L β Cδ p k =
        ((blocks L : ℝ) * (k.choose (budget L k) : ℝ) * ((p + 1 : ℕ) : ℝ)) *
          Real.exp (-(blockErr L β p) ^ 2 / (2 * overlapBound L Cδ k)) := by unfold posTail; ring
    rw [htail, ← mul_assoc]
    calc
      _ ≤ (Real.exp (descriptorLog d L k) * Real.exp (7 * ((k : ℝ) ^ deletionPower L * Real.log k))) *
          Real.exp (-(blockErr L β p) ^ 2 / (2 * overlapBound L Cδ k)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, neg_div]; apply Real.exp_le_exp.mpr; linarith only [hc.1, he]
  · unfold negTail
    calc
      _ ≤ Real.exp (descriptorLog d L k) *
          Real.exp (-(order L k : ℝ) * err β p / (meanBound L Cμ p k + err β p)) :=
        mul_le_mul_of_nonneg_right hcnt (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add, neg_mul, neg_div]; apply Real.exp_le_exp.mpr; linarith only [hc.2, hneg]

theorem exp_power_zero {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    Tendsto (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ h)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Pi.neg_apply, neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((natPower_top hh).const_mul_atTop hc))

end
end G39Sparse

end

section
namespace G39Sparse
open Filter Topology Green39BudgetPowers Green39Submission
open Green39Submission.DescriptorPrior Green39Submission.DescriptorCounting
open Green39Submission.SourceCanonicalMask Green39Submission.CanonicalInputTail
open Green39Submission.SparseObstruction
noncomputable section
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

structure SourceCertificate (d L k : ℕ) (a : ℕ → ℝ) (β Cμ Cδ : ℝ)
    (A X D E₀ S : Finset G) : Prop where
  centers_card : D.card ≤ centers k
  exceptions_subset : E₀ ⊆ A
  exceptions_card : E₀.card ≤ 30 * centers k
  multiplicity : ∀ x : G, representationCount (A \ E₀) D x ≤ 5
  sources_card : S.card ≤ cap d L k
  sources_upper : (S.card : ℝ) ≤ d * sourceScale L k + (d * sourceScale L k) ^ (3 / 4 : ℝ)
  prior_mean : β * Fintype.card G / 4 ≤ uniformMean
    (sourcePrior k (D, E₀, protectedInputs A E₀ S D, S))
    (maskedPolynomial a L (theta L k) (ProtectedScores.inverseNewtonBound a L (theta L k))
      (D, E₀, protectedInputs A E₀ S D, S) X)
  observable_guards : observableGuards a k L (theta L k) (meanBound L Cμ (Fintype.card G) k)
    (overlapBound L Cδ k) (D, E₀, protectedInputs A E₀ S D, S) X
  score_upper : ∀ E ⊆ A \ protectedInputs A E₀ S D, E.card ≤ budget L k →
    ProtectedScores.fullScore a L (theta L k) ((A \ E₀) \ E) S ≤ β * Fintype.card G / 16

def CertificatesForParents (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d L k N J : ℕ) (threshold γ : ℝ) (a : ℕ → ℝ) (β Cμ Cδ : ℝ) : Prop :=
  ∀ A : Finset G, A.card = k → CommonInputGate A J (centers k) →
    ∀ T : Finset G, T.card ≤ d * k → ∀ X : Finset G, X.card ≤ N →
    (∀ x : G, x ∉ X → (representationCount A T x : ℝ) ≤ threshold) →
    ((holeSet A T).card : ℝ) < γ * Fintype.card G →
    ∃ D E₀ S : Finset G, SourceCertificate d L k a β Cμ Cδ A X D E₀ S

theorem power_cost_small {x c : ℝ} (hx : x < 1) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ x ≤ c * k := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hx)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul C
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_le_const hc,eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  change C * (k : ℝ) ^ (-(1-x)) ≤ c at hk
  rw [neg_sub,Real.rpow_sub hk0,Real.rpow_one,← mul_div_assoc] at hk
  exact (div_le_iff₀ hk0).mp hk

theorem eventually_protected_cap (d : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∀ᶠ k : ℕ in atTop, 2 * (30 * centers k + 5 * cap d L k) ≤ k := by
  have hs : 1 - epsilonSparse L < 1 := sub_lt_self _ (gates hL).sparse_thinning_pos
  filter_upwards [power_cost_small (by norm_num : (5 / 8 : ℝ) < 1) (by norm_num : 0 < (1 / 4 : ℝ)) 30,
    power_cost_small hs (by norm_num : 0 < (1 / 4 : ℝ)) (10 * d)] with k hH hS
  change 10 * (d : ℝ) * sourceScale L k ≤ 1 / 4 * (k : ℝ) at hS
  have h : 2 * (30 * (centers k : ℝ) + 5 * (cap d L k : ℝ)) ≤ k := by
    linarith only [centers_le k,cap_le d L k,hH,hS]
  exact_mod_cast h

theorem eventually_drift {L : ℕ} {β Cμ : ℝ} (hL : 2 ≤ L) (hβ : 0 < β) (hμ : 0 ≤ Cμ) :
    ∀ᶠ k : ℕ in atTop, ∀ n p : ℕ, (k : ℝ) / 2 ≤ n →
      0 < n ∧ budget L k ≤ n ∧
      ((L : ℝ) * budget L k / n) * meanBound L Cμ p k +
        ((positiveBlocks L).card : ℝ) * blockErr L β p ≤ err β p := by
  have g := gates hL
  have hbudget := power_cost_small (g.sparse_positive_entropy.trans g.sparse_rates_sublinear)
    (by norm_num : 0 < (1 / 2 : ℝ)) 1
  have hMtop := (tendsto_pow_atTop (by omega : L + 1 ≠ 0)).comp (M_top hL)
  have hlim := hMtop.inv_tendsto_atTop.const_mul (2 * (L : ℝ) * Cμ)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const (show 0 < β / 64 by positivity),hbudget,
    eventually_ge_atTop (1 : ℕ)] with k hsmall hb hk
  intro n p hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  have hM := zero_lt_one.trans_le (M_one hL hk)
  obtain ⟨hbraw,hbpow⟩ := budget_bounds hL hk
  have hbn : (budget L k : ℝ) ≤ n := by linarith
  refine ⟨by exact_mod_cast hn0,by exact_mod_cast hbn,?_⟩
  change 2 * (L : ℝ) * Cμ * ((M L k : ℝ) ^ (L+1))⁻¹ ≤ β / 64 at hsmall
  have hmq : 0 < (M L k : ℝ) ^ (2*L+2) := by positivity
  have hrat : (budget L k : ℝ) / n ≤ 2 / (M L k : ℝ) ^ (2*L+2) :=
    (div_le_div_iff₀ hn0 hmq).mpr (by linarith [(le_div_iff₀ hmq).mp hbraw])
  have hpos : 0 ≤ (L : ℝ) * Cμ * p * (M L k : ℝ) ^ (L+1) := by positivity
  have hdrift : ((L : ℝ) * budget L k / n) * meanBound L Cμ p k ≤ β / 64 * p := by
    calc
      _ = ((budget L k : ℝ) / n) * ((L : ℝ) * Cμ * p * (M L k : ℝ) ^ (L+1)) := by unfold meanBound; ring
      _ ≤ (2 / (M L k : ℝ) ^ (2*L+2)) * ((L : ℝ) * Cμ * p * (M L k : ℝ) ^ (L+1)) :=
        mul_le_mul_of_nonneg_right hrat hpos
      _ = (2 * (L : ℝ) * Cμ * ((M L k : ℝ) ^ (L+1))⁻¹) * p := by
        rw [show 2*L+2 = (L+1)+(L+1) by omega,pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
  have hB : (0 : ℝ) < blocks L := by unfold blocks; positivity
  have hblocks : ((positiveBlocks L).card : ℝ) ≤ blocks L := by exact_mod_cast positiveBlocks_card_le L
  have hblock : ((positiveBlocks L).card : ℝ) * blockErr L β p ≤ β * p / 64 := by
    calc
      _ ≤ (blocks L : ℝ) * blockErr L β p := mul_le_mul_of_nonneg_right hblocks (by unfold blockErr; positivity)
      _ = _ := by unfold blockErr; field_simp
  unfold err
  linarith only [hdrift,hblock]

theorem finite_transfer {d L k N J : ℕ} {threshold γ β Cμ Cδ : ℝ} {a : ℕ → ℝ}
    (hp : 2 ≤ Fintype.card G) (hL : 2 ≤ L) (hk : 1 ≤ k) (hβ : 0 < β) (hδ : 0 < Cδ)
    (hprotected : 2 * (30 * centers k + 5 * cap d L k) ≤ k)
    (hcleanup : ∀ n p : ℕ, (k : ℝ) / 2 ≤ n →
      0 < n ∧ budget L k ≤ n ∧
      ((L : ℝ) * budget L k / n) * meanBound L Cμ p k +
        ((positiveBlocks L).card : ℝ) * blockErr L β p ≤ err β p)
    (hscalar : ∀ c n : ℕ, ProtectedScores.shiftedInterpolation a L (theta L k) c n ≤
      ProtectedScores.clippedInverseNewton a L (theta L k) (c+n))
    (hsource : CertificatesForParents G d L k N J threshold γ a β Cμ Cδ) :
    uniformProb (exactSlice Finset.univ k)
        (fun A : Finset G => ¬ Integration.SparseHoleObstruction A (d*k) threshold N γ) ≤
      uniformProb (exactSlice Finset.univ k) (fun A : Finset G => ¬ CommonInputGate A J (centers k)) +
        countBound d L (Fintype.card G) k *
          (posTail L β Cδ (Fintype.card G) k + negTail L β Cμ (Fintype.card G) k) := by
  let p := Fintype.card G
  let family := protectedDescriptorFamily (Finset.univ : Finset G) (centers k) (cap d L k)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < Fintype.card G by omega)
  have hM := zero_lt_one.trans_le (M_one hL hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hB : (0 : ℝ) < blocks L := by unfold blocks; positivity
  have htail := original_input_probability_le_card_mul (G := G) a k L N (budget L k) (order L k)
    (theta L k) (ProtectedScores.inverseNewtonBound a L (theta L k))
    (β*p/4) (meanBound L Cμ p k) (overlapBound L Cδ k) (blockErr L β p)
    (err β p) (err β p) (β*p/16) family (fun A => CommonInputGate A J (centers k))
    (fun A => ¬ Integration.SparseHoleObstruction A (d*k) threshold N γ)
    le_rfl hscalar (Nat.mul_div_le (budget L k) L)
    (by unfold overlapBound; positivity) (by unfold blockErr; positivity) (by unfold err; positivity)
    (by unfold err; nlinarith only [mul_pos hβ hp0])
    (by
      rintro ⟨D,E₀,P,S⟩ hmem _
      have h := (mem_descriptorFamily Finset.univ D E₀ P S (centers k) (30*centers k)
        (30*centers k+5*cap d L k) (cap d L k)).mp hmem
      have hP := h.2.2.1.2
      have hrem : k ≤ 2 * (k-P.card) := by omega
      have hrem' : (k : ℝ) ≤ 2 * ((k-P.card : ℕ) : ℝ) := by exact_mod_cast hrem
      exact hcleanup (k-P.card) p (by linarith))
    (by
      intro A hA gate bad
      have hcard := (mem_exactSlice.mp hA).2
      obtain ⟨T,hT,X,hX,hprofile,hholes⟩ := (not_sparseHoleObstruction_iff ..).mp bad
      obtain ⟨D,E₀,S,h⟩ := hsource A hcard gate T hT X hX hprofile hholes
      exact ⟨_,actual_descriptor_mem_protectedFamily A E₀ S D _ _ h.centers_card h.exceptions_card
        h.multiplicity h.sources_card,
        X,sourceConsistent_protectedInputs _ _ _ _ _ hcard h.exceptions_subset,hX,
        ⟨h.prior_mean, actual_prior_admissible _ _ _ _ _ hcard h.exceptions_subset, h.observable_guards⟩,
        h.score_upper⟩)
  have hcard : (family.card : ℝ) ≤ countBound d L p k := by
    have h := protectedDescriptorFamily_card_le_ambient_power (Finset.univ : Finset G)
      (centers k) (cap d L k) (by simpa only [Finset.card_univ] using hp)
    simpa only [family,countBound,Finset.card_univ,Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr h
  apply htail.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard
    (add_nonneg (uniformPositiveFailureBound_nonneg ..) (Real.exp_nonneg _)))

def failure (d : ℕ) (threshold : PrimeIndex → ℝ) (N : PrimeIndex → ℕ) (γ : ℝ)
    (p : PrimeIndex) : ℝ :=
  uniformProb (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (fun A => ¬ Integration.SparseHoleObstruction A (d * Nat.sqrt (p : ℕ)) (threshold p) (N p) γ)

theorem eventually_prime_envelope (d : ℕ) (threshold : PrimeIndex → ℝ) (N : PrimeIndex → ℕ)
    (γ : ℝ) {a : ℕ → ℝ} {β Cμ Cδ : ℝ} (ha : a (degree d) < 0)
    (hβ : 0 < β) (hμ : 0 ≤ Cμ) (hδ : 0 < Cδ)
    (hs : ∀ᶠ p : PrimeIndex in atTop, CertificatesForParents (ZMod (p : ℕ)) d (degree d)
      (Nat.sqrt (p : ℕ)) (N p) (Parameters.J p) (threshold p) γ a β Cμ Cδ) :
    ∀ᶠ p : PrimeIndex in atTop, failure d threshold N γ p ≤
      CodegreeMultiplicityTail.primeCommonInputFailure p +
        (Real.exp (-(posCoeff (degree d) β Cδ / 2) * ((Nat.sqrt (p : ℕ) : ℝ) ^ positivePower (degree d))) +
         Real.exp (-(negCoeff (degree d) β Cμ / 2) * ((Nat.sqrt (p : ℕ) : ℝ) ^ negativePower (degree d)))) := by
  let L := degree d
  have hL : 2 ≤ L := (degree_gates d).1
  have htop := Green39Submission.Asymptotics.prime_sqrt_tendsto_atTop
  obtain ⟨r,hr,hminor⟩ := ProtectedScores.exists_shiftedInterpolation_minorant_radius a L ha
  have hlim : Tendsto (theta L) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (gates hL).sparse_thinning_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs,htop.eventually (eventually_counted_tails d hL hβ hμ hδ),
    htop.eventually (eventually_protected_cap d hL),htop.eventually (eventually_drift hL hβ hμ),
    htop.eventually (hlim.eventually_le_const hr),htop.eventually_ge_atTop 2]
      with p hsource ht hP hclean hsmall hk
  let k := Nat.sqrt (p : ℕ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
  have hk2 : 2 ≤ k := hk
  have hkp : k ^ 2 ≤ (p : ℕ) := Nat.sqrt_le' _
  have hpk : (p : ℕ) ≤ k ^ 4 := by
    have h₁ : (p : ℕ) < (k+1)^2 := Nat.lt_succ_sqrt' _
    have h₂ : k+1 ≤ k^2 := by nlinarith only [hk2,Nat.mul_le_mul_left k hk2]
    exact h₁.le.trans (by simpa only [← pow_mul] using pow_le_pow_left' h₂ 2)
  obtain ⟨hpos,hneg⟩ := ht (p : ℕ) hkp hpk
  have hfinite := finite_transfer (G := ZMod (p : ℕ))
    (by simpa only [ZMod.card] using p.property.two_le) hL (by omega : 1 ≤ k)
    hβ hδ hP hclean (hminor _ (Real.rpow_pos_of_pos hk0 _) hsmall) hsource
  simp only [ZMod.card] at hfinite
  exact hfinite.trans (add_le_add le_rfl (by rw [mul_add]; exact add_le_add hpos hneg))

theorem failure_tendsto_zero (d : ℕ) (threshold : PrimeIndex → ℝ) (N : PrimeIndex → ℕ)
    (γ : ℝ) {a : ℕ → ℝ} {β Cμ Cδ : ℝ} (ha : a (degree d) < 0)
    (hβ : 0 < β) (hμ : 0 ≤ Cμ) (hδ : 0 < Cδ)
    (hs : ∀ᶠ p : PrimeIndex in atTop, CertificatesForParents (ZMod (p : ℕ)) d (degree d)
      (Nat.sqrt (p : ℕ)) (N p) (Parameters.J p) (threshold p) γ a β Cμ Cδ) :
    Tendsto (failure d threshold N γ) atTop (𝓝 0) := by
  have g := budget_power_gates d
  have htop := Green39Submission.Asymptotics.prime_sqrt_tendsto_atTop
  have hpos := exp_power_zero (half_pos (posCoeff_pos (L := degree d) hβ hδ))
    (show 0 < positivePower (degree d) by linarith [g.sparse_descriptor_centers,g.sparse_rate_order,g.sparse_positive_entropy])
  have hneg := exp_power_zero (half_pos (negCoeff_pos (degree_gates d).1 hβ hμ))
    (show 0 < negativePower (degree d) by linarith [g.sparse_descriptor_centers])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by
      simpa only [Function.comp_def,zero_add] using
        CodegreeMultiplicityTail.primeCommonInputFailure_tendsto_zero.add ((hpos.comp htop).add (hneg.comp htop)))
    (Eventually.of_forall fun _ => uniformProb_nonneg _ _)
    (eventually_prime_envelope d threshold N γ ha hβ hμ hδ hs)

def profileThreshold (L k : ℕ) : ℝ := (k : ℝ) ^ alpha L
def maskAllowance (L k : ℕ) : ℕ := ⌊(k : ℝ) ^ (2 - delta L)⌋₊

def SourceObligation (d : ℕ) (a : ℕ → ℝ) (β Cμ Cδ : ℝ) : Prop :=
  ∀ᶠ p : PrimeIndex in atTop, CertificatesForParents (ZMod (p : ℕ)) d (degree d) (Nat.sqrt p)
    (maskAllowance (degree d) (Nat.sqrt p)) (Parameters.J p)
    (profileThreshold (degree d) (Nat.sqrt p)) (β/128) a β Cμ Cδ

theorem squareRoot_sparse_limit (d : ℕ) {a : ℕ → ℝ} {β Cμ Cδ : ℝ}
    (ha : a (degree d) < 0) (hβ : 0 < β) (hμ : 0 ≤ Cμ) (hδ : 0 < Cδ)
    (hs : SourceObligation d a β Cμ Cδ) :
    Tendsto (failure d (fun p => profileThreshold (degree d) (Nat.sqrt p))
      (fun p => maskAllowance (degree d) (Nat.sqrt p)) (β/128)) atTop (𝓝 0) :=
  failure_tendsto_zero d _ _ _ ha hβ hμ hδ hs

end
end G39Sparse

end

section
section

namespace Green39Submission

open scoped BigOperators Pointwise

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

section Finite

variable [Fintype G]

theorem card_targets_for_source (A : Finset G) (t : G) :
    (Finset.univ.filter (fun x : G => x - t ∈ A)).card = A.card := by
  have hset : Finset.univ.filter (fun x : G => x - t ∈ A) =
      A.image (fun a => a + t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x - t, hx, sub_add_cancel x t⟩
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
  rw [hset]
  exact Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)

theorem sum_representationCount (A T : Finset G) :
    (∑ x : G, representationCount A T x) = A.card * T.card := by
  classical
  calc
    (∑ x : G, representationCount A T x) =
        ∑ x : G, ∑ t ∈ T, if x - t ∈ A then (1 : ℕ) else 0 := by
      simp only [representationCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ t ∈ T, ∑ x : G, if x - t ∈ A then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _t ∈ T, A.card := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter]
      simpa using card_targets_for_source A t
    _ = A.card * T.card := by simp [Nat.mul_comm]

end Finite

end Green39Submission

end

section

namespace Green39Submission.Integration

open scoped Pointwise

open Filter Topology

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def richTargets (A T : Finset G) (M : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => M < (representationCount A T x : ℝ))

theorem mem_richTargets (A T : Finset G) (M : ℝ) (x : G) :
    x ∈ richTargets A T M ↔ M < (representationCount A T x : ℝ) := by
  classical
  simp [richTargets]

end Green39Submission.Integration

end

section

namespace Green39Submission.RichStarGeometry

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def ordinarySources (T D : Finset G) (u : G) : Finset G :=
  T.filter (fun t => t - u ∈ D)

abbrev InternalAlias (D : Finset G) (x t q : G) : Prop :=
  t + q - x ∈ D

theorem internalAlias_comm {G : Type*} [AddCommGroup G] (D : Finset G) (x t q : G) :
    InternalAlias D x t q ↔ InternalAlias D x q t := by
  simp [InternalAlias, add_comm]

theorem sum_card_ordinarySources (A T D : Finset G) :
    (∑ u ∈ A, (ordinarySources T D u).card) =
      ∑ t ∈ T, representationCount A D t := by
  classical
  calc
    _ = ∑ u ∈ A, ∑ t ∈ T, if t - u ∈ D then (1 : ℕ) else 0 := by
      simp only [ordinarySources, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ t ∈ T, ∑ u ∈ A, if t - u ∈ D then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ t ∈ T, representationCount D A t := by
      simp only [representationCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact representationCount_comm D A t

theorem sum_card_ordinarySources_le {A T D : Finset G} {K : ℕ}
    (hK : ∀ t ∈ T, representationCount A D t ≤ K) :
    (∑ u ∈ A, (ordinarySources T D u).card) ≤ T.card * K := by
  rw [sum_card_ordinarySources]
  calc
    _ ≤ ∑ _t ∈ T, K := Finset.sum_le_sum hK
    _ = _ := by simp

variable [Fintype G]

def loopTargets (A T D : Finset G) : Finset G :=
  Finset.univ.filter (fun x =>
    ∃ t ∈ T, x - t ∈ A ∧ InternalAlias D x t t)

def loopCover (A T D : Finset G) : Finset G :=
  T.biUnion (fun t =>
    (D.filter (fun d => t - d ∈ A)).image (fun d => t + t - d))

theorem loopTargets_subset_cover (A T D : Finset G) :
    loopTargets A T D ⊆ loopCover A T D := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht, hxt, halias⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨t, ht, Finset.mem_image.mpr ?_⟩
  refine ⟨t + t - x, Finset.mem_filter.mpr ⟨halias, ?_⟩, ?_⟩
  · have heq : t - (t + t - x) = x - t := by abel
    rwa [heq]
  · abel

theorem card_loopTargets_le {A T D : Finset G} {K : ℕ}
    (hK : ∀ t ∈ T, representationCount A D t ≤ K) :
    (loopTargets A T D).card ≤ T.card * K := by
  calc
    _ ≤ (loopCover A T D).card := Finset.card_le_card (loopTargets_subset_cover A T D)
    _ ≤ ∑ t ∈ T,
        ((D.filter (fun d => t - d ∈ A)).image (fun d => t + t - d)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ t ∈ T, representationCount A D t := by
      apply Finset.sum_le_sum
      intro t _ht
      exact Finset.card_image_le
    _ ≤ ∑ _t ∈ T, K := Finset.sum_le_sum hK
    _ = _ := by simp

def commonSources (A T : Finset G) (d₁ d₂ : G) : Finset G :=
  T.filter (fun q => q - d₁ ∈ A ∧ q - d₂ ∈ A)

def wedgeTargets (A T D : Finset G) : Finset G :=
  Finset.univ.filter (fun x =>
    ∃ q ∈ T, x - q ∈ A ∧
      ∃ t₁ ∈ T, x - t₁ ∈ A ∧
        ∃ t₂ ∈ T, x - t₂ ∈ A ∧ t₁ ≠ t₂ ∧
          InternalAlias D x t₁ q ∧ InternalAlias D x t₂ q)

def wedgeCover (A T D : Finset G) : Finset G :=
  A.biUnion (fun v =>
    (ordinarySources T D v).biUnion (fun t =>
      (D.erase (t - v)).biUnion (fun d =>
        (commonSources A T (t - v) d).image (fun q => v + q))))

theorem wedgeTargets_subset_cover (A T D : Finset G) :
    wedgeTargets A T D ⊆ wedgeCover A T D := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with
    ⟨q, hq, hxq, t₁, ht₁, hxt₁, t₂, ht₂, hxt₂, hne, h₁, h₂⟩
  let v := x - q
  have hv : v ∈ A := hxq
  have hc₁ : t₁ - v ∈ D := by
    have heq : t₁ - v = t₁ + q - x := by dsimp [v]; abel
    rw [heq]
    exact h₁
  have hc₂ : t₂ - v ∈ D := by
    have heq : t₂ - v = t₂ + q - x := by dsimp [v]; abel
    rw [heq]
    exact h₂
  have hcenters : t₂ - v ≠ t₁ - v := by
    intro heq
    apply hne
    have hadd := congrArg (fun z : G => z + v) heq.symm
    simpa only [sub_add_cancel] using hadd
  apply Finset.mem_biUnion.mpr
  refine ⟨v, hv, Finset.mem_biUnion.mpr ?_⟩
  refine ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, hc₁⟩, Finset.mem_biUnion.mpr ?_⟩
  refine ⟨t₂ - v, Finset.mem_erase.mpr ⟨hcenters, hc₂⟩, Finset.mem_image.mpr ?_⟩
  refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, ?_⟩
  · constructor
    · have heq : q - (t₁ - v) = x - t₁ := by dsimp [v]; abel
      rwa [heq]
    · have heq : q - (t₂ - v) = x - t₂ := by dsimp [v]; abel
      rwa [heq]
  · dsimp [v]
    exact sub_add_cancel x q

theorem card_wedgeTargets_le {A T D : Finset G} {K J : ℕ}
    (hK : ∀ t ∈ T, representationCount A D t ≤ K)
    (hJ : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → (commonSources A T d₁ d₂).card ≤ J) :
    (wedgeTargets A T D).card ≤ (T.card * K) * (D.card * J) := by
  apply (Finset.card_le_card (wedgeTargets_subset_cover A T D)).trans
  apply Finset.card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right (D.card*J) (sum_card_ordinarySources_le hK))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.card_biUnion_le_card_mul
  intro t ht
  apply (Finset.card_biUnion_le_card_mul _ _ J ?_).trans (Nat.mul_le_mul_right _ Finset.card_erase_le)
  intro d hd
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
  exact Finset.card_image_le.trans (hJ _ (Finset.mem_filter.mp ht).2 _ hd hne.symm)

theorem no_loop_of_not_mem {A T D : Finset G} {x t : G}
    (hx : x ∉ loopTargets A T D) (ht : t ∈ T) (hxt : x - t ∈ A) :
    ¬ InternalAlias D x t t := by
  intro h
  apply hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hxt, h⟩

theorem unique_neighbor_of_not_mem
    {A T D : Finset G} {x q t₁ t₂ : G}
    (hx : x ∉ wedgeTargets A T D)
    (hq : q ∈ T) (hxq : x - q ∈ A)
    (ht₁ : t₁ ∈ T) (hxt₁ : x - t₁ ∈ A)
    (ht₂ : t₂ ∈ T) (hxt₂ : x - t₂ ∈ A)
    (h₁ : InternalAlias D x t₁ q) (h₂ : InternalAlias D x t₂ q) :
    t₁ = t₂ := by
  by_contra hne
  apply hx
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, q, hq, hxq, t₁, ht₁, hxt₁,
      t₂, ht₂, hxt₂, hne, h₁, h₂⟩

theorem card_badAliasTargets_le {A T D : Finset G} {K J : ℕ}
    (hK : ∀ t ∈ T, representationCount A D t ≤ K)
    (hJ : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (commonSources A T d₁ d₂).card ≤ J) :
    (loopTargets A T D ∪ wedgeTargets A T D).card ≤
      (T.card * K) * (1 + D.card * J) := by
  calc
    _ ≤ (loopTargets A T D).card + (wedgeTargets A T D).card :=
      Finset.card_union_le _ _
    _ ≤ T.card * K + (T.card * K) * (D.card * J) :=
      Nat.add_le_add (card_loopTargets_le hK) (card_wedgeTargets_le hK hJ)
    _ = _ := by ring

end Green39Submission.RichStarGeometry

end

section

namespace Green39Submission.SourceProbability

open scoped BigOperators Pointwise Classical

universe u v w

section SourceLaw

variable {α : Type u} [DecidableEq α]

theorem bernoulliMean_add (T : Finset α) (θ : ℝ)
    (f g : Finset α → ℝ) :
    bernoulliMean T θ (fun S => f S + g S) =
      bernoulliMean T θ f + bernoulliMean T θ g := by
  simp only [bernoulliMean, mul_add, Finset.sum_add_distrib]

end SourceLaw

end Green39Submission.SourceProbability

end

section

namespace Green39Submission.RawMoments

open scoped BigOperators Pointwise Classical

open Green39Submission.SourceProbability

universe u v w

section SourceExtension

variable {α : Type u} {ι : Type v} [DecidableEq α]

noncomputable def sourceDerivative (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (θ : ℝ) (B : Finset α) : ℝ := by
  classical
  exact ∑ i ∈ I, if B ⊆ support i then weight i * θ ^ (support i \ B).card else 0

noncomputable def sourceExtension (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (θ : ℝ) (W : Finset α) : ℝ :=
  ∑ i ∈ I, weight i * θ ^ (support i \ W).card

theorem sourceExtension_le_powerset_derivative (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hw : ∀ i ∈ I, 0 ≤ weight i) (W : Finset α) :
    sourceExtension I support weight θ W ≤
      ∑ B ∈ W.powerset, sourceDerivative I support weight θ B := by
  classical
  unfold sourceExtension sourceDerivative
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  have hmem : support i ∩ W ∈ W.powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  have hn (B : Finset α) (_ : B ∈ W.powerset) :
      0 ≤ (if B ⊆ support i then weight i * θ ^ (support i \ B).card else 0) := by
    split_ifs
    · exact mul_nonneg (hw i hi) (pow_nonneg hθ _)
    · exact le_rfl
  simpa only [if_pos Finset.inter_subset_left, Finset.sdiff_inter_self_left] using
    (Finset.single_le_sum
      (f := fun B : Finset α =>
        if B ⊆ support i then weight i * θ ^ (support i \ B).card else 0) hn hmem)

theorem sourceExtension_le_binomial_sum (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (W : Finset α) (μ : ℕ → ℝ)
    (hμ : ∀ B ∈ W.powerset, sourceDerivative I support weight θ B ≤ μ B.card) :
    sourceExtension I support weight θ W ≤
      ∑ j ∈ Finset.range (W.card + 1), (W.card.choose j : ℝ) * μ j := by
  calc
    sourceExtension I support weight θ W ≤
        ∑ B ∈ W.powerset, sourceDerivative I support weight θ B :=
      sourceExtension_le_powerset_derivative I support weight hθ hw W
    _ ≤ ∑ B ∈ W.powerset, μ B.card := Finset.sum_le_sum hμ
    _ = ∑ j ∈ Finset.range (W.card + 1), (W.card.choose j : ℝ) * μ j := by
      rw [Finset.sum_powerset]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_powersetCard]
      simp [nsmul_eq_mul]

theorem sourceExtension_le_uniform_binomial_sum (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (W : Finset α) (N : ℕ) (hWN : W.card ≤ N) (μ : ℕ → ℝ)
    (hμ0 : ∀ j, 0 ≤ μ j)
    (hμ : ∀ B, sourceDerivative I support weight θ B ≤ μ B.card) :
    sourceExtension I support weight θ W ≤
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * μ j := by
  calc
    sourceExtension I support weight θ W ≤
        ∑ j ∈ Finset.range (W.card + 1), (W.card.choose j : ℝ) * μ j :=
      sourceExtension_le_binomial_sum I support weight hθ hw W μ (fun B _ => hμ B)
    _ ≤ ∑ j ∈ Finset.range (W.card + 1), (N.choose j : ℝ) * μ j := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (hμ0 j)
      exact_mod_cast Nat.choose_le_choose j hWN
    _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * μ j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hWN))
      intro j _ _
      exact mul_nonneg (Nat.cast_nonneg _) (hμ0 j)

theorem selected_containment_pow_succ (I : Finset ι)
    (support : ι → Finset α) (weight : ι → ℝ) (W S : Finset α) (q : ℕ) :
    (if W ⊆ S then (containmentSum I support weight S) ^ (q + 1) else 0) =
      ∑ i ∈ I, weight i *
        (if W ∪ support i ⊆ S then (containmentSum I support weight S) ^ q else 0) := by
  classical
  by_cases hW : W ⊆ S
  · rw [if_pos hW]
    simp only [Finset.union_subset_iff, hW, true_and, pow_succ]
    simp only [containmentSum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : support i ⊆ S <;> simp [hi, mul_comm]
  · simp [hW, Finset.union_subset_iff]

theorem bernoulliMean_containment_pow_le (T : Finset α)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hIT : ∀ i ∈ I, support i ⊆ T) {θ K : ℝ}
    (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (L q : ℕ) (hsize : ∀ i ∈ I, (support i).card ≤ L)
    (hext : ∀ W : Finset α, W.card ≤ L*q → sourceExtension I support weight θ W ≤ K) :
    bernoulliMean T θ (fun S => (containmentSum I support weight S)^q) ≤ K^q := by
  classical
  let X := containmentSum I support weight
  suffices bound : ∀ z (W : Finset α), W ⊆ T → W.card + L*z ≤ L*q →
      bernoulliMean T θ (fun S => if W ⊆ S then X S ^ z else 0) ≤ θ^W.card * K^z by
    simpa [X] using bound q ∅ (Finset.empty_subset T) (by simp)
  intro z
  induction z with
  | zero => intro W hW _; simp [bernoulliMean_selected hW θ]
  | succ z ih =>
    intro W hW hroom
    simp_rw [X, selected_containment_pow_succ, bernoulliMean_sum, bernoulliMean_const_mul]
    calc
      _ ≤ ∑ i ∈ I, weight i * (θ^(W ∪ support i).card * K^z) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        apply ih _ (Finset.union_subset hW (hIT i hi))
        rw [Nat.mul_succ] at hroom
        have := Finset.card_union_le W (support i)
        have := hsize i hi
        omega
      _ = θ^W.card * sourceExtension I support weight θ W * K^z := by
        simp only [sourceExtension, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.union_comm, ← Finset.card_sdiff_add_card, pow_add]
        ring
      _ ≤ θ^W.card * K^(z+1) := by
        rw [pow_succ', ← mul_assoc]
        gcongr
        exact hext W (by omega)

theorem rawMoment_le_binomial (T : Finset α)
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hIT : ∀ i ∈ I, support i ⊆ T) {θ : ℝ} (hθ : 0 ≤ θ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (L q : ℕ) (hq : 1 ≤ q)
    (hsize : ∀ i ∈ I, (support i).card ≤ L) (μ : ℕ → ℝ)
    (hμ0 : ∀ j, 0 ≤ μ j) (hμzero : ∀ j, L < j → μ j = 0)
    (hμ : ∀ B, sourceDerivative I support weight θ B ≤ μ B.card) :
    bernoulliMean T θ (fun S => (containmentSum I support weight S) ^ q) ≤
      (∑ j ∈ Finset.range (L + 1), ((L * q).choose j : ℝ) * μ j) ^ q := by
  have hLq : L ≤ L * q := by nlinarith
  have hsum :
      (∑ j ∈ Finset.range (L * q + 1), ((L * q).choose j : ℝ) * μ j) =
        ∑ j ∈ Finset.range (L + 1), ((L * q).choose j : ℝ) * μ j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hLq))
    intro j _ hj
    have hjL : L < j := by
      have hn : ¬j < L + 1 := fun h => hj (Finset.mem_range.mpr h)
      omega
    rw [hμzero j hjL, mul_zero]
  refine bernoulliMean_containment_pow_le T I support weight hIT hθ ?_ hw L q hsize ?_
  · apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (Nat.cast_nonneg _) (hμ0 j)
  · intro W hW
    rw [← hsum]
    exact sourceExtension_le_uniform_binomial_sum I support weight hθ hw W (L * q)
      hW μ hμ0 hμ

end SourceExtension

end Green39Submission.RawMoments

end

section

namespace Green39Submission.DisjointSupport

open scoped BigOperators

universe u v w

theorem containmentSum_nonneg {α : Type u} {ι : Type v}
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (B : Finset α) :
    0 ≤ containmentSum I support weight B := by
  classical
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> simp_all

end Green39Submission.DisjointSupport

end

section

namespace Green39Submission.CodegreeMultiplicity

open scoped BigOperators Pointwise

universe u v

section Additive

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem nonzeroCodegreeBound_mono_input
    {A B : Finset G} {J : ℕ} (hAB : A ⊆ B)
    (hB : NonzeroCodegreeBound B J) : NonzeroCodegreeBound A J := by
  intro d hd
  apply le_trans (Finset.card_le_card ?_) (hB d hd)
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haA, hadA⟩
  exact Finset.mem_filter.mpr ⟨hAB haA, hAB hadA⟩

section Finite

variable [Fintype G]

theorem multiplicityCleanup_six_certificate {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A D : Finset G} {b : ℕ} (h : MultiplicityCleanup A D 6 b) :
    ∃ E : Finset G, E ⊆ A ∧ E.card ≤ b ∧
      ∀ x : G, representationCount (A \ E) D x ≤ 5 := by
  rcases h with ⟨E, hEA, hEb, hE⟩
  exact ⟨E, hEA, hEb, fun x => Nat.le_of_lt_succ (hE x)⟩

theorem common_target_card_le_codegree
    {A : Finset G} {J : ℕ} (hA : NonzeroCodegreeBound A J)
    {s t : G} (hst : s ≠ t) :
    (Finset.univ.filter (fun x : G => x - s ∈ A ∧ x - t ∈ A)).card ≤ J := by
  classical
  let sources := Finset.univ.filter (fun x : G => x - s ∈ A ∧ x - t ∈ A)
  let images := A.filter (fun a => a + (s - t) ∈ A)
  have hcard : sources.card ≤ images.card := by
    apply Finset.card_le_card_of_injOn (fun x : G => x - s)
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      apply Finset.mem_filter.mpr
      refine ⟨hx'.1, ?_⟩
      have heq : (x - s) + (s - t) = x - t := by abel
      rw [heq]
      exact hx'.2
    · intro x hx y hy hxy
      have heq := congrArg (fun z : G => z + s) hxy
      simpa only [sub_add_cancel] using heq
  exact le_trans hcard (hA (s - t) (sub_ne_zero.mpr hst))

theorem filtered_common_target_card_le_codegree
    {A : Finset G} {J : ℕ} (hA : NonzeroCodegreeBound A J)
    (T : Finset G) {s t : G} (hst : s ≠ t) :
    (T.filter (fun x => x - s ∈ A ∧ x - t ∈ A)).card ≤ J := by
  apply le_trans (Finset.card_le_card ?_) (common_target_card_le_codegree hA hst)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩

end Finite

end Additive

end Green39Submission.CodegreeMultiplicity

end

section

namespace Green39Submission.RichStar

open scoped BigOperators Pointwise

section NormalizedSourceDerivative

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

theorem normalized_sourceDerivative_eq_count {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι → Finset V) (d : ℕ) (θ : ℝ)
    (hdegree : ∀ i ∈ I, (support i).card = d) (hθ : θ ≠ 0)
    (B : Finset V) :
    RawMoments.sourceDerivative I support (fun _ => (θ ^ d)⁻¹) θ B =
      (θ ^ B.card)⁻¹ * ((I.filter (fun i => B ⊆ support i)).card : ℝ) := by
  classical
  unfold RawMoments.sourceDerivative
  have hterm (i : ι) (hi : i ∈ I) :
      (if B ⊆ support i then (θ ^ d)⁻¹ * θ ^ (support i \ B).card else 0) =
        (if B ⊆ support i then (θ ^ B.card)⁻¹ else 0) := by
    by_cases hB : B ⊆ support i
    · simp only [if_pos hB]
      have hcard : B.card + (support i \ B).card = d := by
        rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hB, hdegree i hi]
      have hp : θ ^ d = θ ^ B.card * θ ^ (support i \ B).card := by
        rw [← pow_add, hcard]
      rw [hp]
      have h₁ : θ ^ B.card ≠ 0 := pow_ne_zero _ hθ
      have h₂ : θ ^ (support i \ B).card ≠ 0 := pow_ne_zero _ hθ
      field_simp
    · simp only [if_neg hB]
  calc
    _ = ∑ i ∈ I, if B ⊆ support i then (θ ^ B.card)⁻¹ else 0 :=
      Finset.sum_congr rfl hterm
    _ = ∑ _i ∈ I.filter (fun i => B ⊆ support i), (θ ^ B.card)⁻¹ := by
      rw [Finset.sum_filter]
    _ = ((I.filter (fun i => B ⊆ support i)).card : ℝ) * (θ ^ B.card)⁻¹ := by
      simp [nsmul_eq_mul]
    _ = _ := mul_comm _ _

end NormalizedSourceDerivative

section ChosenRowStars

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def labelledRows (X : Finset G) (rows : G → Finset (Finset G)) :
    Finset (G × Finset G) :=
  X.biUnion (fun x => (rows x).image (fun Q => (x, Q)))

theorem mem_labelledRows {G : Type*} [AddCommGroup G] [DecidableEq G] {X : Finset G} {rows : G → Finset (Finset G)}
    {x : G} {Q : Finset G} :
    (x, Q) ∈ labelledRows X rows ↔ x ∈ X ∧ Q ∈ rows x := by
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨y, hy, hQ⟩
    rcases Finset.mem_image.mp hQ with ⟨R, hR, heq⟩
    cases heq
    exact ⟨hy, hR⟩
  · rintro ⟨hx, hQ⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_image.mpr ⟨Q, hQ, rfl⟩⟩

theorem card_labelledRows {G : Type*} [AddCommGroup G] [DecidableEq G] (X : Finset G) (rows : G → Finset (Finset G)) :
    (labelledRows X rows).card = ∑ x ∈ X, (rows x).card := by
  have hdisj : (X : Set G).PairwiseDisjoint
      (fun x => (rows x).image (fun Q => (x, Q))) := by
    intro x _hx y _hy hxy
    apply Finset.disjoint_left.mpr
    intro p hpx hpy
    rcases Finset.mem_image.mp hpx with ⟨Q, _hQ, hQp⟩
    rcases Finset.mem_image.mp hpy with ⟨R, _hR, hRp⟩
    exact hxy (congrArg Prod.fst (hQp.trans hRp.symm))
  rw [labelledRows, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro x _hx
  exact Finset.card_image_of_injective _
    (fun Q R h => (Prod.mk.inj h).2)

theorem filter_labelledRows (X : Finset G) (rows : G → Finset (Finset G))
    (P : G × Finset G → Prop) [DecidablePred P] :
    (labelledRows X rows).filter P =
      labelledRows X (fun x => (rows x).filter (fun Q => P (x, Q))) := by
  ext ⟨x, Q⟩
  simp [mem_labelledRows, and_assoc]

def chosenStars (X : Finset G) (W : G → Finset G) (d : ℕ) :
    Finset (G × Finset G) :=
  labelledRows X (fun x => (W x).powersetCard d)

theorem mem_chosenStars {X : Finset G} {W : G → Finset G}
    {d : ℕ} {i : G × Finset G} :
    i ∈ chosenStars X W d ↔ i.1 ∈ X ∧ i.2 ⊆ W i.1 ∧ i.2.card = d := by
  rcases i with ⟨x, Q⟩
  simp [chosenStars, mem_labelledRows]

theorem card_chosenStars {X : Finset G} {W : G → Finset G} {d M : ℕ}
    (hM : ∀ x ∈ X, (W x).card = M) :
    (chosenStars X W d).card = X.card * M.choose d := by
  rw [chosenStars, card_labelledRows]
  calc
    _ = ∑ _x ∈ X, M.choose d := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.card_powersetCard, hM x hx]
    _ = _ := by simp

theorem card_row_extensions {G : Type*} [AddCommGroup G] [DecidableEq G] (W B : Finset G) (d : ℕ) (hBd : B.card ≤ d) :
    ((W.powersetCard d).filter (fun Q => B ⊆ Q)).card =
      if B ⊆ W then (W.card - B.card).choose (d - B.card) else 0 := by
  by_cases hBW : B ⊆ W
  · rw [if_pos hBW]
    exact Finset.card_filter_powersetCard_subset B W d hBW hBd
  · rw [if_neg hBW]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    obtain ⟨hQW, hBQ⟩ := Finset.mem_filter.mp hQ
    exact hBW (hBQ.trans (Finset.mem_powersetCard.mp hQW).1)

theorem card_chosenStars_extensions {X : Finset G} {W : G → Finset G}
    {d M : ℕ} (hM : ∀ x ∈ X, (W x).card = M)
    (B : Finset G) (hBd : B.card ≤ d) :
    ((chosenStars X W d).filter (fun i => B ⊆ i.2)).card =
      (X.filter (fun x => B ⊆ W x)).card * (M - B.card).choose (d - B.card) := by
  rw [chosenStars, filter_labelledRows, card_labelledRows]
  calc
    _ = ∑ x ∈ X, if B ⊆ W x then (M - B.card).choose (d - B.card) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [card_row_extensions (W x) B d hBd, hM x hx]
    _ = ∑ _x ∈ X.filter (fun x => B ⊆ W x),
        (M - B.card).choose (d - B.card) := by rw [Finset.sum_filter]
    _ = _ := by simp

theorem card_rows_containing_source_le {A X B : Finset G} {W : G → Finset G}
    (hA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A) {t : G} (ht : t ∈ B) :
    (X.filter (fun x => B ⊆ W x)).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn (fun x => x - t)
  · intro x hx
    obtain ⟨hxX, hBW⟩ := Finset.mem_filter.mp hx
    exact hA x hxX t (hBW ht)
  · intro x _hx y _hy hxy
    exact sub_left_inj.mp hxy

theorem card_rows_containing_pair_le {A X B : Finset G} {W : G → Finset G}
    {J : ℕ} (hA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A)
    (hJ : ∀ t q : G, t ≠ q →
      (X.filter (fun x => x - t ∈ A ∧ x - q ∈ A)).card ≤ J)
    (hB : 2 ≤ B.card) :
    (X.filter (fun x => B ⊆ W x)).card ≤ J := by
  obtain ⟨t, ht, q, hq, htq⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  calc
    _ ≤ (X.filter (fun x => x - t ∈ A ∧ x - q ∈ A)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxX, hBW⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨hxX, hA x hxX t (hBW ht), hA x hxX q (hBW hq)⟩
    _ ≤ _ := hJ t q htq

noncomputable def chosenStarDerivativeBound
    (a J M d nValid : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then nValid else
    if j ≤ d then (θ ^ j)⁻¹ *
      (((if j = 1 then a else J) * (M - j).choose (d - j) : ℕ) : ℝ)
    else 0

theorem chosenStarDerivativeBound_nonneg (a J M d nValid j : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) : 0 ≤ chosenStarDerivativeBound a J M d nValid θ j := by
  unfold chosenStarDerivativeBound
  split_ifs <;> positivity

theorem chosenStarDerivativeBound_eq_zero (a J M d nValid j : ℕ) (θ : ℝ)
    (hj : d < j) : chosenStarDerivativeBound a J M d nValid θ j = 0 := by
  simp [chosenStarDerivativeBound, show j ≠ 0 by omega, show ¬ j ≤ d by omega]

theorem sourceDerivative_subfamily_le_profile [Fintype G]
    {A X : Finset G} {W : G → Finset G} {I : Finset (G × Finset G)}
    {d M J : ℕ} (hI : I ⊆ chosenStars X W d)
    (hM : ∀ x ∈ X, (W x).card = M)
    (hA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (B : Finset G) {θ : ℝ} (hθ : 0 < θ) :
    RawMoments.sourceDerivative I (fun i => i.2) (fun _ => (θ ^ d)⁻¹) θ B ≤
      chosenStarDerivativeBound A.card J M d I.card θ B.card := by
  have hd (i) (hi : i ∈ I) : i.2.card = d := (mem_chosenStars.mp (hI hi)).2.2
  rw [normalized_sourceDerivative_eq_count I _ d θ hd hθ.ne']
  by_cases h₀ : B.card = 0
  · simp [Finset.card_eq_zero.mp h₀, chosenStarDerivativeBound]
  by_cases hb : B.card ≤ d
  · simp only [chosenStarDerivativeBound, if_neg h₀, if_pos hb]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    apply (Finset.card_le_card (Finset.filter_subset_filter (fun i : G × Finset G => B ⊆ i.2) hI)).trans
    rw [card_chosenStars_extensions hM B hb]
    apply Nat.mul_le_mul_right
    split_ifs with h₁
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact card_rows_containing_source_le hA ht
    · exact card_rows_containing_pair_le hA
        (fun _ _ h => CodegreeMultiplicity.filtered_common_target_card_le_codegree hJ X h) (by omega)
  · have empty : I.filter (fun i => B ⊆ i.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hi
      exact hb ((Finset.card_le_card hs).trans_eq (hd i hi))
    simp [empty, chosenStarDerivativeBound, h₀, hb]

end ChosenRowStars

end Green39Submission.RichStar

end

section

namespace Green39Submission.RichStar

open scoped BigOperators Pointwise

section AdditiveSupports

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def inputSupport (x : G) (Q : Finset G) : Finset G :=
  Q.image (fun t => x - t)

theorem mem_inputSupport {x u : G} {Q : Finset G} :
    u ∈ inputSupport x Q ↔ ∃ t ∈ Q, x - t = u := by
  simp [inputSupport]

theorem mem_inputSupport_iff_rooted {x u : G} {Q : Finset G} :
    u ∈ inputSupport x Q ↔ x - u ∈ Q := by
  rw [mem_inputSupport]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · intro ht
    exact ⟨x - u, ht, by simp⟩

theorem inputSupport_subset_iff {x : G} {Q B : Finset G} :
    inputSupport x Q ⊆ B ↔ ∀ t ∈ Q, x - t ∈ B := by
  exact Finset.image_subset_iff

theorem card_inputSupport (x : G) (Q : Finset G) :
    (inputSupport x Q).card = Q.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact sub_right_inj.mp hab

def forbiddenSources (T D : Finset G) (x : G) (Q : Finset G) : Finset G :=
  T.filter (fun v => ∃ t ∈ Q, v - (x - t) ∈ D)

theorem mem_forbiddenSources {T D Q : Finset G} {x v : G} :
    v ∈ forbiddenSources T D x Q ↔
      v ∈ T ∧ ∃ t ∈ Q, v - (x - t) ∈ D := by
  simp [forbiddenSources]

theorem forbiddenSources_subset (T D : Finset G) (x : G) (Q : Finset G) :
    forbiddenSources T D x Q ⊆ T := by
  exact Finset.filter_subset _ _

theorem forbiddenSources_eq_biUnion (T D : Finset G) (x : G) (Q : Finset G) :
    forbiddenSources T D x Q =
      Q.biUnion (fun t => T.filter (fun v => v - (x - t) ∈ D)) := by
  ext v
  simp only [mem_forbiddenSources, Finset.mem_biUnion, Finset.mem_filter]
  aesop

theorem card_forbiddenSources_le_real {T D Q : Finset G} {x : G} {R : ℝ}
    (hR : ∀ t ∈ Q, ((T.filter (fun v => v - (x - t) ∈ D)).card : ℝ) ≤ R) :
    ((forbiddenSources T D x Q).card : ℝ) ≤ (Q.card : ℝ) * R := by
  rw [forbiddenSources_eq_biUnion]
  have hcard := Finset.card_biUnion_le
    (s := Q) (t := fun t => T.filter (fun v => v - (x - t) ∈ D))
  have hcast :
      ((Q.biUnion (fun t => T.filter (fun v => v - (x - t) ∈ D))).card : ℝ) ≤
        ∑ t ∈ Q, ((T.filter (fun v => v - (x - t) ∈ D)).card : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ ∑ t ∈ Q, ((T.filter (fun v => v - (x - t) ∈ D)).card : ℝ) := hcast
    _ ≤ ∑ _t ∈ Q, R := Finset.sum_le_sum hR
    _ = _ := by simp [nsmul_eq_mul]

theorem mem_protectedInputs_iff_of_mem
    {A E0 S D : Finset G} {u : G} (hu : u ∈ A) :
    u ∈ protectedInputs A E0 S D ↔
      u ∈ E0 ∨ ∃ s ∈ S, s - u ∈ D := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hE0 | hAS
    · exact Or.inl hE0
    · rcases Finset.mem_sub.mp (Finset.mem_inter.mp hAS).2 with
        ⟨s, hs, d, hd, heq⟩
      refine Or.inr ⟨s, hs, ?_⟩
      have hsd : s - u = d := by rw [← heq]; abel
      simpa only [hsd] using hd
  · rintro (hE0 | ⟨s, hs, hsD⟩)
    · exact Finset.mem_union.mpr (Or.inl hE0)
    · apply Finset.mem_union.mpr
      apply Or.inr
      exact Finset.mem_inter.mpr
        ⟨hu, Finset.mem_sub.mpr ⟨s, hs, s - u, hsD, by abel⟩⟩

theorem free_input_iff_ordinary_absent {A E0 T S D : Finset G} {u : G}
    (hST : S ⊆ T) (huA : u ∈ A) (huE0 : u ∉ E0) :
    u ∉ protectedInputs A E0 S D ↔
      Disjoint (RichStarGeometry.ordinarySources T D u) S := by
  constructor
  · intro hfree
    apply Finset.disjoint_left.mpr
    intro q hqV hqS
    apply hfree
    apply (mem_protectedInputs_iff_of_mem huA).mpr
    exact Or.inr ⟨q, hqS, (Finset.mem_filter.mp hqV).2⟩
  · intro hdisj huP
    rcases (mem_protectedInputs_iff_of_mem huA).mp huP with huE | ⟨q, hqS, hqu⟩
    · exact huE0 huE
    · have hqV : q ∈ RichStarGeometry.ordinarySources T D u :=
        Finset.mem_filter.mpr ⟨hST hqS, hqu⟩
      exact Finset.disjoint_left.mp hdisj hqV hqS

theorem rowStars_filter_eq (B S : Finset G) (x : G) (d : ℕ) :
    (S.powersetCard d).filter (fun Q => inputSupport x Q ⊆ B) =
      (S.filter (fun t => x - t ∈ B)).powersetCard d := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hQS, hcard⟩, hB⟩
    refine ⟨?_, hcard⟩
    intro t ht
    exact Finset.mem_filter.mpr
      ⟨hQS ht, inputSupport_subset_iff.mp hB t ht⟩
  · rintro ⟨hQ, hcard⟩
    refine ⟨⟨?_, hcard⟩, inputSupport_subset_iff.mpr ?_⟩
    · intro t ht
      exact (Finset.mem_filter.mp (hQ ht)).1
    · intro t ht
      exact (Finset.mem_filter.mp (hQ ht)).2

theorem card_rowStars (B S : Finset G) (x : G) (d : ℕ) :
    ((S.powersetCard d).filter (fun Q => inputSupport x Q ⊆ B)).card =
      (representationCount B S x).choose d := by
  rw [rowStars_filter_eq, Finset.card_powersetCard]
  rfl

variable [Fintype G]

def fullStarFamily (S : Finset G) (d : ℕ) : Finset (G × Finset G) :=
  Finset.univ ×ˢ (S.powersetCard d)

theorem mem_fullStarFamily {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {S Q : Finset G} {d : ℕ} {x : G} :
    (x, Q) ∈ fullStarFamily S d ↔ Q ⊆ S ∧ Q.card = d := by
  simp [fullStarFamily]

theorem fullStar_support_card {S : Finset G} {d : ℕ} {i : G × Finset G}
    (hi : i ∈ fullStarFamily S d) :
    (inputSupport i.1 i.2).card = d := by
  rw [card_inputSupport]
  exact (mem_fullStarFamily.mp hi).2

theorem card_fullStarFamily {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (S : Finset G) (d : ℕ) :
    (fullStarFamily S d).card = Fintype.card G * S.card.choose d := by
  simp [fullStarFamily]

theorem fullStar_containmentSum (B S : Finset G) (d : ℕ) (w : ℝ) :
    containmentSum (fullStarFamily S d)
        (fun i => inputSupport i.1 i.2) (fun _ => w) B =
      w * ∑ x : G, ((representationCount B S x).choose d : ℝ) := by
  classical
  have hrow (x : G) :
      (∑ Q ∈ S.powersetCard d, if inputSupport x Q ⊆ B then w else 0) =
        ((representationCount B S x).choose d : ℝ) * w := by
    calc
      _ = ∑ _Q ∈ (S.powersetCard d).filter (fun Q => inputSupport x Q ⊆ B), w := by
        rw [Finset.sum_filter]
      _ = (((S.powersetCard d).filter
          (fun Q => inputSupport x Q ⊆ B)).card : ℝ) * w := by
        simp [nsmul_eq_mul]
      _ = _ := by rw [card_rowStars]
  unfold containmentSum fullStarFamily
  rw [Finset.sum_product]
  simp_rw [hrow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _hx
  exact mul_comm _ _

end AdditiveSupports

section SourceStarMean

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

noncomputable def selectedAbsentTerm (θ : ℝ) (d : ℕ)
    (Q absent S : Finset V) : ℝ :=
  if Q ⊆ S ∧ Disjoint absent S then (θ ^ d)⁻¹ else 0

noncomputable def selectedAbsentSum (I : Finset ι)
    (positive absent : ι → Finset V) (d : ℕ) (θ : ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ I, selectedAbsentTerm θ d (positive i) (absent i) S

theorem mean_selectedAbsentTerm {T Q absent : Finset V} {d : ℕ} {θ : ℝ}
    (hQT : Q ⊆ T) (hVT : absent ⊆ T) (hQV : Disjoint Q absent)
    (hcard : Q.card = d) (hθ : θ ≠ 0) :
    bernoulliMean T θ (selectedAbsentTerm θ d Q absent) =
      (1 - θ) ^ absent.card := by
  calc
    _ = (θ ^ d)⁻¹ * bernoulliMean T θ
        (fun S => if Q ⊆ S ∧ Disjoint absent S then 1 else 0) := by
      rw [← SourceProbability.bernoulliMean_const_mul]
      apply SourceProbability.bernoulliMean_congr
      intro S _hST
      by_cases h : Q ⊆ S ∧ Disjoint absent S <;> simp [selectedAbsentTerm, h]
    _ = (θ ^ d)⁻¹ * (θ ^ Q.card * (1 - θ) ^ absent.card) := by
      rw [SourceProbability.bernoulliMean_selected_absent hQT hVT hQV]
    _ = _ := by
      rw [hcard, ← mul_assoc]
      simp [pow_ne_zero d hθ]

theorem mean_selectedAbsentSum {ι : Type*} [DecidableEq ι] (T : Finset V) (I : Finset ι)
    (positive absent : ι → Finset V) (d : ℕ) (θ : ℝ)
    (hvalid : ∀ i ∈ I, positive i ⊆ T ∧ absent i ⊆ T ∧
      Disjoint (positive i) (absent i) ∧ (positive i).card = d)
    (hθ : θ ≠ 0) :
    bernoulliMean T θ
        (fun S => ∑ i ∈ I, selectedAbsentTerm θ d (positive i) (absent i) S) =
      ∑ i ∈ I, (1 - θ) ^ (absent i).card := by
  rw [SourceProbability.bernoulliMean_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hp, ha, hpa, hd⟩ := hvalid i hi
  exact mean_selectedAbsentTerm hp ha hpa hd hθ

theorem mean_selectedAbsentSum_lower_real (T : Finset V) (I : Finset ι)
    (positive absent : ι → Finset V) (d : ℕ) (R θ : ℝ)
    (hvalid : ∀ i ∈ I, positive i ⊆ T ∧ absent i ⊆ T ∧
      Disjoint (positive i) (absent i) ∧ (positive i).card = d)
    (hR : ∀ i ∈ I, ((absent i).card : ℝ) ≤ R)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (I.card : ℝ) * (1 - R * θ) ≤
      bernoulliMean T θ
        (fun S => ∑ i ∈ I, selectedAbsentTerm θ d (positive i) (absent i) S) := by
  rw [mean_selectedAbsentSum T I positive absent d θ hvalid (ne_of_gt hθ)]
  calc
    _ = ∑ _i ∈ I, (1 - R * θ) := by simp [nsmul_eq_mul, mul_sub]
    _ ≤ ∑ i ∈ I, (1 - θ) ^ (absent i).card := by
      apply Finset.sum_le_sum
      intro i hi
      have hp : 1 - ((absent i).card : ℝ) * θ ≤
          (1 - θ) ^ (absent i).card := by
        have h := one_add_mul_le_pow (a := -θ) (by linarith) (absent i).card
        simpa only [mul_neg, sub_eq_add_neg] using h
      have hprod := mul_le_mul_of_nonneg_right (hR i hi) (le_of_lt hθ)
      linarith

end SourceStarMean

section SourceStarConcentration

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

open SourceProbability RawMoments

open scoped Classical

theorem selectedAbsentSum_nonneg {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (positive absent : ι → Finset V) (d : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (S : Finset V) :
    0 ≤ selectedAbsentSum I positive absent d θ S := by
  apply Finset.sum_nonneg
  intro i _hi
  unfold selectedAbsentTerm
  split_ifs
  · exact inv_nonneg.mpr (pow_nonneg hθ d)
  · exact le_rfl

theorem selectedAbsentSum_le_containmentSum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (positive absent : ι → Finset V) (d : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (S : Finset V) :
    selectedAbsentSum I positive absent d θ S ≤
      containmentSum I positive (fun _ => (θ ^ d)⁻¹) S := by
  classical
  unfold selectedAbsentSum containmentSum
  apply Finset.sum_le_sum
  intro i _hi
  by_cases hp : positive i ⊆ S
  · by_cases ha : Disjoint (absent i) S
    · simp [selectedAbsentTerm, hp, ha]
    · simp [selectedAbsentTerm, hp, ha, inv_nonneg.mpr (pow_nonneg hθ d)]
  · simp [selectedAbsentTerm, hp]

theorem mean_selectedAbsentSum_sq_le
    (T : Finset V) (I : Finset ι) (positive absent : ι → Finset V)
    (d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hIT : ∀ i ∈ I, positive i ⊆ T)
    (hdegree : ∀ i ∈ I, (positive i).card ≤ d)
    (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j)
    (hμzero : ∀ j, d < j → μ j = 0)
    (hμ : ∀ B, sourceDerivative I positive (fun _ => (θ ^ d)⁻¹) θ B ≤ μ B.card) :
    bernoulliMean T θ
        (fun S => (selectedAbsentSum I positive absent d θ S) ^ 2) ≤
      (∑ j ∈ Finset.range (d + 1), ((d * 2).choose j : ℝ) * μ j) ^ 2 := by
  calc
    _ ≤ bernoulliMean T θ
        (fun S => (containmentSum I positive (fun _ => (θ ^ d)⁻¹) S) ^ 2) := by
      apply bernoulliMean_mono T hθ hθ1
      intro S _hS
      exact pow_le_pow_left₀
        (selectedAbsentSum_nonneg I positive absent d hθ S)
        (selectedAbsentSum_le_containmentSum I positive absent d hθ S) 2
    _ ≤ _ := rawMoment_le_binomial T I positive (fun _ => (θ ^ d)⁻¹)
      hIT hθ (fun _i _hi => inv_nonneg.mpr (pow_nonneg hθ d))
      d 2 (by omega) hdegree μ hμ0 hμzero hμ

theorem mean_centered_square (T : Finset V) (θ a : ℝ)
    (f : Finset V → ℝ) :
    bernoulliMean T θ (fun S => (f S - a) ^ 2) =
      bernoulliMean T θ (fun S => (f S) ^ 2) -
        2 * a * bernoulliMean T θ f + a ^ 2 := by
  calc
    _ = bernoulliMean T θ
        (fun S => (f S) ^ 2 + (-2 * a) * f S + a ^ 2) := by
      apply bernoulliMean_congr
      intro S _hS
      ring
    _ = _ := by
      rw [bernoulliMean_add, bernoulliMean_add, bernoulliMean_const_mul,
        bernoulliMean_const]
      ring

theorem mean_selectedAbsentSum_centered_le
    (T : Finset V) (I : Finset ι) (positive absent : ι → Finset V)
    (d : ℕ) (R : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hvalid : ∀ i ∈ I, positive i ⊆ T ∧ absent i ⊆ T ∧
      Disjoint (positive i) (absent i) ∧ (positive i).card = d)
    (hR : ∀ i ∈ I, ((absent i).card : ℝ) ≤ R)
    (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j)
    (hμzero : ∀ j, d < j → μ j = 0)
    (hμ : ∀ B, sourceDerivative I positive (fun _ => (θ ^ d)⁻¹) θ B ≤ μ B.card) :
    bernoulliMean T θ
        (fun S => (selectedAbsentSum I positive absent d θ S - (I.card : ℝ)) ^ 2) ≤
      (∑ j ∈ Finset.range (d + 1), ((d * 2).choose j : ℝ) * μ j) ^ 2 -
        (I.card : ℝ) ^ 2 + 2 * (I.card : ℝ) ^ 2 * R * θ := by
  have hfirst : (I.card : ℝ) * (1 - R * θ) ≤
      bernoulliMean T θ (selectedAbsentSum I positive absent d θ) :=
    mean_selectedAbsentSum_lower_real T I positive absent d R θ hvalid hR hθ hθ1
  have hsecond := mean_selectedAbsentSum_sq_le T I positive absent d
    (le_of_lt hθ) hθ1 (fun i hi => (hvalid i hi).1)
    (fun i hi => le_of_eq (hvalid i hi).2.2.2) μ hμ0 hμzero hμ
  rw [mean_centered_square]
  have hcard : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 * (I.card : ℝ))
  nlinarith

theorem source_markov (T : Finset V) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (f : Finset V → ℝ) (t : ℝ)
    (hf : ∀ S, S ⊆ T → 0 ≤ f S) :
    t * bernoulliMean T θ (fun S => if t < f S then 1 else 0) ≤
      bernoulliMean T θ f := by
  have hpoint : ∀ S, S ⊆ T →
      t * (if t < f S then 1 else 0) ≤ f S := by
    intro S hS
    by_cases ht : t < f S
    · simpa only [if_pos ht, mul_one] using le_of_lt ht
    · simpa only [if_neg ht, mul_zero] using hf S hS
  have hm := bernoulliMean_mono T hθ hθ1 hpoint
  rwa [bernoulliMean_const_mul] at hm

theorem source_raw_moment_tail {ι : Type*} [DecidableEq ι]
    (T : Finset V) (I : Finset ι) (support : ι → Finset V) (weight : ι → ℝ)
    {θ t : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 < t)
    (hIT : ∀ i ∈ I, support i ⊆ T) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (d q : ℕ) (hq : 1 ≤ q) (hd : ∀ i ∈ I, (support i).card ≤ d)
    (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j)
    (hμzero : ∀ j, d < j → μ j = 0)
    (hμ : ∀ B, sourceDerivative I support weight θ B ≤ μ B.card) :
    bernoulliMean T θ
        (fun S => if t < containmentSum I support weight S then 1 else 0) ≤
      ((∑ j ∈ Finset.range (d + 1), ((d * q).choose j : ℝ) * μ j) / t) ^ q := by
  have hnonneg (S : Finset V) : 0 ≤ containmentSum I support weight S := by
    unfold containmentSum
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact hw i hi
    · exact le_rfl
  have hpoint : ∀ S, S ⊆ T →
      t ^ q * (if t < containmentSum I support weight S then 1 else 0) ≤
        (containmentSum I support weight S) ^ q := by
    intro S _hS
    by_cases h : t < containmentSum I support weight S
    · simpa only [if_pos h, mul_one] using pow_le_pow_left₀ ht.le h.le q
    · simpa only [if_neg h, mul_zero] using pow_nonneg (hnonneg S) q
  have hm := bernoulliMean_mono T hθ hθ1 hpoint
  rw [bernoulliMean_const_mul] at hm
  have hr := rawMoment_le_binomial T I support weight hIT hθ hw d q hq hd
    μ hμ0 hμzero hμ
  have hm' := le_trans hm hr
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos ht q)).mpr
  simpa only [mul_comm] using hm'

theorem mean_source_card (T : Finset V) (θ : ℝ) :
    bernoulliMean T θ (fun S => (S.card : ℝ)) = (T.card : ℝ) * θ := by
  have hcard (S : Finset V) (hST : S ⊆ T) :
      (S.card : ℝ) = ∑ t ∈ T, if ({t} : Finset V) ⊆ S then 1 else 0 := by
    have hfilter : T.filter (fun t => t ∈ S) = S := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hST h, h⟩⟩
    symm
    simp only [Finset.singleton_subset_iff]
    rw [← Finset.sum_filter, hfilter]
    simp
  calc
    _ = bernoulliMean T θ
        (fun S => ∑ t ∈ T, if ({t} : Finset V) ⊆ S then 1 else 0) :=
      bernoulliMean_congr T θ hcard
    _ = ∑ t ∈ T,
        bernoulliMean T θ (fun S => if ({t} : Finset V) ⊆ S then 1 else 0) :=
      bernoulliMean_sum T θ T _
    _ = ∑ _t ∈ T, θ := by
      apply Finset.sum_congr rfl
      intro t ht
      simpa using bernoulliMean_selected (Finset.singleton_subset_iff.mpr ht) θ
    _ = _ := by simp [nsmul_eq_mul]

theorem source_lower_tail_gap (T : Finset V) {θ a t : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hta : t ≤ a) (f : Finset V → ℝ) :
    (a - t) ^ 2 * bernoulliMean T θ (fun S => if f S < t then 1 else 0) ≤
      bernoulliMean T θ (fun S => (f S - a) ^ 2) := by
  have hpoint : ∀ S, S ⊆ T →
      (a - t) ^ 2 * (if f S < t then 1 else 0) ≤ (f S - a) ^ 2 := by
    intro S _hS
    by_cases h : f S < t
    · rw [if_pos h, mul_one]
      have hgap : 0 ≤ a - t := sub_nonneg.mpr hta
      have hdist : a - t ≤ a - f S := by linarith
      have hp := pow_le_pow_left₀ hgap hdist 2
      nlinarith
    · rw [if_neg h, mul_zero]
      exact sq_nonneg _
  have hm := bernoulliMean_mono T hθ hθ1 hpoint
  simpa only [bernoulliMean_const_mul] using hm

end SourceStarConcentration

section ActualAliasStars
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
open RichStarGeometry

theorem twice_card_invalidForbidden_le_of_good_target [Fintype G]
    {A W T D : Finset G} {x : G} {d : ℕ}
    (hd : 2 ≤ d) (hWT : W ⊆ T) (hWA : ∀ t ∈ W, x - t ∈ A)
    (hxloop : x ∉ loopTargets A T D) (hxwedge : x ∉ wedgeTargets A T D) :
    2 * ((W.powersetCard d).filter
        (fun Q => ¬ Disjoint Q (forbiddenSources T D x Q))).card ≤
      W.card * (W.card - 2).choose (d - 2) := by
  classical
  let bad := (W.powersetCard d).filter (fun Q => ¬ Disjoint Q (forbiddenSources T D x Q))
  let touches (t : G) (Q : Finset G) := t ∈ Q ∧ ∃ q ∈ Q, InternalAlias D x q t
  have unique {t q r : G} (ht : t ∈ W) (hq : q ∈ W) (hr : r ∈ W) :=
    unique_neighbor_of_not_mem hxwedge (hWT ht) (hWA t ht) (hWT hq)
      (hWA q hq) (hWT hr) (hWA r hr)
  have two (Q : Finset G) (hQ : Q ∈ bad) : 2 ≤ (W.filter (fun t => touches t Q)).card := by
    obtain ⟨hrow, hbad⟩ := Finset.mem_filter.mp hQ
    have hsub := (Finset.mem_powersetCard.mp hrow).1
    obtain ⟨q, hq, hq'⟩ := Finset.not_disjoint_iff.mp hbad
    obtain ⟨_, t, ht, h⟩ := mem_forbiddenSources.mp hq'
    have rel : InternalAlias D x q t := by
      rwa [InternalAlias, ← show q - (x - t) = q + t - x by abel]
    have diff : q ≠ t := by
      rintro rfl
      exact no_loop_of_not_mem hxloop (hWT (hsub hq)) (hWA q (hsub hq)) rel
    exact Finset.one_lt_card.mpr ⟨q, Finset.mem_filter.mpr
      ⟨hsub hq, hq, t, ht, (internalAlias_comm D x q t).mp rel⟩,
      t, Finset.mem_filter.mpr ⟨hsub ht, ht, q, hq, rel⟩, diff⟩
  have fiber (t : G) (ht : t ∈ W) :
      (bad.filter (touches t)).card ≤ (W.card - 2).choose (d - 2) := by
    by_cases h : ∃ q ∈ W, InternalAlias D x q t
    · obtain ⟨q, hq, ha⟩ := h
      have hqt : q ≠ t := by
        rintro rfl
        exact no_loop_of_not_mem hxloop (hWT hq) (hWA q hq) ha
      have hs : ({q,t} : Finset G) ⊆ W := Finset.insert_subset hq (Finset.singleton_subset_iff.mpr ht)
      have hc : ({q,t} : Finset G).card = 2 := by simp [hqt]
      have bound := Finset.card_filter_powersetCard_subset {q,t} W d hs (hc ▸ hd)
      rw [hc] at bound
      rw [← bound]
      apply Finset.card_le_card
      intro Q hQ
      obtain ⟨hb, htQ, r, hr, har⟩ := Finset.mem_filter.mp hQ
      have hrow := (Finset.mem_filter.mp hb).1
      have eq := unique ht ((Finset.mem_powersetCard.mp hrow).1 hr) hq har ha
      exact Finset.mem_filter.mpr ⟨hrow, Finset.insert_subset (eq ▸ hr) (Finset.singleton_subset_iff.mpr htQ)⟩
    · suffices bad.filter (touches t) = ∅ by simp [this]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      obtain ⟨hb, _, q, hq, ha⟩ := Finset.mem_filter.mp hQ
      exact h ⟨q, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).1 hq, ha⟩
  calc
    2 * bad.card = ∑ _ ∈ bad, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ Q ∈ bad, (W.filter (fun t => touches t Q)).card := Finset.sum_le_sum two
    _ = ∑ t ∈ W, (bad.filter (touches t)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ ∈ W, (W.card - 2).choose (d - 2) := Finset.sum_le_sum fiber
    _ = _ := by simp

end ActualAliasStars

section ValidChosenStars

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open RichStarGeometry

def validChosenStars (T D X : Finset G) (W : G → Finset G) (d : ℕ) :
    Finset (G × Finset G) :=
  (chosenStars X W d).filter
    (fun i => Disjoint i.2 (forbiddenSources T D i.1 i.2))

theorem mem_validChosenStars {T D X : Finset G} {W : G → Finset G}
    {d : ℕ} {i : G × Finset G} :
    i ∈ validChosenStars T D X W d ↔
      i ∈ chosenStars X W d ∧ Disjoint i.2 (forbiddenSources T D i.1 i.2) := by
  exact Finset.mem_filter

theorem validChosenStars_subset (T D X : Finset G) (W : G → Finset G) (d : ℕ) :
    validChosenStars T D X W d ⊆ chosenStars X W d := Finset.filter_subset _ _

theorem validChosenStars_source_data {T D X : Finset G} {W : G → Finset G}
    {d : ℕ} (hWT : ∀ x ∈ X, W x ⊆ T) :
    ∀ i ∈ validChosenStars T D X W d, i.2 ⊆ T ∧
      forbiddenSources T D i.1 i.2 ⊆ T ∧
      Disjoint i.2 (forbiddenSources T D i.1 i.2) ∧ i.2.card = d := by
  intro i hi
  have hi' := mem_validChosenStars.mp hi
  have hrow := mem_chosenStars.mp hi'.1
  exact ⟨hrow.2.1.trans (hWT i.1 hrow.1), forbiddenSources_subset T D i.1 i.2,
    hi'.2, hrow.2.2⟩

theorem validChosenStars_forbidden_bound {T D X : Finset G}
    {W : G → Finset G} {d : ℕ} {R : ℝ}
    (hR : ∀ x ∈ X, ∀ t ∈ W x, ((ordinarySources T D (x - t)).card : ℝ) ≤ R) :
    ∀ i ∈ validChosenStars T D X W d,
      ((forbiddenSources T D i.1 i.2).card : ℝ) ≤ (d : ℝ) * R := by
  intro i hi
  have hrow := mem_chosenStars.mp (mem_validChosenStars.mp hi).1
  have hb := card_forbiddenSources_le_real
    (T := T) (D := D) (Q := i.2) (x := i.1)
    (fun t ht => hR i.1 hrow.1 t (hrow.2.1 ht))
  simpa only [hrow.2.2] using hb

variable [Fintype G]

theorem twice_card_invalidChosenStars_le
    {A T D X : Finset G} {W : G → Finset G} {d M : ℕ}
    (hd : 2 ≤ d) (hM : ∀ x ∈ X, (W x).card = M)
    (hWT : ∀ x ∈ X, W x ⊆ T)
    (hWA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A)
    (hloop : ∀ x ∈ X, x ∉ loopTargets A T D)
    (hwedge : ∀ x ∈ X, x ∉ wedgeTargets A T D) :
    2 * ((chosenStars X W d).filter
      (fun i => ¬ Disjoint i.2 (forbiddenSources T D i.1 i.2))).card ≤
        X.card * M * (M - 2).choose (d - 2) := by
  rw [chosenStars, filter_labelledRows, card_labelledRows, Finset.mul_sum]
  calc
    _ ≤ ∑ _x ∈ X, M * (M - 2).choose (d - 2) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := twice_card_invalidForbidden_le_of_good_target hd (hWT x hx)
        (hWA x hx) (hloop x hx) (hwedge x hx)
      simpa only [hM x hx] using h
    _ = _ := by simp [Nat.mul_assoc]

theorem validChosenStars_card_loss_bound
    {A T D X : Finset G} {W : G → Finset G} {d M : ℕ}
    (hd : 2 ≤ d) (hM : ∀ x ∈ X, (W x).card = M)
    (hWT : ∀ x ∈ X, W x ⊆ T)
    (hWA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A)
    (hloop : ∀ x ∈ X, x ∉ loopTargets A T D)
    (hwedge : ∀ x ∈ X, x ∉ wedgeTargets A T D) :
    2 * (X.card * M.choose d) ≤
      2 * (validChosenStars T D X W d).card +
        X.card * M * (M - 2).choose (d - 2) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := chosenStars X W d)
    (fun i => Disjoint i.2 (forbiddenSources T D i.1 i.2))
  have hbad := twice_card_invalidChosenStars_le hd hM hWT hWA hloop hwedge
  have htotal := card_chosenStars (d := d) hM
  change (validChosenStars T D X W d).card +
    ((chosenStars X W d).filter
      (fun i => ¬ Disjoint i.2 (forbiddenSources T D i.1 i.2))).card =
    (chosenStars X W d).card at hpart
  nlinarith

theorem validChosenStars_card_three_quarters
    {A T D X : Finset G} {W : G → Finset G} {d M : ℕ}
    (hd : 2 ≤ d) (hM : ∀ x ∈ X, (W x).card = M)
    (hWT : ∀ x ∈ X, W x ⊆ T)
    (hWA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A)
    (hloop : ∀ x ∈ X, x ∉ loopTargets A T D)
    (hwedge : ∀ x ∈ X, x ∉ wedgeTargets A T D)
    (hsmall : 2 * M * (M - 2).choose (d - 2) ≤ M.choose d) :
    3 * (X.card * M.choose d) ≤ 4 * (validChosenStars T D X W d).card := by
  have hbound := validChosenStars_card_loss_bound hd hM hWT hWA hloop hwedge
  have hsmall' := Nat.mul_le_mul_left X.card hsmall
  nlinarith

theorem validChosenStars_centered_square_le
    {A T D X : Finset G} {W : G → Finset G} {d M J : ℕ} {R θ : ℝ}
    (hM : ∀ x ∈ X, (W x).card = M)
    (hWT : ∀ x ∈ X, W x ⊆ T)
    (hWA : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hR : ∀ x ∈ X, ∀ t ∈ W x, ((ordinarySources T D (x - t)).card : ℝ) ≤ R)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    let I := validChosenStars T D X W d
    let μ := chosenStarDerivativeBound A.card J M d I.card θ
    bernoulliMean T θ (fun S =>
        (selectedAbsentSum I (fun i => i.2)
          (fun i => forbiddenSources T D i.1 i.2) d θ S - (I.card : ℝ)) ^ 2) ≤
      (∑ j ∈ Finset.range (d + 1), ((d * 2).choose j : ℝ) * μ j) ^ 2 -
        (I.card : ℝ) ^ 2 + 2 * (I.card : ℝ) ^ 2 * ((d : ℝ) * R) * θ := by
  dsimp only
  apply mean_selectedAbsentSum_centered_le T (validChosenStars T D X W d)
    (fun i => i.2) (fun i => forbiddenSources T D i.1 i.2) d ((d : ℝ) * R)
    hθ hθ1 (validChosenStars_source_data hWT) (validChosenStars_forbidden_bound hR)
  · intro j
    exact chosenStarDerivativeBound_nonneg _ _ _ _ _ _ hθ.le
  · intro j hj
    exact chosenStarDerivativeBound_eq_zero _ _ _ _ _ _ _ hj
  · intro B
    exact sourceDerivative_subfamily_le_profile (validChosenStars_subset T D X W d)
      hM hWA hJ B hθ

end ValidChosenStars

section SelectedFreeStars

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def selectedFreeStars (T D X : Finset G) (W : G → Finset G) (d : ℕ)
    (S : Finset G) : Finset (G × Finset G) :=
  (validChosenStars T D X W d).filter
    (fun i => i.2 ⊆ S ∧ Disjoint (forbiddenSources T D i.1 i.2) S)

theorem mem_selectedFreeStars {T D X S : Finset G} {W : G → Finset G}
    {d : ℕ} {i : G × Finset G} :
    i ∈ selectedFreeStars T D X W d S ↔
      i ∈ validChosenStars T D X W d ∧
        i.2 ⊆ S ∧ Disjoint (forbiddenSources T D i.1 i.2) S := by
  exact Finset.mem_filter

theorem selectedFreeStars_inputSupport_free
    {A E0 T D X S : Finset G} {W : G → Finset G} {d : ℕ}
    (hST : S ⊆ T)
    (hinput : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A \ E0) :
    ∀ i ∈ selectedFreeStars T D X W d S,
      inputSupport i.1 i.2 ⊆ A \ protectedInputs A E0 S D := by
  intro i hi
  obtain ⟨hv, _, hfree⟩ := mem_selectedFreeStars.mp hi
  have row := mem_chosenStars.mp (mem_validChosenStars.mp hv).1
  apply inputSupport_subset_iff.mpr
  intro t ht
  obtain ⟨ha, he⟩ := Finset.mem_sdiff.mp (hinput i.1 row.1 t (row.2.1 ht))
  refine Finset.mem_sdiff.mpr ⟨ha, fun hp => ?_⟩
  rcases (mem_protectedInputs_iff_of_mem ha).mp hp with h | ⟨s, hs, h⟩
  · exact he h
  · exact Finset.disjoint_left.mp hfree (mem_forbiddenSources.mpr ⟨hST hs,t,ht,h⟩) hs

theorem selectedFreeStars_score_eq_containment
    {A E0 T D X S : Finset G} {W : G → Finset G} {d : ℕ}
    (hST : S ⊆ T)
    (hinput : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A \ E0) (θ : ℝ) :
    selectedAbsentSum (validChosenStars T D X W d) (fun i => i.2)
        (fun i => forbiddenSources T D i.1 i.2) d θ S =
      containmentSum (selectedFreeStars T D X W d S)
        (fun i => inputSupport i.1 i.2) (fun _ => (θ ^ d)⁻¹)
        (A \ protectedInputs A E0 S D) := by
  classical
  calc
    _ = ∑ _i ∈ selectedFreeStars T D X W d S, (θ ^ d)⁻¹ := by
      unfold selectedAbsentSum selectedFreeStars
      rw [Finset.sum_filter]
      rfl
    _ = _ := by
      unfold containmentSum
      apply Finset.sum_congr rfl
      intro i hi
      exact (if_pos (selectedFreeStars_inputSupport_free hST hinput i hi)).symm

theorem selectedFreeStars_subset_full [Fintype G]
    (T D X S : Finset G) (W : G → Finset G) (d : ℕ) :
    selectedFreeStars T D X W d S ⊆ fullStarFamily S d := by
  intro i hi
  have hi' := mem_selectedFreeStars.mp hi
  have hrow := mem_chosenStars.mp (mem_validChosenStars.mp hi'.1).1
  exact mem_fullStarFamily.mpr ⟨hi'.2.1, hrow.2.2⟩

end SelectedFreeStars

section RetainedRows

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open RichStarGeometry

theorem representationCount_le_after_deletion (A E T : Finset G) (x : G) :
    representationCount A T x ≤
      representationCount (A \ E) T x + representationCount E T x := by
  have hsub : T.filter (fun t => x - t ∈ A) ⊆
      T.filter (fun t => x - t ∈ A \ E) ∪ T.filter (fun t => x - t ∈ E) := by
    intro t ht
    obtain ⟨htT, hxtA⟩ := Finset.mem_filter.mp ht
    by_cases hxtE : x - t ∈ E
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨htT, hxtE⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨htT, Finset.mem_sdiff.mpr ⟨hxtA, hxtE⟩⟩))
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

variable [Fintype G]

theorem card_lostRows_mul_le {A E T X : Finset G} {M : ℕ}
    (hrich : ∀ x ∈ X, 2 * M ≤ representationCount A T x) :
    ((X.filter (fun x => representationCount (A \ E) T x < M)).card) * M ≤
      E.card * T.card := by
  let bad := X.filter (fun x => representationCount (A \ E) T x < M)
  have hrow : ∀ x ∈ bad, M ≤ representationCount E T x := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have h₁ := hrich x hx'.1
    have h₂ := representationCount_le_after_deletion A E T x
    omega
  calc
    _ = ∑ _x ∈ bad, M := by simp [bad]
    _ ≤ ∑ x ∈ bad, representationCount E T x := Finset.sum_le_sum hrow
    _ ≤ ∑ x : G, representationCount E T x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := sum_representationCount E T

theorem exists_retained_rows
    (A E T X Bad : Finset G) (M n : ℕ) (hM : 0 < M)
    (hrich : ∀ x ∈ X, 2 * M ≤ representationCount A T x)
    (hroom : (n + Bad.card) * M + E.card * T.card ≤ X.card * M) :
    ∃ X' : Finset G, X' ⊆ X ∧ X'.card = n ∧
      ∃ W : G → Finset G, ∀ x ∈ X', x ∉ Bad ∧ W x ⊆ T ∧
        (∀ t ∈ W x, x - t ∈ A \ E) ∧ (W x).card = M := by
  classical
  let low := X.filter (fun x => representationCount (A \ E) T x < M)
  let high := X.filter (fun x => M ≤ representationCount (A \ E) T x)
  have hpart : high.card + low.card = X.card := by
    simpa only [high, low, not_le] using
      Finset.card_filter_add_card_filter_not (s := X) (p := fun x => M ≤ representationCount (A \ E) T x)
  have hcover : high.card ≤ (high \ Bad).card + Bad.card := Finset.card_le_card_sdiff_add_card
  have hloss : low.card*M ≤ E.card*T.card := card_lostRows_mul_le hrich
  have hcount : n*M ≤ (high \ Bad).card*M := by
    nlinarith [Nat.mul_le_mul_right M hcover]
  obtain ⟨Y,hY,hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_mul_le_mul_right hcount hM)
  have rows (x) (hx : x ∈ Y) := Finset.exists_subset_card_eq
    ((Finset.mem_filter.mp (Finset.mem_sdiff.mp (hY hx)).1).2 :
      M ≤ (T.filter (fun t => x-t ∈ A \ E)).card)
  choose! W hW hM' using rows
  refine ⟨Y, hY.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)), hcard, W, ?_⟩
  intro x hx
  exact ⟨(Finset.mem_sdiff.mp (hY hx)).2, (hW x hx).trans (Finset.filter_subset _ _),
    fun t ht => (Finset.mem_filter.mp (hW x hx ht)).2, hM' x hx⟩

end RetainedRows

section DeletionRetention

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

def survivingFamily (I : Finset ι) (support : ι → Finset V)
    (B : Finset V) : Finset ι :=
  I.filter (fun i => support i ⊆ B)

theorem mem_survivingFamily {ι : Type*} [DecidableEq ι] {I : Finset ι} {support : ι → Finset V}
    {B : Finset V} {i : ι} :
    i ∈ survivingFamily I support B ↔ i ∈ I ∧ support i ⊆ B := by
  simp [survivingFamily]

theorem containmentSum_survivingFamily_of_subset {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι → Finset V) (weight : ι → ℝ)
    {B U : Finset V} (hBU : B ⊆ U) :
    containmentSum (survivingFamily I support U) support weight B =
      containmentSum I support weight B := by
  classical
  unfold survivingFamily containmentSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hB : support i ⊆ B
  · have hU : support i ⊆ U := hB.trans hBU
    simp [hB, hU]
  · simp [hB]

theorem containmentSum_mono_family {ι : Type*} [DecidableEq ι] {I J : Finset ι} (hIJ : I ⊆ J)
    (support : ι → Finset V) (weight : ι → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ weight i) (B : Finset V) :
    containmentSum I support weight B ≤ containmentSum J support weight B := by
  classical
  unfold containmentSum
  apply Finset.sum_le_sum_of_subset_of_nonneg hIJ
  intro i hi _hnot
  split_ifs
  · exact hw i hi
  · exact le_rfl

noncomputable def starInfluence (I : Finset ι) (support : ι → Finset V)
    (weight : ι → ℝ) (u : V) : ℝ :=
  ∑ i ∈ I, if u ∈ support i then weight i else 0

theorem containmentSum_le_deleted_add_influences {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι → Finset V) (weight : ι → ℝ)
    (B E : Finset V) (hw : ∀ i ∈ I, 0 ≤ weight i) :
    containmentSum I support weight B ≤
      containmentSum I support weight (B \ E) +
        ∑ u ∈ E, starInfluence I support weight u := by
  classical
  unfold containmentSum starInfluence
  rw [Finset.sum_comm (s := E), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have nonneg (v : V) : 0 ≤ (if v ∈ support i then weight i else 0) := by
    split_ifs <;> first | exact hw i hi | exact le_rfl
  have hsum := Finset.sum_nonneg (s := E) (fun v _ => nonneg v)
  by_cases hin : support i ⊆ B
  · by_cases hfree : Disjoint (support i) E
    · simpa [hin, Finset.subset_sdiff, hfree] using hsum
    · obtain ⟨u, hu, huE⟩ := Finset.not_disjoint_iff.mp hfree
      simpa [hin, Finset.subset_sdiff, hfree, hu] using
        Finset.single_le_sum (f := fun v => if v ∈ support i then weight i else 0)
          (fun v _ => nonneg v) huE
  · simpa [hin, Finset.subset_sdiff] using hsum

theorem retention_after_every_deletion
    (I : Finset ι) (support : ι → Finset V) (weight : ι → ℝ)
    (B : Finset V) (b : ℕ) (a K : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (ha : 0 < a)
    (hstart : a / 2 ≤ containmentSum I support weight B)
    (hK : ∀ u ∈ B, starInfluence I support weight u ≤ K)
    (hbudget : (b : ℝ) * K ≤ a / 8) (hKnonneg : 0 ≤ K) :
    ∀ E ⊆ B, E.card ≤ b →
      a / 4 < containmentSum I support weight (B \ E) := by
  intro E hEB hEb
  have h := Finset.sum_le_sum (fun u hu => hK u (hEB hu))
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hEb : (E.card : ℝ) ≤ b) hKnonneg
  linarith [containmentSum_le_deleted_add_influences I support weight B E hw]

end DeletionRetention

section ObservableRetention

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem selectedFreeStars_retains_observable
    {A E0 T D X S : Finset G} {W : G → Finset G} {d b : ℕ} {θ a K : ℝ}
    (hST : S ⊆ T)
    (hinput : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A \ E0)
    (hθ : 0 ≤ θ) (ha : 0 < a)
    (hstart : a / 2 ≤ selectedAbsentSum (validChosenStars T D X W d)
      (fun i => i.2) (fun i => forbiddenSources T D i.1 i.2) d θ S)
    (hK : ∀ u ∈ A \ protectedInputs A E0 S D,
      starInfluence (selectedFreeStars T D X W d S)
        (fun i => inputSupport i.1 i.2) (fun _ => (θ ^ d)⁻¹) u ≤ K)
    (hbudget : (b : ℝ) * K ≤ a / 8) (hKnonneg : 0 ≤ K) :
    ∀ E ⊆ A \ protectedInputs A E0 S D, E.card ≤ b →
      a / 4 < (θ ^ d)⁻¹ * ∑ x : G,
        ((representationCount ((A \ protectedInputs A E0 S D) \ E) S x).choose d : ℝ) := by
  have hw := inv_nonneg.mpr (pow_nonneg hθ d)
  rw [selectedFreeStars_score_eq_containment hST hinput θ] at hstart
  intro E hE he
  rw [← fullStar_containmentSum]
  exact (retention_after_every_deletion _ _ _ _ b a K (fun _ _ => hw) ha hstart hK
    hbudget hKnonneg E hE he).trans_le
      (containmentSum_mono_family (selectedFreeStars_subset_full T D X S W d)
        _ _ (fun _ _ => hw) _)

end ObservableRetention

section ObservableSliceTail

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

open DisjointSupport

def freeUniverseStars (U S : Finset G) (d : ℕ) : Finset (G × Finset G) :=
  survivingFamily (fullStarFamily S d) (fun i => inputSupport i.1 i.2) U

theorem mem_freeUniverseStars {U S : Finset G} {d : ℕ}
    {i : G × Finset G} :
    i ∈ freeUniverseStars U S d ↔
      i ∈ fullStarFamily S d ∧ inputSupport i.1 i.2 ⊆ U := by
  exact mem_survivingFamily

theorem freeUniverseStar_containmentSum {U B S : Finset G}
    (d : ℕ) (w : ℝ) (hBU : B ⊆ U) :
    containmentSum (freeUniverseStars U S d)
        (fun i => inputSupport i.1 i.2) (fun _ => w) B =
      w * ∑ x : G, ((representationCount B S x).choose d : ℝ) := by
  rw [freeUniverseStars, containmentSum_survivingFamily_of_subset
    (fullStarFamily S d) (fun i => inputSupport i.1 i.2) (fun _ => w) hBU]
  exact fullStar_containmentSum B S d w

theorem mean_freeUniverseStars_le (U S : Finset G) (n d : ℕ)
    (hn : n ≤ U.card) (w : ℝ) (hw : 0 ≤ w) :
    uniformMean (exactSlice U n)
        (containmentSum (freeUniverseStars U S d)
          (fun i => inputSupport i.1 i.2) (fun _ => w)) ≤
      (Fintype.card G : ℝ) * (S.card.choose d : ℝ) * w *
        ((n : ℝ) / (U.card : ℝ)) ^ d := by
  classical
  let I := freeUniverseStars U S d
  let ρ : ℝ := (n : ℝ) / (U.card : ℝ)
  have hρ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hterm (i : G × Finset G) (hi : i ∈ I) :
      uniformProb (exactSlice U n) (fun B => inputSupport i.1 i.2 ⊆ B) ≤ ρ ^ d := by
    have hi' := mem_freeUniverseStars.mp hi
    have hc := fullStar_support_card hi'.1
    simpa only [hc] using exactSlice_containment_le_pow U
      (inputSupport i.1 i.2) n hi'.2 hn
  have hcard : I.card ≤ Fintype.card G * S.card.choose d := by
    calc
      I.card ≤ (fullStarFamily S d).card := Finset.card_filter_le _ _
      _ = _ := card_fullStarFamily S d
  have hcard' : (I.card : ℝ) ≤ (Fintype.card G : ℝ) * (S.card.choose d : ℝ) := by
    exact_mod_cast hcard
  rw [uniformMean_containmentSum]
  calc
    _ ≤ ∑ _i ∈ I, w * ρ ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hterm i hi) hw
    _ = (I.card : ℝ) * (w * ρ ^ d) := by simp [nsmul_eq_mul]
    _ ≤ ((Fintype.card G : ℝ) * (S.card.choose d : ℝ)) * (w * ρ ^ d) :=
      mul_le_mul_of_nonneg_right hcard' (mul_nonneg hw (pow_nonneg hρ d))
    _ = _ := by dsimp [ρ]; ring

theorem observable_star_deletion_tail (U S : Finset G) (n d b : ℕ)
    (hn : n ≤ U.card) (w q : ℝ) (hw : 0 ≤ w) (hq : 0 < q) :
    uniformProb (exactSlice U n)
        (fun B => ∀ E ⊆ B, E.card ≤ b →
          q < w * ∑ x : G, ((representationCount (B \ E) S x).choose d : ℝ)) ≤
      (((Fintype.card G : ℝ) * (S.card.choose d : ℝ) * w *
        ((n : ℝ) / (U.card : ℝ)) ^ d) / q) ^ (b / d) := by
  classical
  let I := freeUniverseStars U S d
  let support : G × Finset G → Finset G := fun i => inputSupport i.1 i.2
  have hsub : ∀ i ∈ I, support i ⊆ U :=
    fun i hi => (mem_freeUniverseStars.mp hi).2
  have hd : ∀ i ∈ I, (support i).card ≤ d :=
    fun i hi => le_of_eq (fullStar_support_card (mem_freeUniverseStars.mp hi).1)
  have hbudget : d * (b / d) ≤ b := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self b d
  have hmean0 : 0 ≤ uniformMean (exactSlice U n)
      (containmentSum I support (fun _ => w)) := by
    apply uniformMean_nonneg
    intro B _hB
    exact containmentSum_nonneg I support (fun _ => w) (fun _i _hi => hw) B
  calc
    _ ≤ uniformProb (exactSlice U n)
        (fun B => ∀ E ⊆ B, E.card ≤ d * (b / d) →
          q < containmentSum I support (fun _ => w) (B \ E)) := by
      apply uniformProb_mono
      intro B hB hrob E hEB hEcard
      have hBU := (mem_exactSlice.mp hB).1
      have hfree : B \ E ⊆ U := Finset.sdiff_subset.trans hBU
      have heq := freeUniverseStar_containmentSum (S := S) d w hfree
      rw [heq]
      exact hrob E hEB (hEcard.trans hbudget)
    _ ≤ (uniformMean (exactSlice U n) (containmentSum I support (fun _ => w)) / q) ^
        (b / d) := weighted_deletion_bound U n hn I support (fun _ => w) hsub
          (fun _i _hi => hw) d hd (b / d) q hq
    _ ≤ _ := by
      apply pow_le_pow_left₀ (div_nonneg hmean0 hq.le)
      exact div_le_div_of_nonneg_right (mean_freeUniverseStars_le U S n d hn w hw) hq.le

end ObservableSliceTail

end Green39Submission.RichStar

end

section

namespace Green39Submission.RootedDerivativeBounds

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def rootedStars (S : Finset G) (W : G → Finset G) (d : ℕ) :
    Finset (G × Finset G) :=
  (RichStar.chosenStars S (fun t => W t ∩ S) d).filter (fun i => i.1 ∈ i.2)

theorem mem_rootedStars {S : Finset G} {W : G → Finset G} {d : ℕ}
    {i : G × Finset G} :
    i ∈ rootedStars S W d ↔
      i.1 ∈ S ∧ i.2 ⊆ W i.1 ∩ S ∧ i.2.card = d ∧ i.1 ∈ i.2 := by
  simp only [rootedStars, Finset.mem_filter, RichStar.mem_chosenStars]
  tauto

theorem rooted_support_subset {S : Finset G} {W : G → Finset G} {d : ℕ}
    {i : G × Finset G} (hi : i ∈ rootedStars S W d) : i.2 ⊆ S :=
  (mem_rootedStars.mp hi).2.1.trans Finset.inter_subset_right

theorem card_rooted_extensions_eq_sum
    (S : Finset G) (W : G → Finset G) (d : ℕ) (B : Finset G) :
    ((rootedStars S W d).filter (fun i => B ⊆ i.2)).card =
      ∑ t ∈ S, (((W t ∩ S).powersetCard d).filter
        (fun Q => insert t B ⊆ Q)).card := by
  have heq : (rootedStars S W d).filter (fun i => B ⊆ i.2) =
      RichStar.labelledRows S (fun t => ((W t ∩ S).powersetCard d).filter
        (fun Q => insert t B ⊆ Q)) := by
    ext ⟨t, Q⟩
    simp only [Finset.mem_filter, mem_rootedStars, RichStar.mem_labelledRows,
      Finset.mem_powersetCard, Finset.insert_subset_iff]
    tauto
  rw [heq, RichStar.card_labelledRows]

theorem card_row_extensions_le {V B : Finset G} {d M : ℕ}
    (hV : V.card ≤ M) (hBd : B.card ≤ d) :
    ((V.powersetCard d).filter (fun Q => B ⊆ Q)).card ≤
      (M - B.card).choose (d - B.card) := by
  rw [RichStar.card_row_extensions V B d hBd]
  split_ifs
  · exact Nat.choose_le_choose _ (Nat.sub_le_sub_right hV _)
  · exact Nat.zero_le _

theorem card_row_extensions_eq_zero_of_lt {G : Type*} [AddCommGroup G] [DecidableEq G] {V B : Finset G} {d : ℕ}
    (hBd : d < B.card) :
    ((V.powersetCard d).filter (fun Q => B ⊆ Q)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro Q hQ
  obtain ⟨hQV, hBQ⟩ := Finset.mem_filter.mp hQ
  have hc := Finset.card_le_card hBQ
  rw [(Finset.mem_powersetCard.mp hQV).2] at hc
  omega

theorem card_rooted_extensions_le
    {S : Finset G} {W : G → Finset G} {d M : ℕ}
    (hM : ∀ t ∈ S, (W t).card ≤ M)
    (B : Finset G) (hBd : B.card ≤ d) :
    ((rootedStars S W d).filter (fun i => B ⊆ i.2)).card ≤
      B.card * (M - B.card).choose (d - B.card) +
        if B.card < d then
          (S.filter (fun t => B ⊆ W t)).card *
            (M - (B.card + 1)).choose (d - (B.card + 1))
        else 0 := by
  classical
  let c := (M - B.card).choose (d - B.card)
  let e := (M - (B.card+1)).choose (d - (B.card+1))
  have row (t) (ht : t ∈ S) :
      (((W t ∩ S).powersetCard d).filter (fun Q => insert t B ⊆ Q)).card ≤
        (if t ∈ B then c else 0) + if B.card < d ∧ B ⊆ W t then e else 0 := by
    have cap := (Finset.card_le_card (Finset.inter_subset_left (s₂ := S))).trans (hM t ht)
    by_cases hm : t ∈ B
    · simp only [if_pos hm, Finset.insert_eq_of_mem hm]
      exact (card_row_extensions_le cap hBd).trans (Nat.le_add_right _ _)
    rw [if_neg hm, Nat.zero_add]
    have hc := Finset.card_insert_of_notMem hm
    by_cases hd : B.card < d
    · have hi : (insert t B).card ≤ d := by omega
      by_cases hb : B ⊆ W t
      · simpa [hd, hb, hc, e] using card_row_extensions_le cap hi
      · have hn : ¬ insert t B ⊆ W t ∩ S := fun h =>
          hb ((Finset.subset_insert _ _).trans (h.trans Finset.inter_subset_left))
        simp [hd, hb, RichStar.card_row_extensions _ _ _ hi, hn]
    · simp [hd, card_row_extensions_eq_zero_of_lt (show d < (insert t B).card by omega)]
  have hroots : (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  rw [card_rooted_extensions_eq_sum]
  apply (Finset.sum_le_sum row).trans
  rw [Finset.sum_add_distrib]
  by_cases hd : B.card < d <;>
    simpa [hd, ← Finset.sum_filter, c, e] using Nat.mul_le_mul_right c hroots

theorem card_rootedStars_le {S : Finset G} {W : G → Finset G} {d M : ℕ}
    (hM : ∀ t ∈ S, (W t).card ≤ M) :
    (rootedStars S W d).card ≤ S.card * (M - 1).choose (d - 1) := by
  have hc := card_rooted_extensions_le hM (∅ : Finset G) (Nat.zero_le d)
  by_cases hd : 0 < d
  · simpa [hd] using hc
  · have hz : (rootedStars S W d).card ≤ 0 := by simpa [hd] using hc
    exact hz.trans (Nat.zero_le _)

theorem card_rooted_extensions_le_of_root_cap
    {S B : Finset G} {W : G → Finset G} {d M R : ℕ}
    (hM : ∀ t ∈ S, (W t).card ≤ M) (hBd : B.card ≤ d)
    (hR : (S.filter (fun t => B ⊆ W t)).card ≤ R) :
    ((rootedStars S W d).filter (fun i => B ⊆ i.2)).card ≤
      B.card * (M - B.card).choose (d - B.card) +
        if B.card < d then R * (M - (B.card + 1)).choose (d - (B.card + 1))
        else 0 := by
  apply (card_rooted_extensions_le hM B hBd).trans
  apply Nat.add_le_add_left
  split_ifs
  · exact Nat.mul_le_mul_right _ hR
  · exact le_rfl

theorem card_eligible_roots_le_overlap
    {S T A B : Finset G} {W : G → Finset G} {u q : G} {R : ℕ}
    (hST : S ⊆ T) (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hq : q ∈ B) (hR : (T.filter (fun t => u + t - q ∈ A)).card ≤ R) :
    (S.filter (fun t => B ⊆ W t)).card ≤ R := by
  apply le_trans (Finset.card_le_card ?_) hR
  intro t ht
  obtain ⟨htS, hBW⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hST htS, hA t htS q (hBW hq)⟩

theorem card_eligible_roots_le_codegree
    {S A B : Finset G} {W : G → Finset G} {u : G} {J : ℕ}
    (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J) (hB : 2 ≤ B.card) :
    (S.filter (fun t => B ⊆ W t)).card ≤ J := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hc : (S.filter (fun t => B ⊆ W t)).card ≤
      (A.filter (fun a => a + (q₁ - q₂) ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun t => u + t - q₁)
    · intro t ht
      obtain ⟨htS, hBW⟩ := Finset.mem_filter.mp ht
      apply Finset.mem_filter.mpr
      refine ⟨hA t htS q₁ (hBW hq₁), ?_⟩
      have heq : (u + t - q₁) + (q₁ - q₂) = u + t - q₂ := by abel
      rw [heq]
      exact hA t htS q₂ (hBW hq₂)
    · intro t _ht s _hs hts
      exact add_left_cancel (sub_left_inj.mp hts)
  exact hc.trans (hJ (q₁ - q₂) (sub_ne_zero.mpr hne))

def rootedExtensionBound (nRoots Q J M d j : ℕ) : ℕ :=
  if j = 0 then nRoots * (M - 1).choose (d - 1) else
    if j ≤ d then
      j * (M - j).choose (d - j) +
        (if j < d then (if j = 1 then Q else J) *
          (M - (j + 1)).choose (d - (j + 1)) else 0)
    else 0

theorem card_subfamily_extensions_le_profile
    {S A : Finset G} {W : G → Finset G} {I : Finset (G × Finset G)}
    {u : G} {d M Q J : ℕ} (hI : I ⊆ rootedStars S W d)
    (hM : ∀ t ∈ S, (W t).card ≤ M)
    (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hQ : ∀ q ∈ S, (S.filter (fun t => u + t - q ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J) (B : Finset G) :
    (I.filter (fun i => B ⊆ i.2)).card ≤
      rootedExtensionBound S.card Q J M d B.card := by
  classical
  have hsub : I.filter (fun i => B ⊆ i.2) ⊆
      (rootedStars S W d).filter (fun i => B ⊆ i.2) := by
    intro i hi
    obtain ⟨hiI, hBi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hI hiI, hBi⟩
  by_cases hB0 : B.card = 0
  · have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    simpa [hBempty, rootedExtensionBound] using
      (Finset.card_le_card hI).trans (card_rootedStars_le hM)
  · by_cases hBd : B.card ≤ d
    · by_cases hBS : B ⊆ S
      · have hcap : (S.filter (fun t => B ⊆ W t)).card ≤
            if B.card = 1 then Q else J := by
          by_cases hB1 : B.card = 1
          · rw [if_pos hB1]
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact card_eligible_roots_le_overlap (Finset.Subset.refl S)
              hA hq (hQ q (hBS hq))
          · rw [if_neg hB1]
            exact card_eligible_roots_le_codegree hA hJ (by omega)
        exact (Finset.card_le_card hsub).trans (by
          simpa only [rootedExtensionBound, if_neg hB0, if_pos hBd] using
            card_rooted_extensions_le_of_root_cap hM hBd hcap)
      · have hz : I.filter (fun i => B ⊆ i.2) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hiI, hBi⟩ := Finset.mem_filter.mp hi
          exact hBS (hBi.trans (rooted_support_subset (hI hiI)))
        rw [hz, Finset.card_empty]
        exact Nat.zero_le _
    · have hz : I.filter (fun i => B ⊆ i.2) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hiI, hBi⟩ := Finset.mem_filter.mp hi
        have hc := Finset.card_le_card hBi
        rw [(mem_rootedStars.mp (hI hiI)).2.2.1] at hc
        exact hBd hc
      simp [hz, rootedExtensionBound, hB0, hBd]

noncomputable def rootedDerivativeBound
    (nRoots Q J M d : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  (θ ^ j)⁻¹ * (rootedExtensionBound nRoots Q J M d j : ℝ)

theorem sourceDerivative_subfamily_le_profile
    {S A : Finset G} {W : G → Finset G} {I : Finset (G × Finset G)}
    {u : G} {d M Q J : ℕ} (hI : I ⊆ rootedStars S W d)
    (hM : ∀ t ∈ S, (W t).card ≤ M)
    (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hQ : ∀ q ∈ S, (S.filter (fun t => u + t - q ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (B : Finset G) {θ : ℝ} (hθ : 0 < θ) :
    RawMoments.sourceDerivative I (fun i => i.2) (fun _ => (θ ^ d)⁻¹) θ B ≤
      rootedDerivativeBound S.card Q J M d θ B.card := by
  rw [RichStar.normalized_sourceDerivative_eq_count I (fun i => i.2) d θ
    (fun i hi => (mem_rootedStars.mp (hI hi)).2.2.1) (ne_of_gt hθ)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hθ.le _))
  exact_mod_cast card_subfamily_extensions_le_profile hI hM hA hQ hJ B

end Green39Submission.RootedDerivativeBounds

end

section

namespace Green39Submission.RichStar

open scoped BigOperators Pointwise Classical

open SourceProbability RootedDerivativeBounds

section RootedAdapters

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def eligibleSources (T D : Finset G) (u : G) : Finset G :=
  T \ RichStarGeometry.ordinarySources T D u

theorem mem_eligibleSources {T D : Finset G} {u q : G} :
    q ∈ eligibleSources T D u ↔ q ∈ T ∧ q - u ∉ D := by
  simp only [eligibleSources, Finset.mem_sdiff, RichStarGeometry.ordinarySources,
    Finset.mem_filter]
  tauto

theorem eligibleSources_subset (T D : Finset G) (u : G) :
    eligibleSources T D u ⊆ T := Finset.sdiff_subset

theorem source_subset_eligible_of_avoid {T D S : Finset G} {u : G}
    (hST : S ⊆ T) (havoid : Disjoint (RichStarGeometry.ordinarySources T D u) S) :
    S ⊆ eligibleSources T D u := by
  intro q hqS
  exact Finset.mem_sdiff.mpr
    ⟨hST hqS, fun hqV => Finset.disjoint_left.mp havoid hqV hqS⟩

def rootRows (X : Finset G) (W : G → Finset G) (u t : G) : Finset G :=
  if u + t ∈ X then W (u + t) else ∅

theorem mem_rootRows {X : Finset G} {W : G → Finset G} {u t q : G} :
    q ∈ rootRows X W u t ↔ u + t ∈ X ∧ q ∈ W (u + t) := by
  by_cases h : u + t ∈ X <;> simp [rootRows, h]

theorem rootRows_card_le {X : Finset G} {W : G → Finset G} {M : ℕ}
    (hM : ∀ x ∈ X, (W x).card = M) (u t : G) :
    (rootRows X W u t).card ≤ M := by
  by_cases h : u + t ∈ X
  · simp [rootRows, h, hM (u + t) h]
  · simp [rootRows, h]

theorem rootRows_geometry {A X : Finset G} {W : G → Finset G}
    (hA : ∀ x ∈ X, ∀ q ∈ W x, x - q ∈ A) (u t : G) :
    ∀ q ∈ rootRows X W u t, u + t - q ∈ A := by
  intro q hq
  obtain ⟨hx, hqW⟩ := mem_rootRows.mp hq
  exact hA (u + t) hx q hqW

theorem eligible_root_overlap_cap {A T D : Finset G} {Q : ℕ}
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun t => t - v ∈ A)).card ≤ Q)
    (u : G) :
    ∀ q ∈ eligibleSources T D u,
      ((eligibleSources T D u).filter (fun t => u + t - q ∈ A)).card ≤ Q := by
  intro q hq
  have hq' := mem_eligibleSources.mp hq
  calc
    _ ≤ (T.filter (fun t => t - (q - u) ∈ A)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨htE, htA⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨eligibleSources_subset T D u htE, ?_⟩
      have heq : t - (q - u) = u + t - q := by abel
      rwa [heq]
    _ ≤ _ := hQ (q - u) hq'.2

theorem rootedDerivativeBound_nonneg (nRoots Q J M d j : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) : 0 ≤ rootedDerivativeBound nRoots Q J M d θ j := by
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ _)) (Nat.cast_nonneg _)

theorem rootedDerivativeBound_eq_zero_of_lt (nRoots Q J M d j : ℕ) (θ : ℝ)
    (hj : d < j) : rootedDerivativeBound nRoots Q J M d θ j = 0 := by
  simp [rootedDerivativeBound, rootedExtensionBound, show j ≠ 0 by omega,
    show ¬ j ≤ d by omega]

theorem rootedDerivativeBound_mono_roots {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (Q J M d j : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    rootedDerivativeBound n₁ Q J M d θ j ≤
      rootedDerivativeBound n₂ Q J M d θ j := by
  have hc : rootedExtensionBound n₁ Q J M d j ≤
      rootedExtensionBound n₂ Q J M d j := by
    by_cases hj : j = 0
    · simp only [rootedExtensionBound, if_pos hj]
      exact Nat.mul_le_mul_right _ hn
    · simp only [rootedExtensionBound, if_neg hj, le_refl]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hθ _))
  exact_mod_cast hc

theorem eligible_root_derivative_bound
    {A T D X : Finset G} {W : G → Finset G} {M d Q J nRoots : ℕ}
    (hT : T.card ≤ nRoots) (hM : ∀ x ∈ X, (W x).card = M)
    (hA : ∀ x ∈ X, ∀ q ∈ W x, x - q ∈ A)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun t => t - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (u : G) (B : Finset G) {θ : ℝ} (hθ : 0 < θ) :
    RawMoments.sourceDerivative
        (rootedStars (eligibleSources T D u) (rootRows X W u) d)
        (fun i => i.2) (fun _ => (θ ^ d)⁻¹) θ B ≤
      rootedDerivativeBound nRoots Q J M d θ B.card := by
  have hc : (eligibleSources T D u).card ≤ nRoots :=
    (Finset.card_le_card (eligibleSources_subset T D u)).trans hT
  exact (RootedDerivativeBounds.sourceDerivative_subfamily_le_profile
    (Finset.Subset.refl _) (fun t _ht => rootRows_card_le hM u t)
    (fun t _ht => rootRows_geometry hA u t)
    (eligible_root_overlap_cap hQ u) hJ B hθ).trans
      (rootedDerivativeBound_mono_roots hc Q J M d B.card hθ.le)

theorem starInfluence_const_eq_card {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι → Finset G) (w : ℝ) (u : G) :
    starInfluence I support (fun _ => w) u =
      ((I.filter (fun i => u ∈ support i)).card : ℝ) * w := by
  unfold starInfluence
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem containmentSum_const_eq_card {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι → Finset G) (w : ℝ) (S : Finset G) :
    containmentSum I support (fun _ => w) S =
      ((I.filter (fun i => support i ⊆ S)).card : ℝ) * w := by
  classical
  unfold containmentSum
  calc
    _ = ∑ _i ∈ I.filter (fun i => support i ⊆ S), w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases h : support i ⊆ S <;> simp [h]
    _ = _ := by simp [nsmul_eq_mul]

theorem selected_influence_le_rooted
    {T D X S : Finset G} {W : G → Finset G} {d : ℕ} {u : G} {θ : ℝ}
    (hSE : S ⊆ eligibleSources T D u) (hθ : 0 ≤ θ) :
    starInfluence (selectedFreeStars T D X W d S)
        (fun i => inputSupport i.1 i.2) (fun _ => (θ ^ d)⁻¹) u ≤
      containmentSum (rootedStars (eligibleSources T D u) (rootRows X W u) d)
        (fun i => i.2) (fun _ => (θ ^ d)⁻¹) S := by
  classical
  rw [starInfluence_const_eq_card, containmentSum_const_eq_card]
  have hc :
      ((selectedFreeStars T D X W d S).filter
        (fun i => u ∈ inputSupport i.1 i.2)).card ≤
      ((rootedStars (eligibleSources T D u) (rootRows X W u) d).filter
        (fun i => i.2 ⊆ S)).card := by
    apply Finset.card_le_card_of_injOn (fun i : G × Finset G => (i.1 - u, i.2))
    · intro i hi
      obtain ⟨hiF, hiu⟩ := Finset.mem_filter.mp hi
      have hi' := mem_selectedFreeStars.mp hiF
      have hrow := mem_chosenStars.mp (mem_validChosenStars.mp hi'.1).1
      have hroot : i.1 - u ∈ i.2 := mem_inputSupport_iff_rooted.mp hiu
      have htarget : u + (i.1 - u) = i.1 := by abel
      apply Finset.mem_filter.mpr
      refine ⟨mem_rootedStars.mpr ⟨hSE (hi'.2.1 hroot), ?_, hrow.2.2, hroot⟩,
        hi'.2.1⟩
      intro q hq
      apply Finset.mem_inter.mpr
      refine ⟨mem_rootRows.mpr ?_, hSE (hi'.2.1 hq)⟩
      simpa only [htarget] using And.intro hrow.1 (hrow.2.1 hq)
    · intro i _hi j _hj hij
      change (i.1 - u, i.2) = (j.1 - u, j.2) at hij
      exact Prod.ext (sub_left_inj.mp (Prod.mk.inj hij).1) (Prod.mk.inj hij).2
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg hθ _))
  exact_mod_cast hc

end RootedAdapters

section ConditionalInfluence

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem source_joint_avoid_event_le {G : Type*} [AddCommGroup G] [DecidableEq G] {T V : Finset G} (hVT : V ⊆ T)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (event : Finset G → Prop) :
    bernoulliMean T θ (fun S => if Disjoint V S ∧ event S then 1 else 0) ≤
      bernoulliMean (T \ V) θ (fun S => if event S then 1 else 0) := by
  have heq :
      bernoulliMean T θ (fun S => if Disjoint V S ∧ event S then 1 else 0) =
        (1 - θ) ^ V.card *
          bernoulliMean (T \ V) θ (fun S => if event S then 1 else 0) := by
    calc
      _ = bernoulliMean T θ
          (fun S => if Disjoint V S then (if event S then 1 else 0) else 0) := by
        apply bernoulliMean_congr
        intro S _hS
        by_cases hv : Disjoint V S <;> by_cases he : event S <;> simp [hv, he]
      _ = _ := bernoulliMean_avoid hVT θ _
  have hfactor : (1 - θ) ^ V.card ≤ 1 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - θ)
      (by linarith : 1 - θ ≤ 1) V.card
    simpa using h
  have hmean0 : 0 ≤ bernoulliMean (T \ V) θ (fun S => if event S then 1 else 0) := by
    apply bernoulliMean_nonneg _ hθ hθ1
    intro S _hS
    split_ifs <;> norm_num
  rw [heq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hmean0

theorem free_input_influence_tail
    {A E0 T D X : Finset G} {W : G → Finset G}
    {M d Q J nRoots z : ℕ} {θ t : ℝ}
    (hT : T.card ≤ nRoots) (hM : ∀ x ∈ X, (W x).card = M)
    (hA : ∀ x ∈ X, ∀ q ∈ W x, x - q ∈ A)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun s => s - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 < t) (hz : 1 ≤ z)
    {u : G} (hu : u ∈ A \ E0) :
    bernoulliMean T θ (fun S =>
      if u ∉ protectedInputs A E0 S D ∧
          t < starInfluence (selectedFreeStars T D X W d S)
            (fun i => inputSupport i.1 i.2) (fun _ => (θ ^ d)⁻¹) u
        then 1 else 0) ≤
      ((∑ j ∈ Finset.range (d + 1), ((d * z).choose j : ℝ) *
        rootedDerivativeBound nRoots Q J M d θ j) / t) ^ z := by
  let V := RichStarGeometry.ordinarySources T D u
  let E := eligibleSources T D u
  let I := rootedStars E (rootRows X W u) d
  let Z := containmentSum I (fun i => i.2) (fun _ => (θ ^ d)⁻¹)
  have hVT : V ⊆ T := Finset.filter_subset _ _
  have hpoint : ∀ S, S ⊆ T →
      (if u ∉ protectedInputs A E0 S D ∧
          t < starInfluence (selectedFreeStars T D X W d S)
            (fun i => inputSupport i.1 i.2) (fun _ => (θ ^ d)⁻¹) u then (1 : ℝ) else 0) ≤
        (if Disjoint V S ∧ t < Z S then 1 else 0) := by
    intro S hST
    by_cases hbad : u ∉ protectedInputs A E0 S D ∧
        t < starInfluence (selectedFreeStars T D X W d S)
          (fun i => inputSupport i.1 i.2) (fun _ => (θ ^ d)⁻¹) u
    · have havoid : Disjoint V S :=
        (free_input_iff_ordinary_absent hST (Finset.mem_sdiff.mp hu).1
          (Finset.mem_sdiff.mp hu).2).mp hbad.1
      have hSE := source_subset_eligible_of_avoid hST havoid
      have hdom := selected_influence_le_rooted (d := d) (W := W) (X := X) hSE hθ.le
      have hhigh : t < Z S := hbad.2.trans_le hdom
      simp only [if_pos hbad, if_pos (And.intro havoid hhigh), le_refl]
    · rw [if_neg hbad]
      split_ifs <;> norm_num
  calc
    _ ≤ bernoulliMean T θ (fun S => if Disjoint V S ∧ t < Z S then 1 else 0) :=
      bernoulliMean_mono T hθ.le hθ1 hpoint
    _ ≤ bernoulliMean E θ (fun S => if t < Z S then 1 else 0) :=
      source_joint_avoid_event_le hVT hθ.le hθ1 (fun S => t < Z S)
    _ ≤ _ := by
      apply source_raw_moment_tail E I (fun i => i.2) (fun _ => (θ ^ d)⁻¹)
        hθ.le hθ1 ht
        (fun _i hi => rooted_support_subset hi)
        (fun _i _hi => inv_nonneg.mpr (pow_nonneg hθ.le d)) d z hz
        (fun _i hi => le_of_eq (mem_rootedStars.mp hi).2.2.1)
      · intro j
        exact rootedDerivativeBound_nonneg _ _ _ _ _ _ hθ.le
      · intro j hj
        exact rootedDerivativeBound_eq_zero_of_lt _ _ _ _ _ _ _ hj
      · intro B
        exact eligible_root_derivative_bound hT hM hA hQ hJ u B hθ

end ConditionalInfluence

section SourceSeed

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem exists_source_seed {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T U : Finset G) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (score : Finset G → ℝ) (influence : G → Finset G → ℝ)
    (free : G → Finset G → Prop) [∀ u S, Decidable (free u S)] (a sizeCap K : ℝ)
    (hfail : bernoulliMean T θ (fun S => if score S < a then 1 else 0) +
      bernoulliMean T θ (fun S => if sizeCap < (S.card : ℝ) then 1 else 0) +
      (∑ u ∈ U, bernoulliMean T θ
        (fun S => if free u S ∧ K < influence u S then 1 else 0)) < 1) :
    ∃ S ⊆ T, a ≤ score S ∧ (S.card : ℝ) ≤ sizeCap ∧
      ∀ u ∈ U, free u S → influence u S ≤ K := by
  by_contra hnone
  have hpoint : ∀ S, S ⊆ T → (1 : ℝ) ≤
      (if score S < a then 1 else 0) +
        (if sizeCap < (S.card : ℝ) then 1 else 0) +
        ∑ u ∈ U, if free u S ∧ K < influence u S then 1 else 0 := by
    intro S hST
    have hsum : (0 : ℝ) ≤ ∑ u ∈ U,
        if free u S ∧ K < influence u S then 1 else 0 := by
      apply Finset.sum_nonneg
      intro u _hu
      split_ifs <;> norm_num
    have hsize0 : (0 : ℝ) ≤ if sizeCap < (S.card : ℝ) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hy : score S < a
    · rw [if_pos hy]
      linarith
    · by_cases hs : sizeCap < (S.card : ℝ)
      · rw [if_neg hy, if_pos hs]
        linarith
      · have hbad : ∃ u ∈ U, free u S ∧ K < influence u S := by
          by_contra h
          apply hnone
          refine ⟨S, hST, by linarith, by linarith, ?_⟩
          intro u hu hfree
          by_contra hhigh
          exact h ⟨u, hu, hfree, by linarith⟩
        obtain ⟨u, hu, hbad⟩ := hbad
        have hentry : (1 : ℝ) ≤ ∑ v ∈ U,
            if free v S ∧ K < influence v S then 1 else 0 := by
          have hn (v : G) (_hv : v ∈ U) :
              (0 : ℝ) ≤ if free v S ∧ K < influence v S then 1 else 0 := by
            split_ifs <;> norm_num
          simpa only [if_pos hbad] using Finset.single_le_sum hn hu
        simpa only [if_neg hy, if_neg hs, zero_add] using hentry
  have hm := bernoulliMean_mono T hθ hθ1 hpoint
  rw [bernoulliMean_one, bernoulliMean_add, bernoulliMean_add,
    bernoulliMean_sum] at hm
  linarith

omit [AddCommGroup G] in
theorem source_size_tail_le_half_uniform (T : Finset G) {nRoots : ℕ}
    (hT : T.card ≤ nRoots) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    bernoulliMean T θ
      (fun S => if 2 * (nRoots : ℝ) * θ < (S.card : ℝ) then 1 else 0) ≤ 1/2 := by
  rcases Nat.eq_zero_or_pos nRoots with rfl | hn
  · simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hT), bernoulliMean, bernoulliWeight]
  have hm := source_markov T hθ.le hθ1 (fun S => (S.card:ℝ))
    (2*(nRoots:ℝ)*θ) (fun _ _ => Nat.cast_nonneg _)
  rw [mean_source_card] at hm
  have hcap := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT : (T.card:ℝ) ≤ nRoots) hθ.le
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
  apply le_of_mul_le_mul_left (a := (nRoots:ℝ)*θ) _ (by positivity)
  linarith only [hm,hcap]

theorem valid_free_star_lower_tail
    [Fintype G] {A T D X : Finset G} {W : G → Finset G}
    {d M J : ℕ} {R θ a : ℝ}
    (hM : ∀ x ∈ X, (W x).card = M)
    (hWT : ∀ x ∈ X, W x ⊆ T)
    (hWA : ∀ x ∈ X, ∀ q ∈ W x, x - q ∈ A)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hR : ∀ x ∈ X, ∀ q ∈ W x,
      ((RichStarGeometry.ordinarySources T D (x - q)).card : ℝ) ≤ R)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : a / 2 < ((validChosenStars T D X W d).card : ℝ)) :
    let I := validChosenStars T D X W d
    let μ := chosenStarDerivativeBound A.card J M d I.card θ
    bernoulliMean T θ (fun S =>
      if selectedAbsentSum I (fun i => i.2)
        (fun i => forbiddenSources T D i.1 i.2) d θ S < a / 2 then 1 else 0) ≤
      ((∑ j ∈ Finset.range (d + 1), ((d * 2).choose j : ℝ) * μ j) ^ 2 -
        (I.card : ℝ) ^ 2 + 2 * (I.card : ℝ) ^ 2 * ((d : ℝ) * R) * θ) /
          ((I.card : ℝ) - a / 2) ^ 2 := by
  dsimp only
  have htail := source_lower_tail_gap T hθ.le hθ1 hgap.le
    (selectedAbsentSum (validChosenStars T D X W d) (fun i => i.2)
      (fun i => forbiddenSources T D i.1 i.2) d θ)
  have hvar := validChosenStars_centered_square_le (d := d) hM hWT hWA hJ hR hθ hθ1
  have hcombined := htail.trans hvar
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hgap) 2)).mpr
  simpa only [mul_comm] using hcombined

end SourceSeed

section FixedPriorMean

theorem normalized_choose_density_le (m d : ℕ) {θ ρ C : ℝ}
    (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hcap : (m : ℝ) * ρ ≤ C * θ) :
    (m.choose d : ℝ) * (θ ^ d)⁻¹ * ρ ^ d ≤ C ^ d / (d.factorial : ℝ) := by
  have hc : (m.choose d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) :=
    Nat.choose_le_pow_div d m
  have hratio : (m : ℝ) * ρ / θ ≤ C := (div_le_iff₀ hθ).mpr hcap
  calc
    _ ≤ ((m : ℝ) ^ d / (d.factorial : ℝ)) * (θ ^ d)⁻¹ * ρ ^ d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (pow_nonneg hθ.le d)))
        (pow_nonneg hρ d)
    _ = (((m : ℝ) * ρ / θ) ^ d) / (d.factorial : ℝ) := by
      rw [div_pow, mul_pow]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ) hθ.le) hratio d)
      (Nat.cast_nonneg _)

theorem source_density_cap {s : ℕ} {k θ ρ c : ℝ}
    (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hs : (s : ℝ) ≤ (2 * c) * k * θ) (hρcap : ρ ≤ 2 / k) :
    (s : ℝ) * ρ ≤ (4 * c) * θ := by
  calc
    _ ≤ ((2 * c) * k * θ) * (2 / k) :=
      mul_le_mul hs hρcap hρ ((Nat.cast_nonneg _).trans hs)
    _ = _ := by field_simp [hk.ne']; ring

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem normalized_star_mean_budget_le {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (U S : Finset G) (n d : ℕ)
    {θ C : ℝ} (hθ : 0 < θ)
    (hcap : (S.card : ℝ) * ((n : ℝ) / (U.card : ℝ)) ≤ C * θ) :
    (Fintype.card G : ℝ) * (S.card.choose d : ℝ) * (θ ^ d)⁻¹ *
        ((n : ℝ) / (U.card : ℝ)) ^ d ≤
      (Fintype.card G : ℝ) * C ^ d / (d.factorial : ℝ) := by
  have hρ : 0 ≤ (n : ℝ) / (U.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left
    (normalized_choose_density_le S.card d hθ hρ hcap)
    (Nat.cast_nonneg (Fintype.card G) : (0 : ℝ) ≤ Fintype.card G)
  simpa only [mul_assoc, mul_div_assoc] using h

theorem observable_star_deletion_tail_constant (U S : Finset G) (n d b : ℕ)
    (hn : n ≤ U.card) {θ C q : ℝ} (hθ : 0 < θ) (hq : 0 < q)
    (hcap : (S.card : ℝ) * ((n : ℝ) / (U.card : ℝ)) ≤ C * θ) :
    uniformProb (exactSlice U n)
      (fun B => ∀ E ⊆ B, E.card ≤ b →
        q < (θ ^ d)⁻¹ * ∑ x : G, ((representationCount (B \ E) S x).choose d : ℝ)) ≤
      (((Fintype.card G : ℝ) * C ^ d / (d.factorial : ℝ)) / q) ^ (b / d) := by
  have hw : 0 ≤ (θ ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hθ.le d)
  have hρ : 0 ≤ (n : ℝ) / (U.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmean0 : 0 ≤ (Fintype.card G : ℝ) * (S.card.choose d : ℝ) * (θ ^ d)⁻¹ *
      ((n : ℝ) / (U.card : ℝ)) ^ d := by positivity
  apply (observable_star_deletion_tail U S n d b hn (θ ^ d)⁻¹ q hw hq).trans
  exact pow_le_pow_left₀ (div_nonneg hmean0 hq.le)
    (div_le_div_of_nonneg_right (normalized_star_mean_budget_le U S n d hθ hcap) hq.le) _

end FixedPriorMean

section ObservableSeed

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def richSourceScore (T D X : Finset G) (W : G → Finset G)
    (d : ℕ) (θ : ℝ) (S : Finset G) : ℝ :=
  selectedAbsentSum (validChosenStars T D X W d) (fun i => i.2)
    (fun i => forbiddenSources T D i.1 i.2) d θ S

noncomputable def richSourceInfluence (T D X : Finset G) (W : G → Finset G)
    (d : ℕ) (θ : ℝ) (u : G) (S : Finset G) : ℝ :=
  starInfluence (selectedFreeStars T D X W d S) (fun i => inputSupport i.1 i.2)
    (fun _ => (θ ^ d)⁻¹) u

theorem exists_seed_for_observable
    {A E0 T D X : Finset G} {W : G → Finset G} {d b : ℕ}
    {θ a sizeCap K : ℝ}
    (hinput : ∀ x ∈ X, ∀ q ∈ W x, x - q ∈ A \ E0)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 < a)
    (hK : 0 ≤ K) (hbudget : (b : ℝ) * K ≤ a / 8)
    (hfail : bernoulliMean T θ
        (fun S => if richSourceScore T D X W d θ S < a / 2 then 1 else 0) +
      bernoulliMean T θ (fun S => if sizeCap < (S.card : ℝ) then 1 else 0) +
      (∑ u ∈ A \ E0, bernoulliMean T θ (fun S =>
        if u ∉ protectedInputs A E0 S D ∧ K < richSourceInfluence T D X W d θ u S
          then 1 else 0)) < 1) :
    ∃ S ⊆ T, (S.card : ℝ) ≤ sizeCap ∧
      ∀ E ⊆ A \ protectedInputs A E0 S D, E.card ≤ b →
        a / 4 < (θ ^ d)⁻¹ * ∑ x : G,
          ((representationCount ((A \ protectedInputs A E0 S D) \ E) S x).choose d : ℝ) := by
  obtain ⟨S, hST, hscore, hsize, hinfluence⟩ := exists_source_seed T (A \ E0) hθ hθ1
    (richSourceScore T D X W d θ) (richSourceInfluence T D X W d θ)
    (fun u S => u ∉ protectedInputs A E0 S D) (a / 2) sizeCap K (by
      simpa only using hfail)
  refine ⟨S, hST, hsize, ?_⟩
  apply selectedFreeStars_retains_observable hST hinput hθ ha hscore
  · intro u hu
    have huA := (Finset.mem_sdiff.mp hu).1
    have huP := (Finset.mem_sdiff.mp hu).2
    have huE0 : u ∉ E0 := by
      intro h
      exact huP (Finset.mem_union.mpr (Or.inl h))
    exact hinfluence u (Finset.mem_sdiff.mpr ⟨huA, huE0⟩) huP
  · exact hbudget
  · exact hK

theorem exists_seed_for_observable_of_tail_bounds
    {A E0 T D X : Finset G} {W : G → Finset G} {d b nRoots : ℕ}
    {θ a K eScore eInfluence : ℝ}
    (hinput : ∀ x ∈ X, ∀ q ∈ W x, x - q ∈ A \ E0)
    (hT : T.card ≤ nRoots) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 < a)
    (hK : 0 ≤ K) (hbudget : (b : ℝ) * K ≤ a / 8)
    (hscore : bernoulliMean T θ
      (fun S => if richSourceScore T D X W d θ S < a / 2 then 1 else 0) ≤ eScore)
    (hinfluence : ∀ u ∈ A \ E0, bernoulliMean T θ (fun S =>
      if u ∉ protectedInputs A E0 S D ∧ K < richSourceInfluence T D X W d θ u S
        then 1 else 0) ≤ eInfluence)
    (hsmall : eScore + 1 / 2 + ((A \ E0).card : ℝ) * eInfluence < 1) :
    ∃ S ⊆ T, (S.card : ℝ) ≤ 2 * (nRoots : ℝ) * θ ∧
      ∀ E ⊆ A \ protectedInputs A E0 S D, E.card ≤ b →
        a / 4 < (θ ^ d)⁻¹ * ∑ x : G,
          ((representationCount ((A \ protectedInputs A E0 S D) \ E) S x).choose d : ℝ) := by
  apply exists_seed_for_observable hinput hθ.le hθ1 ha hK hbudget
  have hsize := source_size_tail_le_half_uniform T hT hθ hθ1
  have hsum := Finset.sum_le_sum hinfluence
  have hsum' : (∑ u ∈ A \ E0, bernoulliMean T θ (fun S =>
      if u ∉ protectedInputs A E0 S D ∧ K < richSourceInfluence T D X W d θ u S
        then 1 else 0)) ≤ ((A \ E0).card : ℝ) * eInfluence := by
    simpa [nsmul_eq_mul] using hsum
  linarith

end ObservableSeed

end Green39Submission.RichStar

end

section

namespace Green39Submission.MixedEnergy

open scoped BigOperators Pointwise Classical

open CodegreeMultiplicity

universe u v

theorem sum_row_card_sq {α : Type u} {β : Type v} [Fintype α]
    (T : Finset β) (inc : α → β → Prop) :
    (∑ a : α, ((T.filter (inc a)).card) ^ 2) =
      ∑ t ∈ T, ∑ q ∈ T,
        (Finset.univ.filter (fun a : α => inc a t ∧ inc a q)).card := by
  classical
  calc
    (∑ a : α, ((T.filter (inc a)).card) ^ 2) =
        ∑ a : α, ∑ t ∈ T, ∑ q ∈ T,
          if inc a t ∧ inc a q then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [pow_two]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro q hq
      by_cases ht' : inc a t <;> by_cases hq' : inc a q <;> simp [ht', hq']
    _ = ∑ t ∈ T, ∑ q ∈ T, ∑ a : α,
          if inc a t ∧ inc a q then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.card_eq_sum_ones, Finset.sum_filter]

section Group

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def ordinaryOverlap (A T : Finset G) (d : G) : ℕ :=
  (T.filter (fun t => t - d ∈ A)).card

variable [Fintype G]

theorem card_centers_for_source (A : Finset G) (t : G) :
    (Finset.univ.filter (fun d : G => t - d ∈ A)).card = A.card := by
  classical
  have hset : Finset.univ.filter (fun d : G => t - d ∈ A) =
      A.image (fun a => t - a) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hd
      exact ⟨t - d, hd, by abel⟩
    · rintro ⟨a, ha, rfl⟩
      simpa only [sub_sub_cancel] using ha
  rw [hset]
  exact Finset.card_image_of_injective _ (fun a b h => sub_right_inj.mp h)

theorem common_centers_card_le_codegree {A : Finset G} {J : ℕ}
    (hA : NonzeroCodegreeBound A J) {t q : G} (htq : t ≠ q) :
    (Finset.univ.filter (fun d : G => t - d ∈ A ∧ q - d ∈ A)).card ≤ J := by
  classical
  let sources := Finset.univ.filter (fun d : G => t - d ∈ A ∧ q - d ∈ A)
  let images := A.filter (fun a => a + (q - t) ∈ A)
  have hcard : sources.card ≤ images.card := by
    apply Finset.card_le_card_of_injOn (fun d : G => t - d)
    · intro d hd
      have hd' := (Finset.mem_filter.mp hd).2
      apply Finset.mem_filter.mpr
      refine ⟨hd'.1, ?_⟩
      have heq : (t - d) + (q - t) = q - d := by abel
      rw [heq]
      exact hd'.2
    · intro d hd e he hde
      exact sub_right_inj.mp hde
  exact hcard.trans (hA (q - t) (sub_ne_zero.mpr htq.symm))

theorem ordinaryOverlap_energy_eq (A T : Finset G) :
    (∑ d : G, ordinaryOverlap A T d ^ 2) =
      ∑ t ∈ T, ∑ q ∈ T,
        (Finset.univ.filter (fun d : G => t - d ∈ A ∧ q - d ∈ A)).card := by
  classical
  convert (sum_row_card_sq (α := G) (β := G) T
    (fun (d t : G) => t - d ∈ A)) using 1
  · apply Finset.sum_congr rfl
    intro d hd
    unfold ordinaryOverlap
    apply congrArg (fun U : Finset G => U.card ^ 2)
    ext t
    simp
  · apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro q hq
    apply congrArg Finset.card
    ext d
    simp

theorem ordinaryOverlap_energy_le {A : Finset G} (T : Finset G) {J : ℕ}
    (hA : NonzeroCodegreeBound A J) :
    (∑ d : G, ordinaryOverlap A T d ^ 2) ≤
      A.card * T.card + J * T.card ^ 2 := by
  classical
  rw [ordinaryOverlap_energy_eq]
  calc
    (∑ t ∈ T, ∑ q ∈ T,
        (Finset.univ.filter (fun d : G => t - d ∈ A ∧ q - d ∈ A)).card) ≤
        ∑ _t ∈ T, (A.card + J * T.card) := by
      apply Finset.sum_le_sum
      intro t ht
      calc
        (∑ q ∈ T,
            (Finset.univ.filter (fun d : G => t - d ∈ A ∧ q - d ∈ A)).card) ≤
            ∑ q ∈ T, ((if q = t then A.card else 0) + J) := by
          apply Finset.sum_le_sum
          intro q hq
          by_cases hqt : q = t
          · subst q
            simp [card_centers_for_source]
          · simpa only [if_neg hqt, zero_add] using
              common_centers_card_le_codegree hA (Ne.symm hqt)
        _ = A.card + J * T.card := by
          simp [Finset.sum_add_distrib, ht, Nat.mul_comm]
    _ = A.card * T.card + J * T.card ^ 2 := by
      simp only [Finset.sum_const, smul_eq_mul]
      ring

noncomputable def highCenters (A T : Finset G) (R : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun d => R < (ordinaryOverlap A T d : ℝ))

theorem mem_highCenters {A T : Finset G} {R : ℝ} {d : G} :
    d ∈ highCenters A T R ↔ R < (ordinaryOverlap A T d : ℝ) := by
  classical
  simp [highCenters]

theorem ordinaryOverlap_le_of_not_mem_highCenters {A T : Finset G}
    {R : ℝ} {d : G} (hd : d ∉ highCenters A T R) :
    (ordinaryOverlap A T d : ℝ) ≤ R := by
  simpa only [mem_highCenters, not_lt] using hd

theorem highCenters_card_mul_sq_le {A : Finset G} (T : Finset G)
    {J : ℕ} (hA : NonzeroCodegreeBound A J) {R : ℝ} (hR : 0 ≤ R) :
    ((highCenters A T R).card : ℝ) * R ^ 2 ≤
      (A.card : ℝ) * (T.card : ℝ) + (J : ℝ) * (T.card : ℝ) ^ 2 := by
  classical
  calc
    ((highCenters A T R).card : ℝ) * R ^ 2 =
        ∑ _d ∈ highCenters A T R, R ^ 2 := by simp
    _ ≤ ∑ d ∈ highCenters A T R, (ordinaryOverlap A T d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact pow_le_pow_left₀ hR (le_of_lt (mem_highCenters.mp hd)) 2
    _ ≤ ∑ d : G, (ordinaryOverlap A T d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro d hd hnot
      positivity
    _ ≤ (A.card : ℝ) * (T.card : ℝ) + (J : ℝ) * (T.card : ℝ) ^ 2 := by
      exact_mod_cast ordinaryOverlap_energy_le T hA

end Group

end Green39Submission.MixedEnergy

end

end

section
namespace Green39Submission

structure RichBudget where
  d : ℕ
  positive : 0 < d

abbrev translateFactor [cfg : Inhabited RichBudget] : ℕ := cfg.default.d

theorem translateFactor_pos [cfg : Inhabited RichBudget] : 0 < translateFactor :=
  cfg.default.positive

theorem factor_real_pos [Inhabited RichBudget] : (0 : ℝ) < translateFactor := by
  exact_mod_cast translateFactor_pos

end Green39Submission

section
open Green39Submission

section

namespace Green39Submission.Parameters

noncomputable section

def L [Inhabited RichBudget] : ℕ := Green39BudgetPowers.degree translateFactor

def ell [Inhabited RichBudget] : ℕ := 16 * L * (L + 1)

theorem ell_two_le [Inhabited RichBudget] : 2 ≤ ell := by
  have h := (Green39BudgetPowers.degree_gates translateFactor).1
  change 2 ≤ 16 * Green39BudgetPowers.degree translateFactor * (Green39BudgetPowers.degree translateFactor + 1)
  nlinarith

theorem cast_ell [Inhabited RichBudget] : (ell : ℝ) = Green39BudgetPowers.ell (L : ℝ) := by
  simp [ell, Green39BudgetPowers.ell]

theorem powerGates [Inhabited RichBudget] : Green39BudgetPowers.PowerGates (L : ℝ) :=
  Green39BudgetPowers.budget_power_gates translateFactor

def alpha [Inhabited RichBudget] : ℝ := 1 / ((2 : ℝ) ^ 20 * (L : ℝ) ^ 4)

def delta [Inhabited RichBudget] : ℝ := 8 * (L : ℝ) * ((L : ℝ) + 1) * alpha

def epsilon1 [Inhabited RichBudget] : ℝ := 2 * delta

def eta1 [Inhabited RichBudget] : ℝ := 1 / (8 * (ell : ℝ))

def richBudgetPower [Inhabited RichBudget] : ℝ := 1 - delta + alpha

def theta1 [Inhabited RichBudget] (k : ℕ) : ℝ := (k : ℝ) ^ (-epsilon1)

def N [Inhabited RichBudget] (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (2 - delta)⌋₊

def nStar [Inhabited RichBudget] (k : ℕ) : ℕ := N k / 2

def R [Inhabited RichBudget] (k : ℕ) : ℝ := (k : ℝ) ^ delta

def M1 [Inhabited RichBudget] (k : ℕ) : ℕ := ⌊(k : ℝ) ^ alpha / 2⌋₊

def richBudget [Inhabited RichBudget] (k : ℕ) : ℕ :=
  ⌊(nStar k : ℝ) * (M1 k : ℝ) / ((16 * (translateFactor : ℝ)) * (ell : ℝ) * (k : ℝ))⌋₊

theorem ell_pos [Inhabited RichBudget] : 0 < ell := lt_of_lt_of_le (by decide : 0 < 2) ell_two_le

theorem alpha_pos [Inhabited RichBudget] : 0 < alpha := powerGates.alpha_pos

theorem delta_pos [Inhabited RichBudget] : 0 < delta := powerGates.alpha_pos.trans powerGates.delta_gt_alpha

theorem delta_lt_two [Inhabited RichBudget] : delta < 2 := by
  have h : 2 * delta < 3 / 8 := powerGates.rich_thinning
  linarith

theorem epsilon1_pos [Inhabited RichBudget] : 0 < epsilon1 := by unfold epsilon1; linarith [delta_pos]

theorem eta1_pos [Inhabited RichBudget] : 0 < eta1 := by rw [eta1, cast_ell]; exact powerGates.rich_moment_pos

theorem ell_mul_alpha [Inhabited RichBudget] : (ell : ℝ) * alpha = 2 * delta := by rw [cast_ell]; exact powerGates.ell_alpha

theorem rich_budget_pos [Inhabited RichBudget] : 0 < richBudgetPower := lt_trans (by norm_num : (0 : ℝ) < 5 / 8) powerGates.rich_descriptor_centers

theorem rich_budget_gt_source [Inhabited RichBudget] : 1 - epsilon1 < richBudgetPower := powerGates.rich_descriptor_sources

theorem rich_budget_gt_H [Inhabited RichBudget] : (5 / 8 : ℝ) < richBudgetPower := powerGates.rich_descriptor_centers

theorem rich_cleanup_power_neg [Inhabited RichBudget] : -3 / 8 + delta - alpha < (0 : ℝ) := powerGates.rich_cleanup

theorem rich_bad_target_power_neg [Inhabited RichBudget] : -3 / 8 + delta < (0 : ℝ) := powerGates.rich_bad_targets

end

end Green39Submission.Parameters

end

section

namespace Green39Submission.Asymptotics

open Filter Topology

open Parameters

noncomputable section

theorem nat_floor_tendsto_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop

theorem log_div_rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ) ^ a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

theorem rpow_neg_mul_log_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (-a) * Real.log (k : ℝ)) atTop (𝓝 0) := by
  apply (log_div_rpow_tendsto_zero ha).congr
  intro k
  rw [Real.rpow_neg (Nat.cast_nonneg k)]
  ring

theorem rpow_mul_log_tendsto_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ a * Real.log (k : ℝ)) atTop (𝓝 0) := by
  simpa only [neg_neg] using rpow_neg_mul_log_tendsto_zero (neg_pos.mpr ha)

theorem N_tendsto_atTop [Inhabited RichBudget] : Tendsto N atTop atTop :=
  nat_floor_tendsto_atTop.comp (nat_rpow_tendsto_atTop (sub_pos.mpr delta_lt_two))

theorem nStar_tendsto_atTop [Inhabited RichBudget] : Tendsto nStar atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [N_tendsto_atTop.eventually_ge_atTop (2 * b)] with k hk
  dsimp [nStar]
  omega

theorem M1_tendsto_atTop [Inhabited RichBudget] : Tendsto M1 atTop atTop :=
  nat_floor_tendsto_atTop.comp
    ((nat_rpow_tendsto_atTop alpha_pos).atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem eventually_ell_le_M1 [Inhabited RichBudget] : ∀ᶠ k in atTop, ell ≤ M1 k :=
  M1_tendsto_atTop.eventually_ge_atTop ell

theorem N_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ))
      (fun k : ℕ => (k : ℝ) ^ (2 - delta)) :=
  _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
    (nat_rpow_tendsto_atTop (sub_pos.mpr delta_lt_two))

theorem nStar_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (nStar k : ℝ))
      (fun k : ℕ => (k : ℝ) ^ (2 - delta) / 2) := by
  have he := _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
    ((nat_rpow_tendsto_atTop (sub_pos.mpr delta_lt_two)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
  simpa only [Function.comp_def, Nat.floor_div_ofNat, nStar, N] using he

theorem M1_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (M1 k : ℝ))
      (fun k : ℕ => (k : ℝ) ^ alpha / 2) :=
  _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
    ((nat_rpow_tendsto_atTop alpha_pos).atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem richBudget_raw_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop
      (fun k : ℕ => (nStar k : ℝ) * M1 k / (16 * translateFactor * ell * (k : ℝ)))
      (fun k : ℕ => (k : ℝ)^richBudgetPower / (64 * translateFactor * ell)) := by
  apply ((nStar_equivalent.mul M1_equivalent).div _root_.Asymptotics.IsEquivalent.refl).congr_right
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  change ((k:ℝ)^(2-delta)/2) * ((k:ℝ)^alpha/2) / _ = _
  rw [show richBudgetPower = (2-delta+alpha)-1 by unfold richBudgetPower; ring,
    Real.rpow_sub hp (2-delta+alpha) 1, Real.rpow_add hp (2-delta) alpha, Real.rpow_one]
  dsimp
  have hl : (0:ℝ) < ell := by exact_mod_cast ell_pos
  field_simp [factor_real_pos.ne', hl.ne', hp.ne']
  ring

theorem richBudget_raw_tendsto_atTop [Inhabited RichBudget] :
    Tendsto (fun k : ℕ => (nStar k : ℝ) * (M1 k : ℝ) /
      ((16 * (translateFactor : ℝ)) * (ell : ℝ) * (k : ℝ))) atTop atTop := by
  apply richBudget_raw_equivalent.symm.tendsto_atTop
  exact (nat_rpow_tendsto_atTop rich_budget_pos).atTop_div_const
    (mul_pos (mul_pos (by norm_num) factor_real_pos) (by exact_mod_cast ell_pos))

theorem richBudget_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (richBudget k : ℝ))
      (fun k : ℕ => (k : ℝ)^richBudgetPower / (64 * translateFactor * ell)) := by
  apply _root_.Asymptotics.IsEquivalent.trans _ richBudget_raw_equivalent
  exact _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto richBudget_raw_tendsto_atTop

theorem richBudget_tendsto_atTop [Inhabited RichBudget] : Tendsto richBudget atTop atTop :=
  nat_floor_tendsto_atTop.comp richBudget_raw_tendsto_atTop

theorem matching_binomial_ratio {m r : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) :
    ((m : ℝ) / 2) * ((m - 2).choose (r - 2) : ℝ) / (m.choose r : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) / (2 * ((m : ℝ) - 1)) := by
  have hc : (m.choose r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hr.trans hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have he : (m.choose r : ℝ) * (r.choose 2 : ℝ) =
      (m.choose 2 : ℝ) * ((m - 2).choose (r - 2) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := m) (k := r) (s := 2) hr)
  rw [Nat.cast_choose_two ℝ r, Nat.cast_choose_two ℝ m] at he
  field_simp at he
  field_simp [hc, hm1]
  nlinarith [he]

theorem half_le_nat_floor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hf := Nat.lt_floor_add_one x
  linarith

theorem half_le_nat_div {b d : ℕ} (hd : 0 < d) (hbd : 2 * d ≤ b) :
    (b : ℝ) / (2 * (d : ℝ)) ≤ ((b / d : ℕ) : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hbd0 : 2 * (d : ℝ) ≤ b := by exact_mod_cast hbd
  have hx : (2 : ℝ) ≤ (b : ℝ) / (d : ℝ) := (le_div_iff₀ hd0).mpr hbd0
  have h := half_le_nat_floor hx
  rw [Nat.floor_div_eq_div] at h
  simpa only [div_div, mul_comm] using h

theorem eventually_J_le_log : ∀ᶠ p : ℕ in atTop,
    (J p : ℝ) ≤ 10001 * Real.log (p : ℝ) := by
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually_ge_atTop 1, hloglog.eventually_ge_atTop 1]
    with p hp hpp
  have hnum : 0 ≤ 10000 * Real.log (p : ℝ) := by positivity
  have hden : 0 < Real.log (Real.log (p : ℝ)) := by linarith
  have hdiv : 10000 * Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) ≤
      10000 * Real.log (p : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpp hnum
  have hc := Nat.ceil_lt_add_one (div_nonneg hnum (le_of_lt hden))
  change (⌈10000 * Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))⌉₊ : ℝ) ≤ _
  linarith

theorem le_sqrt_fourth_power {p : ℕ} (hp : 2 ≤ Nat.sqrt p) : p ≤ (Nat.sqrt p) ^ 4 := by
  have hsq : Nat.sqrt p + 1 ≤ Nat.sqrt p * Nat.sqrt p := by
    have hm := Nat.mul_le_mul_right (Nat.sqrt p) hp
    omega
  calc
    p ≤ (Nat.sqrt p + 1) ^ 2 := (Nat.lt_succ_sqrt' p).le
    _ ≤ (Nat.sqrt p * Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hsq _
    _ = Nat.sqrt p ^ 4 := by ring

theorem eventually_J_le_sqrt_log : ∀ᶠ p : ℕ in atTop,
    (J p : ℝ) ≤ 40004 * Real.log (Nat.sqrt p : ℝ) := by
  filter_upwards [eventually_J_le_log, nat_sqrt_tendsto_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with p hJ hk hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpow : (p : ℝ) ≤ (Nat.sqrt p : ℝ) ^ (4 : ℕ) := by
    exact_mod_cast le_sqrt_fourth_power hk
  have hlog := Real.log_le_log hp0 hpow
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem J_mul_sqrt_rpow_tendsto_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun p : ℕ => (J p : ℝ) * (Nat.sqrt p : ℝ) ^ a) atTop (𝓝 0) := by
  have hu : Tendsto (fun p : ℕ => 40004 *
      ((Nat.sqrt p : ℝ) ^ a * Real.log (Nat.sqrt p : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((rpow_mul_log_tendsto_zero ha).comp nat_sqrt_tendsto_atTop).const_mul 40004
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun p =>
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_J_le_sqrt_log] with p hp
    have hh := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) a)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

theorem J_add_one_mul_sqrt_rpow_tendsto_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun p : ℕ => ((J p : ℝ) + 1) * (Nat.sqrt p : ℝ) ^ a) atTop (𝓝 0) := by
  simpa only [add_mul, one_mul, zero_add, Function.comp_def] using
    (J_mul_sqrt_rpow_tendsto_zero ha).add
      ((nat_rpow_tendsto_zero ha).comp nat_sqrt_tendsto_atTop)

theorem exp_neg_mul_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k => Real.exp (-c * f k)) atTop (𝓝 0) := by
  have hpos := hf.const_mul_atTop hc
  have hneg := tendsto_neg_atTop_atBot.comp hpos
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hneg

end

end Green39Submission.Asymptotics

end

end

section
open Green39Submission

section

noncomputable section

namespace Green39Submission.RichStarAsymptotics

open Filter Topology

open scoped BigOperators

open Parameters Green39Submission.Asymptotics

def chooseConstant (r : ℕ) : ℝ := 1 / ((2 : ℝ) ^ r * (r.factorial : ℝ))

def starScale [Inhabited RichBudget] (k : ℕ) : ℝ := (nStar k : ℝ) * ((M1 k).choose ell : ℝ)

theorem choose_M1_equivalent [Inhabited RichBudget] (r : ℕ) :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => ((M1 k).choose r : ℝ))
      (fun k : ℕ => chooseConstant r * (k : ℝ)^(alpha * (r : ℝ))) := by
  have h := (isEquivalent_choose r).comp_tendsto M1_tendsto_atTop
  apply (h.trans ((M1_equivalent.pow r).div _root_.Asymptotics.IsEquivalent.refl)).congr_right
  exact Eventually.of_forall fun k => by
    change ((k:ℝ)^alpha / 2)^r / (r.factorial : ℝ) = _
    rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    unfold chooseConstant
    ring

theorem starScale_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop starScale
      (fun k : ℕ => (chooseConstant ell / 2) *
        (k : ℝ) ^ (2 - delta + alpha * (ell : ℝ))) := by
  apply (nStar_equivalent.mul (choose_M1_equivalent ell)).congr_right
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  change (k : ℝ) ^ (2 - delta) / 2 *
      (chooseConstant ell * (k : ℝ) ^ (alpha * (ell : ℝ))) = _
  rw [Real.rpow_add hk0]
  ring

theorem rpow_mul_div_equivalent {f g : ℕ → ℝ} {a b c d : ℝ}
    (hf : _root_.Asymptotics.IsEquivalent atTop f (fun k : ℕ => c * (k : ℝ) ^ a))
    (hg : _root_.Asymptotics.IsEquivalent atTop g (fun k : ℕ => d * (k : ℝ) ^ b)) (u : ℝ) :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (k : ℝ) ^ u * f k / g k)
      (fun k : ℕ => (c / d) * (k : ℝ) ^ (u + a - b)) := by
  have he : _root_.Asymptotics.IsEquivalent atTop
      (fun k : ℕ => (k : ℝ) ^ u * f k / g k)
      (fun k : ℕ => (k : ℝ) ^ u * (c * (k : ℝ) ^ a) / (d * (k : ℝ) ^ b)) :=
    (_root_.Asymptotics.IsEquivalent.refl.mul hf).div hg
  apply he.congr_right
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
  rw [Real.rpow_sub hk0, Real.rpow_add hk0]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem tendsto_zero_of_monomial_equivalent {f : ℕ → ℝ} {c a : ℝ}
    (hf : _root_.Asymptotics.IsEquivalent atTop f (fun k => c * (k : ℝ) ^ a))
    (ha : a < 0) : Tendsto f atTop (𝓝 0) := by
  apply hf.symm.tendsto_nhds
  simpa only [mul_zero] using (nat_rpow_tendsto_zero ha).const_mul c

theorem eventually_starScale_pos [Inhabited RichBudget] : ∀ᶠ k in atTop, 0 < starScale k := by
  filter_upwards [nStar_tendsto_atTop.eventually_ge_atTop 1, eventually_ell_le_M1]
    with k hn hM
  exact mul_pos (by exact_mod_cast Nat.zero_lt_one.trans_le hn)
    (by exact_mod_cast Nat.choose_pos hM)

end Green39Submission.RichStarAsymptotics

end

end

end

section
open Green39Submission

section

namespace Green39Submission.RichDescriptorTail

open Filter Topology

open Parameters Green39Submission.Asymptotics RichStarAsymptotics

noncomputable section

def meanConstant [Inhabited RichBudget] : ℝ := ((4 * (translateFactor : ℝ)) : ℝ) ^ ell / (ell.factorial : ℝ)

def sourceCardCap [Inhabited RichBudget] (k : ℕ) : ℕ := ⌊(2 * (translateFactor : ℝ)) * (k : ℝ) * theta1 k⌋₊

def deletionOrder [Inhabited RichBudget] (k : ℕ) : ℕ := richBudget k / ell

def descriptorExponent [Inhabited RichBudget] (k : ℕ) : ℕ := 122 * H k + 12 * sourceCardCap k

def descriptorFactor [Inhabited RichBudget] (k : ℕ) : ℝ := (4 * (k : ℝ) ^ 2) ^ descriptorExponent k

def descriptorLog [Inhabited RichBudget] (k : ℕ) : ℝ :=
  (descriptorExponent k : ℝ) * Real.log (4 * (k : ℝ) ^ 2)

def deletionBase [Inhabited RichBudget] (k : ℕ) : ℝ := 16 * (k : ℝ) ^ 2 * meanConstant / starScale k

def richDescriptorTail [Inhabited RichBudget] (k : ℕ) : ℝ :=
  descriptorFactor k * deletionBase k ^ deletionOrder k

theorem meanConstant_pos [Inhabited RichBudget] : 0 < meanConstant := by
  exact div_pos (pow_pos (mul_pos (by norm_num) factor_real_pos : (0 : ℝ) < (4 * (translateFactor : ℝ))) _)
    (by exact_mod_cast Nat.factorial_pos ell)

theorem starScale_nonneg [Inhabited RichBudget] (k : ℕ) : 0 ≤ starScale k := by
  unfold starScale
  positivity

theorem deletionBase_nonneg [Inhabited RichBudget] (k : ℕ) : 0 ≤ deletionBase k := by
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) meanConstant_pos.le)
    (starScale_nonneg k)

theorem descriptorFactor_nonneg [Inhabited RichBudget] (k : ℕ) : 0 ≤ descriptorFactor k := by
  unfold descriptorFactor
  positivity

theorem richDescriptorTail_nonneg [Inhabited RichBudget] (k : ℕ) : 0 ≤ richDescriptorTail k :=
  mul_nonneg (descriptorFactor_nonneg k) (pow_nonneg (deletionBase_nonneg k) _)

theorem deletionBase_tendsto_zero [Inhabited RichBudget] : Tendsto deletionBase atTop (𝓝 0) := by
  have hc : _root_.Asymptotics.IsEquivalent atTop
      (fun _ : ℕ => 16 * meanConstant)
      (fun k : ℕ => (16 * meanConstant) * (k : ℝ) ^ (0 : ℝ)) := by
    simpa only [Real.rpow_zero, mul_one] using
      (_root_.Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => 16 * meanConstant))
  have he := rpow_mul_div_equivalent hc starScale_equivalent (2 : ℝ)
  have hexp : (2 : ℝ) + 0 - (2 - delta + alpha * (ell : ℝ)) < 0 := by
    nlinarith [ell_mul_alpha, delta_pos]
  apply (tendsto_zero_of_monomial_equivalent he hexp).congr
  intro k
  unfold deletionBase
  rw [Real.rpow_two]
  ring

theorem fixedPriorBase_le_deletionBase [Inhabited RichBudget] {p k : ℕ} (hp : p ≤ 4 * k ^ 2) :
    2 * (p : ℝ) * meanConstant / (starScale k / 2) ≤ deletionBase k := by
  have hp' : (p : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by exact_mod_cast hp
  unfold deletionBase
  rw [div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (starScale_nonneg k)
  calc
    2 * (p : ℝ) * meanConstant * 2 = 4 * (p : ℝ) * meanConstant := by ring
    _ ≤ 4 * (4 * (k : ℝ) ^ 2) * meanConstant :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp' (by norm_num)) meanConstant_pos.le
    _ = _ := by ring

theorem fixedPriorTail_le_deletionTail [Inhabited RichBudget] {p k : ℕ} (hp : p ≤ 4 * k ^ 2) :
    (2 * (p : ℝ) * meanConstant / (starScale k / 2)) ^ deletionOrder k ≤
      deletionBase k ^ deletionOrder k := by
  apply pow_le_pow_left₀ _ (fixedPriorBase_le_deletionBase hp)
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) meanConstant_pos.le)
    (div_nonneg (starScale_nonneg k) (by norm_num))

theorem sourceCardCap_real_le [Inhabited RichBudget] (k : ℕ) :
    (sourceCardCap k : ℝ) ≤ (2 * (translateFactor : ℝ)) * (k : ℝ) * theta1 k := by
  apply Nat.floor_le
  unfold theta1
  positivity

theorem deletionOrder_tendsto_atTop [Inhabited RichBudget] : Tendsto deletionOrder atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [richBudget_tendsto_atTop.eventually_ge_atTop (n * ell)] with k hk
  exact (Nat.le_div_iff_mul_le ell_pos).2 hk

theorem eventually_descriptorLog_le_order [Inhabited RichBudget] : ∀ᶠ k : ℕ in atTop,
    descriptorLog k ≤ (deletionOrder k : ℝ) := by
  let d : ℝ := translateFactor
  let l : ℝ := ell
  let c : ℝ := 1 / (512*d*l^2)
  have hd : 0 < d := factor_real_pos
  have hl : 0 < l := by dsimp [l]; exact_mod_cast ell_pos
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨f, hf, he⟩ := richBudget_equivalent.exists_eq_mul
  filter_upwards [G39Sparse.log_cost_small rich_budget_gt_H hc 488,
    G39Sparse.log_cost_small rich_budget_gt_source hc (96*d),
    hf.eventually_const_lt (by norm_num : (1/2:ℝ) < 1), he, eventually_ge_atTop (2:ℕ),
    richBudget_tendsto_atTop.eventually_ge_atTop (2*ell)] with k hH hS hf he hk hb
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hlog : Real.log (4*(k:ℝ)^2) ≤ 4*Real.log k := by
    suffices Real.log (4*(k:ℝ)^2) ≤ Real.log ((k:ℝ)^4) by simpa only [Real.log_pow, Nat.cast_ofNat] using this
    apply Real.log_le_log (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (show 0 ≤ (k:ℝ)^2-4 by nlinarith)]
  have hsource := sourceCardCap_real_le k
  change (sourceCardCap k : ℝ) ≤ (2*d)*(k:ℝ)*(k:ℝ)^(-epsilon1) at hsource
  rw [Real.rpow_sub hk0, Real.rpow_one] at hS
  rw [Real.rpow_neg hk0.le] at hsource
  have hlog0 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hh : (H k : ℝ) ≤ (k:ℝ)^(5/8:ℝ) := Nat.floor_le (by positivity)
  have cost : descriptorLog k ≤ 2*c*(k:ℝ)^richBudgetPower := by
    calc
      _ ≤ (descriptorExponent k : ℝ) * (4*Real.log k) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ ((122*(k:ℝ)^(5/8:ℝ)) + 12*((2*d)*(k:ℝ)*((k:ℝ)^epsilon1)⁻¹)) * (4*Real.log k) := by
        unfold descriptorExponent
        push_cast
        gcongr
      _ ≤ _ := by simp only [div_eq_mul_inv] at hS; linarith only [hH,hS]
  apply cost.trans ((le_trans ?_ (half_le_nat_div ell_pos hb)) : _ ≤ (deletionOrder k : ℝ))
  change (richBudget k : ℝ) = f k * ((k:ℝ)^richBudgetPower/(64*d*l)) at he
  rw [he]
  change 2*c*(k:ℝ)^richBudgetPower ≤ _ / (2*l)
  dsimp only [c]
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ f k - 1/2)
    (Real.rpow_nonneg (Nat.cast_nonneg k) richBudgetPower)]

theorem descriptorFactor_eq_exp [Inhabited RichBudget] {k : ℕ} (hk : 0 < k) :
    descriptorFactor k = Real.exp (descriptorLog k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : 0 < 4 * (k : ℝ) ^ 2 := by positivity
  unfold descriptorFactor descriptorLog
  rw [← Real.log_pow]
  exact (Real.exp_log (pow_pos hb _)).symm

theorem eventually_richDescriptorTail_le_exp [Inhabited RichBudget] : ∀ᶠ k : ℕ in atTop,
    richDescriptorTail k ≤ Real.exp (-(deletionOrder k : ℝ)) := by
  filter_upwards [eventually_descriptorLog_le_order,
    deletionBase_tendsto_zero.eventually_lt_const (Real.exp_pos (-2)),
    eventually_ge_atTop (1 : ℕ)] with k hcost hbase hk
  have hkpos : 0 < k := Nat.zero_lt_one.trans_le hk
  calc
    richDescriptorTail k ≤ descriptorFactor k * Real.exp (-2) ^ deletionOrder k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (deletionBase_nonneg k) hbase.le _) (descriptorFactor_nonneg k)
    _ = Real.exp (descriptorLog k + (deletionOrder k : ℝ) * (-2)) := by
      rw [descriptorFactor_eq_exp hkpos, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (-(deletionOrder k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith

theorem richDescriptorTail_tendsto_zero [Inhabited RichBudget] : Tendsto richDescriptorTail atTop (𝓝 0) := by
  have hr : Tendsto (fun k : ℕ => (deletionOrder k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp deletionOrder_tendsto_atTop
  have hu : Tendsto (fun k : ℕ => Real.exp (-(deletionOrder k : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using
      exp_neg_mul_tendsto_zero hr (by norm_num : (0 : ℝ) < 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall richDescriptorTail_nonneg) eventually_richDescriptorTail_le_exp

theorem prime_richDescriptorTail_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun p : {p : ℕ // p.Prime} => richDescriptorTail (Nat.sqrt p.val))
      atTop (𝓝 0) :=
  richDescriptorTail_tendsto_zero.comp prime_sqrt_tendsto_atTop

end

end Green39Submission.RichDescriptorTail

end

end

end

section
section
open Green39Submission

section

namespace Green39Submission.HighCenters

open scoped BigOperators Pointwise

open Filter Topology

open CodegreeMultiplicity MixedEnergy

universe u

noncomputable section

section Incidence

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def heavyInputs (B T D : Finset G) (Raux : ℝ) : Finset G := by
  classical
  exact B.filter (fun u => Raux < (ordinaryOverlap D T u : ℝ))

theorem mem_heavyInputs {B T D : Finset G} {Raux : ℝ} {u : G} :
    u ∈ heavyInputs B T D Raux ↔
      u ∈ B ∧ Raux < (ordinaryOverlap D T u : ℝ) := by
  classical
  simp [heavyInputs]

theorem heavyInputs_subset (B T D : Finset G) (Raux : ℝ) :
    heavyInputs B T D Raux ⊆ B := by
  intro u hu
  exact (mem_heavyInputs.mp hu).1

theorem ordinaryOverlap_le_of_mem_sdiff_heavyInputs
    {B T D : Finset G} {Raux : ℝ} {u : G}
    (hu : u ∈ B \ heavyInputs B T D Raux) :
    (ordinaryOverlap D T u : ℝ) ≤ Raux := by
  rcases Finset.mem_sdiff.mp hu with ⟨huB, huF⟩
  exact not_lt.mp (fun h => huF (mem_heavyInputs.mpr ⟨huB, h⟩))

theorem heavyInputs_card_mul_le {B T D : Finset G} {K : ℕ} {Raux : ℝ}
    (hcap : ∀ t ∈ T, representationCount B D t ≤ K) :
    ((heavyInputs B T D Raux).card : ℝ) * Raux ≤
      (K : ℝ) * (T.card : ℝ) := by
  classical
  have hsum : (∑ u ∈ B, ordinaryOverlap D T u) ≤ K * T.card := by
    simpa only [ordinaryOverlap, RichStarGeometry.ordinarySources, Nat.mul_comm] using
      RichStarGeometry.sum_card_ordinarySources_le hcap
  calc
    ((heavyInputs B T D Raux).card : ℝ) * Raux =
        ∑ _u ∈ heavyInputs B T D Raux, Raux := by simp
    _ ≤ ∑ u ∈ heavyInputs B T D Raux, (ordinaryOverlap D T u : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact (mem_heavyInputs.mp hu).2.le
    _ ≤ ∑ u ∈ B, (ordinaryOverlap D T u : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (heavyInputs_subset B T D Raux)
      intro u hu hnot
      positivity
    _ ≤ (K : ℝ) * (T.card : ℝ) := by exact_mod_cast hsum

theorem heavyInputs_card_le_budget [Inhabited RichBudget] {B T D : Finset G} {k : ℕ} {Raux : ℝ}
    (hcap : ∀ t : G, representationCount B D t ≤ 5)
    (hT : T.card ≤ translateFactor * k) (hR : 0 < Raux) :
    ((heavyInputs B T D Raux).card : ℝ) ≤ (5 * (translateFactor : ℝ)) * (k : ℝ) / Raux := by
  apply (le_div_iff₀ hR).2
  have hT' : (T.card : ℝ) ≤ (translateFactor : ℝ) * (k : ℝ) := by exact_mod_cast hT
  calc
    ((heavyInputs B T D Raux).card : ℝ) * Raux ≤ 5 * (T.card : ℝ) :=
      heavyInputs_card_mul_le (fun t _ht => hcap t)
    _ ≤ (5 * (translateFactor : ℝ)) * (k : ℝ) := by linarith

end Incidence

section Finite

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem highCenters_card_le_H [Inhabited RichBudget] {A T : Finset G} {k J : ℕ}
    (hk : 0 < k) (hAk : A.card = k) (hT : T.card ≤ translateFactor * k)
    (hcode : NonzeroCodegreeBound A J)
    (hcoef : ((translateFactor : ℝ) ^ 2) * ((J : ℝ) + 1) ≤ (k : ℝ) ^ (1 / 8 : ℝ)) :
    (highCenters A T ((k : ℝ) ^ (3 / 4 : ℝ))).card ≤ Parameters.H k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hT' : (T.card : ℝ) ≤ (translateFactor : ℝ) * (k : ℝ) := by exact_mod_cast hT
  have hraw := highCenters_card_mul_sq_le T hcode
    (Real.rpow_nonneg (Nat.cast_nonneg k) (3 / 4 : ℝ))
  rw [hAk] at hraw
  have hquad : (k : ℝ) * (T.card : ℝ) + (J : ℝ) * (T.card : ℝ) ^ 2 ≤
      ((translateFactor : ℝ) ^ 2) * ((J : ℝ) + 1) * (k : ℝ) ^ 2 := by
    calc
      (k : ℝ) * (T.card : ℝ) + (J : ℝ) * (T.card : ℝ) ^ 2 ≤
          (k : ℝ) * ((translateFactor : ℝ) * (k : ℝ)) + (J : ℝ) * ((translateFactor : ℝ) * (k : ℝ)) ^ 2 := by
        gcongr
      _ ≤ ((translateFactor : ℝ) ^ 2) * ((J : ℝ) + 1) * (k : ℝ) ^ 2 := by
        have hd : (1 : ℝ) ≤ translateFactor := by exact_mod_cast translateFactor_pos
        nlinarith [mul_nonneg (sq_nonneg (k : ℝ))
          (mul_nonneg (Nat.cast_nonneg translateFactor) (sub_nonneg.mpr hd))]
  have hpow : (k : ℝ)^(1/8:ℝ) * (k:ℝ)^2 =
      (k : ℝ)^(5/8:ℝ) * ((k:ℝ)^(3/4:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hk0.le, ← Real.rpow_two (k:ℝ),
      ← Real.rpow_add hk0, ← Real.rpow_add hk0]
    norm_num
  apply Nat.le_floor
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hk0 _))).mp
  exact hraw.trans (hquad.trans ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq hpow))

omit [Fintype G] in
theorem cleanup_with_heavy_inputs [Inhabited RichBudget] {A T D : Finset G} {b k : ℕ} {Raux : ℝ}
    (hclean : MultiplicityCleanup A D 6 b) (hT : T.card ≤ translateFactor*k) (hR : 0 < Raux) :
    ∃ E F : Finset G, E ⊆ A ∧ E.card ≤ b ∧
      (∀ t, representationCount (A \ E) D t ≤ 5) ∧
      ((E ∪ F).card : ℝ) ≤ b + (5*(translateFactor:ℝ))*k/Raux ∧
      ∀ u ∈ A \ (E ∪ F), (ordinaryOverlap D T u : ℝ) ≤ Raux := by
  obtain ⟨E, hEA, hb, hcap⟩ := multiplicityCleanup_six_certificate hclean
  let F := heavyInputs (A \ E) T D Raux
  refine ⟨E, F, hEA, hb, hcap, ?_, ?_⟩
  · exact (show ((E ∪ F).card:ℝ) ≤ (E.card:ℝ) + F.card by exact_mod_cast Finset.card_union_le E F).trans
      (add_le_add (Nat.cast_le.mpr hb) (heavyInputs_card_le_budget hcap hT hR))
  · intro u hu
    apply ordinaryOverlap_le_of_mem_sdiff_heavyInputs (B := A \ E)
    change u ∈ (A \ E) \ F
    simpa only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc] using hu

end Finite

theorem eventually_highCenter_coefficient [Inhabited RichBudget] : ∀ᶠ p : ℕ in atTop,
    0 < Nat.sqrt p ∧
    ((translateFactor : ℝ) ^ 2) * ((Parameters.J p : ℝ) + 1) ≤ (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ) := by
  have hlim : Tendsto (fun p : ℕ =>
      ((translateFactor : ℝ) ^ 2) * (((Parameters.J p : ℝ) + 1) *
        (Nat.sqrt p : ℝ) ^ (-(1 / 8 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Asymptotics.J_add_one_mul_sqrt_rpow_tendsto_zero
        (a := -(1 / 8 : ℝ)) (by norm_num)).const_mul (((translateFactor : ℝ) ^ 2) : ℝ)
  have hsmall : ∀ᶠ p : ℕ in atTop,
      ((translateFactor : ℝ) ^ 2) * (((Parameters.J p : ℝ) + 1) *
        (Nat.sqrt p : ℝ) ^ (-(1 / 8 : ℝ))) < 1 :=
    (tendsto_order.1 hlim).2 1 (by norm_num)
  filter_upwards [hsmall, Asymptotics.nat_sqrt_tendsto_atTop.eventually_ge_atTop 1]
    with p hp hk
  have hkpos : 0 < Nat.sqrt p := lt_of_lt_of_le Nat.zero_lt_one hk
  have hk0 : (0 : ℝ) < Nat.sqrt p := by exact_mod_cast hkpos
  refine ⟨hkpos, ?_⟩
  have hpow : 0 < (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hk0 _
  rw [Real.rpow_neg hk0.le] at hp
  have hdiv : ((translateFactor : ℝ) ^ 2) * ((Parameters.J p : ℝ) + 1) /
      (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ) < 1 := by
    simpa only [div_eq_mul_inv, mul_assoc] using hp
  exact ((div_lt_one hpow).mp hdiv).le

end

end Green39Submission.HighCenters

end

section

namespace Green39Submission.DescriptorAsymptotics

open Filter Topology Parameters Green39Submission.Asymptotics DescriptorPrior

open scoped Pointwise

noncomputable section

universe u

theorem eventually_uniform_sqrt_prior_size_bounds {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ p : ℕ in atTop,
      ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ d : Finset G × Finset G × Finset G × Finset G,
      Fintype.card G = p → SizeCaps ε C (Nat.sqrt p) d → PriorSizeBounds (Nat.sqrt p) d := by
  filter_upwards [nat_sqrt_tendsto_atTop.eventually (eventually_uniform_prior_size_bounds hε hC)]
    with p hp
  intro G _ _ _ d hcard hd
  exact hp G d (hcard ▸ Nat.sqrt_le' p) hd

end

end Green39Submission.DescriptorAsymptotics

end

end

section
open Green39Submission

section

noncomputable section

namespace Green39Submission.RichStarAsymptotics

open Filter Topology

open scoped BigOperators

open Parameters Green39Submission.Asymptotics

def rootScale [Inhabited RichBudget] (k : ℕ) : ℝ :=
  (translateFactor : ℝ) * (k : ℝ) * ((M1 k - 1).choose (ell - 1) : ℝ)

def momentOrder [Inhabited RichBudget] (k : ℕ) : ℕ := ⌊(k : ℝ) ^ eta1⌋₊

def ordinaryCap (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (3 / 4 : ℝ)⌋₊

private theorem choose_cut {m d i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d) (hdm : d ≤ m) :
    (m-j).choose (d-j) ≤ (m-i).choose (d-i) := by
  rw [← Nat.choose_symm (Nat.sub_le_sub_right hdm j),
    ← Nat.choose_symm (Nat.sub_le_sub_right hdm i)]
  have h : m-j-(d-j) = m-i-(d-i) := by omega
  rw [h]
  exact Nat.choose_le_choose _ (by omega)

private theorem eventually_codegree_le_cap : ∀ᶠ p : ℕ in atTop,
    (J p : ℝ) ≤ (Nat.sqrt p : ℝ) ^ (3/4 : ℝ) := by
  filter_upwards [(J_mul_sqrt_rpow_tendsto_zero (a := -(3/4)) (by norm_num)).eventually_lt_const
    (by norm_num : (0:ℝ) < 1), nat_sqrt_tendsto_atTop.eventually_ge_atTop 1] with p hp hk
  have hk0 : (0:ℝ) < Nat.sqrt p := by exact_mod_cast hk
  rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv] at hp
  exact ((div_lt_one (Real.rpow_pos_of_pos hk0 _)).mp hp).le

private theorem profile_power [Inhabited RichBudget] {j : ℕ} (hj : j ≤ ell) :
    epsilon1 * (j : ℝ) + eta1 * (j : ℝ) < 1/4 := by
  have he : (ell : ℝ) * epsilon1 < 1/1024 := by rw [cast_ell]; exact powerGates.rich_small
  have hell : (0:ℝ) < ell := by exact_mod_cast ell_pos
  have het : (ell : ℝ) * eta1 = 1/8 := by unfold eta1; field_simp
  have hj' : (j : ℝ) ≤ ell := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_right hj' (add_nonneg epsilon1_pos.le eta1_pos.le)]

theorem J_mul_tendsto_zero_of_monomial_equivalent {f : ℕ → ℝ} {c a : ℝ}
    (hf : _root_.Asymptotics.IsEquivalent atTop f (fun k => c * (k : ℝ) ^ a))
    (ha : a < 0) :
    Tendsto (fun p : ℕ => (J p : ℝ) * f (Nat.sqrt p)) atTop (𝓝 0) := by
  have he : _root_.Asymptotics.IsEquivalent atTop
      (fun p : ℕ => (J p : ℝ) * f (Nat.sqrt p))
      (fun p : ℕ => (J p : ℝ) * (c * (Nat.sqrt p : ℝ) ^ a)) :=
    _root_.Asymptotics.IsEquivalent.refl.mul (hf.comp_tendsto nat_sqrt_tendsto_atTop)
  apply he.symm.tendsto_nhds
  simpa only [mul_assoc, mul_comm, mul_left_comm, mul_zero] using
    (J_mul_sqrt_rpow_tendsto_zero ha).const_mul c

theorem inv_theta1_pow [Inhabited RichBudget] {k : ℕ} (_hk : 0 < k) (j : ℕ) :
    (theta1 k ^ j)⁻¹ = (k : ℝ) ^ (epsilon1 * (j : ℝ)) := by
  unfold theta1
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k), ← Real.rpow_neg (Nat.cast_nonneg k)]
  congr 1
  ring

theorem chosen_profile_ratio_tendsto_zero [Inhabited RichBudget] (j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ ell) :
    Tendsto (fun p : ℕ =>
      RichStar.chosenStarDerivativeBound (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
        ell 0 (theta1 (Nat.sqrt p)) j / starScale (Nat.sqrt p)) atTop (𝓝 0) := by
  let a := epsilon1 * (j : ℝ) + 1
  have h : a - (2-delta) < 0 := by
    dsimp [a]
    have hδ : 2 * delta < 3/8 := powerGates.rich_thinning
    linarith [profile_power hjd, mul_nonneg eta1_pos.le (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have upper : Tendsto (fun k : ℕ => (k : ℝ)^a / (nStar k : ℝ)) atTop (𝓝 0) := by
    apply (_root_.Asymptotics.IsEquivalent.refl.div nStar_equivalent).symm.tendsto_nhds
    have hz : Tendsto (fun k : ℕ => (k : ℝ)^(a - (2-delta)) * 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using (nat_rpow_tendsto_zero h).mul_const 2
    apply hz.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hpos : (0:ℝ) < k := by exact_mod_cast hk
    dsimp
    rw [Real.rpow_sub hpos]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (upper.comp nat_sqrt_tendsto_atTop)
  · exact Eventually.of_forall fun p => div_nonneg
      (RichStar.chosenStarDerivativeBound_nonneg _ _ _ _ _ _ (by unfold theta1; positivity))
      (RichDescriptorTail.starScale_nonneg _)
  · filter_upwards [eventually_codegree_le_cap, nat_sqrt_tendsto_atTop.eventually eventually_ell_le_M1,
      nat_sqrt_tendsto_atTop.eventually_ge_atTop 1] with p hJ hm hk
    let k := Nat.sqrt p
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
    have hJk : (J p : ℝ) ≤ k := hJ.trans (Real.rpow_le_self_of_one_le hk1 (by norm_num))
    have hmax : (((if j = 1 then k else J p) : ℕ) : ℝ) ≤ k := by split_ifs <;> first | exact le_rfl | exact hJk
    have hbin : ((M1 k - j).choose (ell-j) : ℝ) ≤ (M1 k).choose ell := by
      exact_mod_cast (by simpa using choose_cut (i := 0) (Nat.zero_le j) hjd hm :
        (M1 k - j).choose (ell-j) ≤ (M1 k).choose ell)
    have hc : (0:ℝ) < (M1 k).choose ell := by exact_mod_cast Nat.choose_pos hm
    change RichStar.chosenStarDerivativeBound k _ _ _ _ _ _ / _ ≤ (k:ℝ)^a / _
    rw [RichStar.chosenStarDerivativeBound, if_neg (by omega : j ≠ 0), if_pos hjd,
      inv_theta1_pow (by omega : 0 < k), Nat.cast_mul]
    unfold starScale
    calc
      _ ≤ ((k:ℝ)^(epsilon1*j) * (k * ((M1 k).choose ell : ℝ))) /
          ((nStar k:ℝ) * ((M1 k).choose ell:ℝ)) := by gcongr
      _ = _ := by dsimp [a]; rw [← mul_assoc, mul_div_mul_right _ _ hc.ne', Real.rpow_add hk0, Real.rpow_one]

def chosenCorrection [Inhabited RichBudget] (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ell, ((ell * 2).choose (j + 1) : ℝ) *
    RichStar.chosenStarDerivativeBound (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
      ell 0 (theta1 (Nat.sqrt p)) (j + 1)

theorem chosenCorrection_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun p : ℕ => chosenCorrection p / starScale (Nat.sqrt p)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun p : ℕ => ∑ j ∈ Finset.range ell,
      ((ell * 2).choose (j + 1) : ℝ) *
        (RichStar.chosenStarDerivativeBound (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
          ell 0 (theta1 (Nat.sqrt p)) (j + 1) / starScale (Nat.sqrt p))) atTop
      (𝓝 (∑ _j ∈ Finset.range ell, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    have hjd : j + 1 ≤ ell := by have := Finset.mem_range.mp hj; omega
    simpa only [mul_zero] using
      (chosen_profile_ratio_tendsto_zero (j + 1) (by omega) hjd).const_mul
        (((ell * 2).choose (j + 1) : ℝ))
  simpa only [chosenCorrection, Finset.sum_div, mul_div_assoc, Finset.sum_const_zero] using hsum

theorem theta1_R_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun k => theta1 k * R k) atTop (𝓝 0) := by
  apply (nat_rpow_tendsto_zero (neg_lt_zero.mpr delta_pos)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
  dsimp [theta1, R]
  rw [← Real.rpow_add hk0]
  congr 1
  unfold epsilon1
  ring

theorem monomial_mul_equivalent {f g : ℕ → ℝ} {a b c d : ℝ}
    (hf : _root_.Asymptotics.IsEquivalent atTop f (fun k : ℕ => c * (k : ℝ) ^ a))
    (hg : _root_.Asymptotics.IsEquivalent atTop g (fun k : ℕ => d * (k : ℝ) ^ b)) :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => f k * g k)
      (fun k : ℕ => (c * d) * (k : ℝ) ^ (a + b)) := by
  apply (hf.mul hg).congr_right
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
  change (c * (k : ℝ) ^ a) * (d * (k : ℝ) ^ b) = _
  rw [Real.rpow_add hk0]
  ring

theorem momentOrder_tendsto_atTop [Inhabited RichBudget] : Tendsto momentOrder atTop atTop :=
  nat_floor_tendsto_atTop.comp (nat_rpow_tendsto_atTop eta1_pos)

def momentChoose [Inhabited RichBudget] (k j : ℕ) : ℝ := ((ell * momentOrder k).choose j : ℝ)

private theorem momentChoose_le [Inhabited RichBudget] (k j : ℕ) :
    momentChoose k j ≤ (ell : ℝ)^j * (k : ℝ)^(eta1 * (j:ℝ)) := by
  have hf : (momentOrder k : ℝ) ≤ (k : ℝ)^eta1 := Nat.floor_le (by positivity)
  calc
    _ ≤ ((ell : ℝ) * (momentOrder k : ℝ))^j := by
      unfold momentChoose
      exact_mod_cast Nat.choose_le_pow (ell * momentOrder k) j
    _ ≤ ((ell : ℝ) * (k : ℝ)^eta1)^j := by gcongr
    _ = _ := by rw [mul_pow, Real.rpow_mul_natCast (Nat.cast_nonneg k)]

private theorem rooted_count_le {r Q J M d j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) (hM : d ≤ M) :
    RootedDerivativeBounds.rootedExtensionBound r Q J M d j ≤
      (j + max Q J) * (M-1).choose (d-1) := by
  simp only [RootedDerivativeBounds.rootedExtensionBound, if_neg (by omega : j ≠ 0), if_pos hjd, add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (choose_cut hj hjd hM))
  split_ifs with hlt hfirst
  · exact Nat.mul_le_mul (le_max_left _ _) (choose_cut (by omega) (by omega) hM)
  · exact Nat.mul_le_mul (le_max_right _ _) (choose_cut (by omega) (by omega) hM)
  · exact Nat.zero_le _

theorem rooted_profile_ratio_tendsto_zero [Inhabited RichBudget] (j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ ell) :
    Tendsto (fun p : ℕ => momentChoose (Nat.sqrt p) j *
      RootedDerivativeBounds.rootedDerivativeBound (translateFactor * Nat.sqrt p)
        (ordinaryCap (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) ell
        (theta1 (Nat.sqrt p)) j / rootScale (Nat.sqrt p)) atTop (𝓝 0) := by
  let e := eta1 * (j:ℝ) + epsilon1 * (j:ℝ) + 3/4 - 1
  let C := (ell:ℝ)^j * ((j:ℝ)+1) / translateFactor
  have he : e < 0 := by dsimp [e]; linarith [profile_power hjd]
  have hu : Tendsto (fun k:ℕ => C * (k:ℝ)^e) atTop (𝓝 0) := by
    simpa only [mul_zero] using (nat_rpow_tendsto_zero he).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hu.comp nat_sqrt_tendsto_atTop)
  · exact Eventually.of_forall fun p => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (RichStar.rootedDerivativeBound_nonneg _ _ _ _ _ _ (by unfold theta1; positivity)))
      (by unfold rootScale; positivity)
  · filter_upwards [eventually_codegree_le_cap, nat_sqrt_tendsto_atTop.eventually eventually_ell_le_M1,
      nat_sqrt_tendsto_atTop.eventually_ge_atTop 1] with p hJ hm hk
    let k := Nat.sqrt p
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
    let b : ℝ := (k:ℝ)^(3/4:ℝ)
    have hb : 1 ≤ b := Real.one_le_rpow hk1 (by norm_num)
    have hmax : ((max (ordinaryCap k) (J p) : ℕ) : ℝ) ≤ b := by
      rw [Nat.cast_max]
      exact max_le (Nat.floor_le (by positivity)) hJ
    have hcoef : ((j + max (ordinaryCap k) (J p) : ℕ) : ℝ) ≤ ((j:ℝ)+1)*b := by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (sub_nonneg.mpr hb)]
    let n : ℝ := ((M1 k - 1).choose (ell-1) : ℝ)
    have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hm 1)
    have hcount : (RootedDerivativeBounds.rootedExtensionBound (translateFactor*k) (ordinaryCap k)
        (J p) (M1 k) ell j : ℝ) ≤ ((j:ℝ)+1)*b*n := by
      exact (show _ ≤ (((j + max (ordinaryCap k) (J p) : ℕ) : ℝ)*n) by
        dsimp only [n]
        exact_mod_cast rooted_count_le (r := translateFactor*k) (Q := ordinaryCap k) (J := J p) hj hjd hm).trans
          (mul_le_mul_of_nonneg_right hcoef hn.le)
    change momentChoose k j * _ / rootScale k ≤ C * (k:ℝ)^e
    rw [RootedDerivativeBounds.rootedDerivativeBound, inv_theta1_pow (by omega : 0 < k)]
    calc
      _ ≤ ((ell:ℝ)^j*(k:ℝ)^(eta1*j)) * ((k:ℝ)^(epsilon1*j) * (((j:ℝ)+1)*b*n)) /
          ((translateFactor:ℝ)*k*n) := by
        unfold rootScale
        gcongr
        exact momentChoose_le k j
      _ = _ := by
        dsimp [C, e, b]
        rw [Real.rpow_sub hk0, Real.rpow_add hk0, Real.rpow_add hk0, Real.rpow_one]
        field_simp [factor_real_pos.ne', hk0.ne', hn.ne']

def rootedCorrection [Inhabited RichBudget] (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ell, momentChoose (Nat.sqrt p) (j + 1) *
    RootedDerivativeBounds.rootedDerivativeBound (translateFactor * Nat.sqrt p)
      (ordinaryCap (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) ell
      (theta1 (Nat.sqrt p)) (j + 1)

theorem rootedCorrection_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun p : ℕ => rootedCorrection p / rootScale (Nat.sqrt p)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun p : ℕ => ∑ j ∈ Finset.range ell,
      momentChoose (Nat.sqrt p) (j + 1) *
        RootedDerivativeBounds.rootedDerivativeBound (translateFactor * Nat.sqrt p)
          (ordinaryCap (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) ell
          (theta1 (Nat.sqrt p)) (j + 1) / rootScale (Nat.sqrt p)) atTop
      (𝓝 (∑ _j ∈ Finset.range ell, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    exact rooted_profile_ratio_tendsto_zero (j + 1) (by omega)
      (by have := Finset.mem_range.mp hj; omega)
  simpa only [rootedCorrection, Finset.sum_div, Finset.sum_const_zero] using hsum

theorem eventually_rootScale_pos [Inhabited RichBudget] : ∀ᶠ k in atTop, 0 < rootScale k := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ell_le_M1] with k hk hM
  unfold rootScale
  exact mul_pos (mul_pos factor_real_pos (by exact_mod_cast Nat.zero_lt_one.trans_le hk))
    (by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hM 1))

theorem eventually_matching_three_quarters [Inhabited RichBudget] : ∀ᶠ k in atTop,
    2 * M1 k * (M1 k - 2).choose (ell - 2) ≤ (M1 k).choose ell := by
  filter_upwards [M1_tendsto_atTop.eventually_ge_atTop (2*ell^2+2), eventually_ell_le_M1] with k hk hm
  have h : 2*(ell:ℝ)^2+2 ≤ M1 k := by exact_mod_cast hk
  have hpos : 0 < 2*((M1 k:ℝ)-1) := by nlinarith [sq_nonneg (ell:ℝ)]
  have hc : (0:ℝ) < (M1 k).choose ell := by exact_mod_cast Nat.choose_pos hm
  have bound := matching_binomial_ratio ell_two_le hm
  have hfrac : (ell:ℝ)*(ell-1:ℝ) / (2*((M1 k:ℝ)-1)) ≤ 1/4 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [Nat.cast_nonneg ell (α := ℝ)]
  have hsmall := (div_le_iff₀ hc).1 (bound.le.trans hfrac)
  exact_mod_cast (show 2*(M1 k:ℝ)*((M1 k-2).choose (ell-2):ℝ) ≤ ((M1 k).choose ell:ℝ) by linarith)

theorem k_mul_three_quarters_pow_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun k : ℕ => (k : ℝ) * (3 / 4 : ℝ) ^ momentOrder k) atTop (𝓝 0) := by
  let c : ℝ := -Real.log (3 / 4 : ℝ)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hu : Tendsto (fun k : ℕ => Real.exp (-(c / 4) * (k : ℝ) ^ eta1))
      atTop (𝓝 0) := exp_neg_mul_tendsto_zero (nat_rpow_tendsto_atTop eta1_pos)
        (div_pos hc (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      (nat_rpow_tendsto_atTop eta1_pos).eventually_ge_atTop 2,
      (log_div_rpow_tendsto_zero eta1_pos).eventually_lt_const
        (div_pos hc (by norm_num : (0 : ℝ) < 4))] with k hk hpow hlog
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
    have hpow0 : 0 < (k : ℝ) ^ eta1 := Real.rpow_pos_of_pos hk0 _
    have hlog' : Real.log (k : ℝ) ≤ c / 4 * (k : ℝ) ^ eta1 :=
      ((div_lt_iff₀ hpow0).1 hlog).le
    have hz : (k : ℝ) ^ eta1 / 2 ≤ (momentOrder k : ℝ) := half_le_nat_floor hpow
    have hexp : Real.log (k : ℝ) + (momentOrder k : ℝ) * Real.log (3 / 4 : ℝ) ≤
        -(c / 4) * (k : ℝ) ^ eta1 := by
      have hcprod := mul_le_mul_of_nonneg_left hz hc.le
      dsimp [c] at hcprod hlog' ⊢
      linarith
    calc
      (k : ℝ) * (3 / 4 : ℝ) ^ momentOrder k =
          Real.exp (Real.log (k : ℝ) + (momentOrder k : ℝ) * Real.log (3 / 4 : ℝ)) := by
        rw [Real.exp_add, Real.exp_log hk0, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)]
      _ ≤ _ := Real.exp_le_exp.mpr hexp

theorem N_monomial_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (2 - delta)) := by
  simpa only [one_mul] using N_equivalent

theorem H_monomial_equivalent :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (H k : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (5 / 8 : ℝ)) := by
  simpa only [one_mul] using H_equivalent

theorem M1_monomial_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (M1 k : ℝ))
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ alpha) := by
  apply M1_equivalent.congr_right
  exact Eventually.of_forall fun _ => by ring

theorem NM1_equivalent [Inhabited RichBudget] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ) * (M1 k : ℝ))
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ (2 - delta + alpha)) := by
  simpa only [one_mul] using monomial_mul_equivalent N_monomial_equivalent M1_monomial_equivalent

theorem one_monomial_equivalent :
    _root_.Asymptotics.IsEquivalent atTop (fun _ : ℕ => (1 : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (0 : ℝ)) := by
  simp only [Real.rpow_zero, one_mul]
  exact _root_.Asymptotics.IsEquivalent.refl

theorem row_bad_unit_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun k : ℕ => (k : ℝ) / (N k : ℝ)) atTop (𝓝 0) := by
  have he := rpow_mul_div_equivalent one_monomial_equivalent N_monomial_equivalent 1
  have hn : (1 : ℝ) + 0 - (2 - delta) < 0 := by
    linarith [rich_bad_target_power_neg]
  simpa only [Real.rpow_one, mul_one] using tendsto_zero_of_monomial_equivalent he hn

theorem row_bad_HJ_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun p : ℕ => (J p : ℝ) *
      ((Nat.sqrt p : ℝ) * (H (Nat.sqrt p) : ℝ) / (N (Nat.sqrt p) : ℝ))) atTop (𝓝 0) := by
  have he := rpow_mul_div_equivalent H_monomial_equivalent N_monomial_equivalent 1
  have hn : (1 : ℝ) + 5 / 8 - (2 - delta) < 0 := by
    linarith [rich_bad_target_power_neg]
  simpa only [Real.rpow_one] using J_mul_tendsto_zero_of_monomial_equivalent he hn

theorem row_deleted_H_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun k : ℕ => (k : ℝ) * (H k : ℝ) / ((N k : ℝ) * (M1 k : ℝ)))
      atTop (𝓝 0) := by
  have he := rpow_mul_div_equivalent H_monomial_equivalent NM1_equivalent 1
  have hn : (1 : ℝ) + 5 / 8 - (2 - delta + alpha) < 0 := by
    linarith [rich_cleanup_power_neg]
  simpa only [Real.rpow_one] using tendsto_zero_of_monomial_equivalent he hn

theorem row_deleted_R_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun k : ℕ => (k : ℝ) * (k : ℝ) / R k /
      ((N k : ℝ) * (M1 k : ℝ))) atTop (𝓝 0) := by
  have he := rpow_mul_div_equivalent one_monomial_equivalent NM1_equivalent (2 - delta)
  have hn : (2 - delta) + 0 - (2 - delta + alpha) < 0 := by linarith [alpha_pos]
  apply (tendsto_zero_of_monomial_equivalent he hn).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
  rw [Real.rpow_sub hk0, Real.rpow_two]
  unfold R
  ring

def rowLoss [Inhabited RichBudget] (p : ℕ) : ℝ :=
  let k := Nat.sqrt p
  (5 * (translateFactor : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ)) * (M1 k : ℝ) +
    (translateFactor : ℝ) * (k : ℝ) * (30 * (H k : ℝ) + (5 * (translateFactor : ℝ)) * (k : ℝ) / R k)

theorem rowLoss_ratio_tendsto_zero [Inhabited RichBudget] :
    Tendsto (fun p : ℕ => rowLoss p /
      ((N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ))) atTop (𝓝 0) := by
  let d : ℝ := translateFactor
  have h₁ := (row_bad_unit_ratio_tendsto_zero.comp nat_sqrt_tendsto_atTop).const_mul (5*d)
  have h₂ := row_bad_HJ_ratio_tendsto_zero.const_mul (5*d)
  have h₃ := (row_deleted_H_ratio_tendsto_zero.comp nat_sqrt_tendsto_atTop).const_mul (30*d)
  have h₄ := (row_deleted_R_ratio_tendsto_zero.comp nat_sqrt_tendsto_atTop).const_mul (5*d^2)
  have h := ((h₁.add h₂).add h₃).add h₄
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [(N_tendsto_atTop.comp nat_sqrt_tendsto_atTop).eventually_ge_atTop 1,
    (M1_tendsto_atTop.comp nat_sqrt_tendsto_atTop).eventually_ge_atTop 1] with p hN hM
  have hn : (N (Nat.sqrt p):ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hm : (M1 (Nat.sqrt p):ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  dsimp [rowLoss,d]
  field_simp [hn,hm]
  ring

theorem eventually_row_room [Inhabited RichBudget] : ∀ᶠ p : ℕ in atTop,
    let k := Nat.sqrt p
    ((nStar k : ℝ) + (5 * (translateFactor : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ))) * (M1 k : ℝ) +
      (translateFactor : ℝ) * (k : ℝ) * (30 * (H k : ℝ) + (5 * (translateFactor : ℝ)) * (k : ℝ) / R k) ≤
        (N k : ℝ) * (M1 k : ℝ) := by
  filter_upwards [rowLoss_ratio_tendsto_zero.eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2),
    (N_tendsto_atTop.comp nat_sqrt_tendsto_atTop).eventually_ge_atTop 1,
    (M1_tendsto_atTop.comp nat_sqrt_tendsto_atTop).eventually_ge_atTop 1]
    with p hsmall hN hM
  have hN0 : (0 : ℝ) < N (Nat.sqrt p) := by exact_mod_cast Nat.zero_lt_one.trans_le hN
  have hM0 : (0 : ℝ) < M1 (Nat.sqrt p) := by exact_mod_cast Nat.zero_lt_one.trans_le hM
  have hloss := (div_lt_iff₀ (mul_pos hN0 hM0)).1 hsmall
  have hn : 2 * nStar (Nat.sqrt p) ≤ N (Nat.sqrt p) := by unfold nStar; omega
  have hn' : 2 * (nStar (Nat.sqrt p) : ℝ) ≤ (N (Nat.sqrt p) : ℝ) := by exact_mod_cast hn
  have hprod := mul_le_mul_of_nonneg_right hn' hM0.le
  dsimp only [rowLoss] at hloss
  dsimp only
  nlinarith

theorem chosenMomentBase_eq [Inhabited RichBudget] (p v : ℕ) :
    (∑ j ∈ Finset.range (ell+1), ((ell*2).choose j : ℝ) *
      RichStar.chosenStarDerivativeBound (Nat.sqrt p) (J p) (M1 (Nat.sqrt p)) ell v
        (theta1 (Nat.sqrt p)) j) = (v:ℝ) + chosenCorrection p := by
  rw [Finset.sum_range_succ', add_comm (v:ℝ)]
  simp only [chosenCorrection, RichStar.chosenStarDerivativeBound, Nat.choose_zero_right,
    Nat.cast_one, one_mul, if_true, Nat.add_one_ne_zero, if_false]

theorem chosenCorrection_nonneg [Inhabited RichBudget] (p : ℕ) : 0 ≤ chosenCorrection p := by
  unfold chosenCorrection
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (RichStar.chosenStarDerivativeBound_nonneg _ _ _ _ _ _
      (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) (-epsilon1)))

theorem rootedMomentBase_eq [Inhabited RichBudget] (p : ℕ) :
    (∑ j ∈ Finset.range (ell + 1), momentChoose (Nat.sqrt p) j *
      RootedDerivativeBounds.rootedDerivativeBound (translateFactor * Nat.sqrt p)
        (ordinaryCap (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) ell
        (theta1 (Nat.sqrt p)) j) = rootScale (Nat.sqrt p) + rootedCorrection p := by
  rw [Finset.sum_range_succ']
  have hz : momentChoose (Nat.sqrt p) 0 *
      RootedDerivativeBounds.rootedDerivativeBound (translateFactor * Nat.sqrt p)
        (ordinaryCap (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) ell
        (theta1 (Nat.sqrt p)) 0 = rootScale (Nat.sqrt p) := by
    simp [momentChoose, RootedDerivativeBounds.rootedDerivativeBound,
      RootedDerivativeBounds.rootedExtensionBound, rootScale, Nat.cast_mul]
  change rootedCorrection p + _ = _
  rw [hz, add_comm]

theorem eventually_rootedMoment_ratio_le_three_quarters [Inhabited RichBudget] : ∀ᶠ p : ℕ in atTop,
    0 < rootScale (Nat.sqrt p) ∧
      (rootScale (Nat.sqrt p) + rootedCorrection p) / (2 * rootScale (Nat.sqrt p)) ≤ 3/4 := by
  filter_upwards [nat_sqrt_tendsto_atTop.eventually eventually_rootScale_pos,
    rootedCorrection_ratio_tendsto_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with p hp hc
  exact ⟨hp, (div_le_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hp).1 hc])⟩

def chosenFailure [Inhabited RichBudget] (p : ℕ) : ℝ :=
  let ratio := (4 / 3 : ℝ) * (chosenCorrection p / starScale (Nat.sqrt p))
  9 * (2 * ratio + ratio ^ 2 + 2 * (ell : ℝ) *
    (theta1 (Nat.sqrt p) * R (Nat.sqrt p)))

theorem chosenFailure_tendsto_zero [Inhabited RichBudget] : Tendsto chosenFailure atTop (𝓝 0) := by
  have hc := chosenCorrection_ratio_tendsto_zero.const_mul (4 / 3 : ℝ)
  have hR := (theta1_R_tendsto_zero.comp nat_sqrt_tendsto_atTop).const_mul (2 * (ell : ℝ))
  have hlim := (((hc.const_mul 2).add (hc.pow 2)).add hR).const_mul 9
  change Tendsto (fun p : ℕ => 9 *
    (2 * ((4 / 3 : ℝ) * (chosenCorrection p / starScale (Nat.sqrt p))) +
      ((4 / 3 : ℝ) * (chosenCorrection p / starScale (Nat.sqrt p))) ^ 2 +
      2 * (ell : ℝ) * (theta1 (Nat.sqrt p) * R (Nat.sqrt p)))) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero, zero_mul, pow_two, add_zero] using hlim

theorem centered_tail_ratio_le_chosenFailure [Inhabited RichBudget] (p : ℕ) {v C : ℝ}
    (hA : 0 < starScale (Nat.sqrt p))
    (hv : (3 / 4 : ℝ) * starScale (Nat.sqrt p) ≤ v)
    (hC : 0 ≤ C) (hCcap : C ≤ chosenCorrection p) :
    9 * (2 * (C / v) + (C / v) ^ 2 +
      2 * (ell : ℝ) * R (Nat.sqrt p) * theta1 (Nat.sqrt p)) ≤ chosenFailure p := by
  let ratio := (4 / 3 : ℝ) * (chosenCorrection p / starScale (Nat.sqrt p))
  have hv0 : 0 < v := (mul_pos (by norm_num) hA).trans_le hv
  have hr0 : 0 ≤ ratio := mul_nonneg (by norm_num)
    (div_nonneg (chosenCorrection_nonneg p) hA.le)
  have hcv0 : 0 ≤ C / v := div_nonneg hC hv0.le
  have hcv : C / v ≤ ratio := by
    apply (div_le_iff₀ hv0).2
    calc
      C ≤ chosenCorrection p := hCcap
      _ = ratio * ((3 / 4 : ℝ) * starScale (Nat.sqrt p)) := by
        dsimp [ratio]
        field_simp [hA.ne']
      _ ≤ ratio * v := mul_le_mul_of_nonneg_left hv hr0
  have hsq : (C / v) ^ 2 ≤ ratio ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcv) (add_nonneg hr0 hcv0)]
  change _ ≤ 9 * (2 * ratio + ratio ^ 2 +
    2 * (ell : ℝ) * (theta1 (Nat.sqrt p) * R (Nat.sqrt p)))
  nlinarith

theorem centered_square_gap_le_chosenFailure [Inhabited RichBudget] (p : ℕ) {v K : ℝ}
    (hA : 0 < starScale (Nat.sqrt p))
    (hv : (3 / 4 : ℝ) * starScale (Nat.sqrt p) ≤ v)
    (hKlo : v ≤ K) (hKhi : K ≤ v + chosenCorrection p) :
    (K ^ 2 - v ^ 2 + 2 * v ^ 2 * ((ell : ℝ) * R (Nat.sqrt p)) * theta1 (Nat.sqrt p)) /
      (v - starScale (Nat.sqrt p) / 2) ^ 2 ≤ chosenFailure p := by
  let C : ℝ := K - v
  let D : ℝ := 2 * (C / v) + (C / v) ^ 2 +
    2 * (ell : ℝ) * R (Nat.sqrt p) * theta1 (Nat.sqrt p)
  have hC : 0 ≤ C := sub_nonneg.mpr hKlo
  have hCcap : C ≤ chosenCorrection p := by dsimp [C]; linarith
  have hv0 : 0 < v := (mul_pos (by norm_num) hA).trans_le hv
  have hgap : v / 3 ≤ v - starScale (Nat.sqrt p) / 2 := by linarith
  have hgap0 : 0 < v - starScale (Nat.sqrt p) / 2 :=
    (div_pos hv0 (by norm_num)).trans_le hgap
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (div_nonneg hC hv0.le))
      (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) delta))
        (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) (-epsilon1)))
  have hnum : K ^ 2 - v ^ 2 +
      2 * v ^ 2 * ((ell : ℝ) * R (Nat.sqrt p)) * theta1 (Nat.sqrt p) = v ^ 2 * D := by
    dsimp [D, C]
    field_simp [hv0.ne']
    ring
  have hs := pow_le_pow_left₀ (div_nonneg hv0.le (by norm_num : (0 : ℝ) ≤ 3)) hgap 2
  have hsq : v ^ 2 ≤ 9 * (v - starScale (Nat.sqrt p) / 2) ^ 2 := by nlinarith
  have hnorm : (K ^ 2 - v ^ 2 +
      2 * v ^ 2 * ((ell : ℝ) * R (Nat.sqrt p)) * theta1 (Nat.sqrt p)) /
        (v - starScale (Nat.sqrt p) / 2) ^ 2 ≤ 9 * D := by
    apply (div_le_iff₀ (pow_pos hgap0 2)).2
    rw [hnum]
    have hh := mul_le_mul_of_nonneg_right hsq hD
    nlinarith
  exact hnorm.trans (centered_tail_ratio_le_chosenFailure p hA hv hC hCcap)

theorem richBudget_retention_le [Inhabited RichBudget] (k : ℕ) (hk : 0 < k) :
    (richBudget k : ℝ) * (2 * rootScale k) ≤ starScale k / 8 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hell : (0 : ℝ) < ell := by exact_mod_cast ell_pos
  have hbinom : (M1 k : ℝ) * ((M1 k - 1).choose (ell - 1) : ℝ) =
      (ell : ℝ) * ((M1 k).choose ell : ℝ) := by
    have hn := (Nat.choose_mul (n := M1 k) (k := ell) (s := 1) ell_pos).symm
    simpa only [Nat.choose_one_right, Nat.cast_mul, mul_comm] using
      congrArg (fun n : ℕ => (n : ℝ)) hn
  have hfloor : (richBudget k : ℝ) ≤
      (nStar k : ℝ) * (M1 k : ℝ) / ((16 * (translateFactor : ℝ)) * (ell : ℝ) * (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hroot : 0 ≤ 2 * rootScale k := by unfold rootScale; positivity
  calc
    (richBudget k : ℝ) * (2 * rootScale k) ≤
        ((nStar k : ℝ) * (M1 k : ℝ) / ((16 * (translateFactor : ℝ)) * (ell : ℝ) * (k : ℝ))) *
          (2 * rootScale k) := mul_le_mul_of_nonneg_right hfloor hroot
    _ = (nStar k : ℝ) *
        ((M1 k : ℝ) * ((M1 k - 1).choose (ell - 1) : ℝ)) / (8 * (ell : ℝ)) := by
      unfold rootScale
      field_simp [hk0.ne', hell.ne', factor_real_pos.ne']
      ring
    _ = starScale k / 8 := by
      rw [hbinom]
      unfold starScale
      field_simp [hell.ne']

theorem eventually_common_source_failure_lt_one [Inhabited RichBudget] : ∀ᶠ p : ℕ in atTop,
    chosenFailure p + (Nat.sqrt p : ℝ) *
      (3 / 4 : ℝ) ^ momentOrder (Nat.sqrt p) + (1 / 2 : ℝ) < 1 := by
  have hz := k_mul_three_quarters_pow_tendsto_zero.comp nat_sqrt_tendsto_atTop
  have htotal : Tendsto (fun p : ℕ => chosenFailure p + (Nat.sqrt p : ℝ) *
      (3 / 4 : ℝ) ^ momentOrder (Nat.sqrt p) + (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Function.comp_def, zero_add] using
      (chosenFailure_tendsto_zero.add hz).add_const (1 / 2 : ℝ)
  exact htotal.eventually_lt_const (by norm_num)

end Green39Submission.RichStarAsymptotics

end

end

end

section
open Green39Submission

section

namespace Green39Submission.RichObstruction

open scoped BigOperators Pointwise Classical

open Filter Topology Parameters RichStar RichStarGeometry RichStarAsymptotics

open CodegreeMultiplicity SourceProbability DescriptorPrior DescriptorAsymptotics

open RootedDerivativeBounds

noncomputable section

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

abbrev Descriptor (G : Type u) := Finset G × Finset G × Finset G × Finset G

def richDescriptorFamily (h s : ℕ) : Finset (Descriptor G) :=
  (DescriptorCounting.protectedDescriptorFamily Finset.univ h s).filter
    (fun d => d.2.2.1.card ≤ 30 * h + 5 * d.2.2.2.card)

theorem mem_richDescriptorFamily {G : Type*} [DecidableEq G] [Fintype G] {D E0 P S : Finset G} {h s : ℕ} :
    (D, E0, P, S) ∈ richDescriptorFamily h s ↔
      D.card ≤ h ∧ E0.card ≤ 30 * h ∧ P.card ≤ 30 * h + 5 * S.card ∧ S.card ≤ s := by
  constructor
  · intro hd
    obtain ⟨hbroad, hactual⟩ := Finset.mem_filter.mp hd
    obtain ⟨hD, hE, hP, hS⟩ :=
      (DescriptorCounting.mem_descriptorFamily Finset.univ D E0 P S h
        (30 * h) (30 * h + 5 * s) s).mp hbroad
    exact ⟨hD.2, hE.2, hactual, hS.2⟩
  · rintro ⟨hD, hE, hP, hS⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hP⟩
    apply (DescriptorCounting.mem_descriptorFamily Finset.univ D E0 P S h
      (30 * h) (30 * h + 5 * s) s).mpr
    exact ⟨⟨Finset.subset_univ _, hD⟩, ⟨Finset.subset_univ _, hE⟩,
      ⟨Finset.subset_univ _, hP.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hS) _)⟩,
      ⟨Finset.subset_univ _, hS⟩⟩

theorem richDescriptorFamily_card_le {G : Type*} [DecidableEq G] [Fintype G] (h s : ℕ) (hp : 2 ≤ Fintype.card G) :
    (richDescriptorFamily (G := G) h s).card ≤
      (Fintype.card G) ^ (122 * h + 12 * s) := by
  calc
    _ ≤ (DescriptorCounting.protectedDescriptorFamily (Finset.univ : Finset G) h s).card :=
      Finset.card_filter_le _ _
    _ ≤ _ := by
      simpa only [Finset.card_univ] using
        (DescriptorCounting.protectedDescriptorFamily_card_le_ambient_power
          (Finset.univ : Finset G) h s (by simpa only [Finset.card_univ] using hp))

def richObservable (d : Descriptor G) (degree b : ℕ) (θ a : ℝ)
    (B : Finset G) : Prop :=
  ∀ E ⊆ B, E.card ≤ b →
    a / 4 < (θ ^ degree)⁻¹ * ∑ x : G,
      ((representationCount (B \ E) d.2.2.2 x).choose degree : ℝ)

theorem descriptor_of_source
    {A E0 S D : Finset G} {k h s degree b : ℕ} {θ a : ℝ}
    (hAk : A.card = k) (hE0A : E0 ⊆ A)
    (hD : D.card ≤ h) (hE0 : E0.card ≤ 30 * h) (hS : S.card ≤ s)
    (hcap : ∀ t ∈ S, representationCount (A \ E0) D t ≤ 5)
    (hobs : richObservable (D, E0, protectedInputs A E0 S D, S)
      degree b θ a (A \ protectedInputs A E0 S D)) :
    ∃ d ∈ richDescriptorFamily h s,
      sourceConsistent k d A ∧ richObservable d degree b θ a (A \ d.2.2.1) := by
  let P := protectedInputs A E0 S D
  have hP : P.card ≤ 30 * h + 5 * S.card :=
    (ProtectedScores.card_protectedInputs_le A E0 S D 5 hcap).trans
      (Nat.add_le_add_right hE0 _)
  exact ⟨(D, E0, P, S), mem_richDescriptorFamily.mpr ⟨hD, hE0, hP, hS⟩,
    sourceConsistent_protectedInputs k A E0 S D hAk hE0A, hobs⟩

theorem richDescriptorFamily_sizeCaps {G : Type*} [DecidableEq G] [Fintype G] [Inhabited RichBudget] {k : ℕ} {d : Descriptor G}
    (hd : d ∈ richDescriptorFamily (H k) ⌊(2 * (translateFactor : ℝ)) * (k : ℝ) * theta1 k⌋₊) :
    SizeCaps epsilon1 (2 * (translateFactor : ℝ)) k d := by
  rcases d with ⟨D, E0, P, S⟩
  obtain ⟨hD, hE, hP, hS⟩ := mem_richDescriptorFamily.mp hd
  refine ⟨hD, hE, hP, ?_⟩
  have hfloor : (S.card : ℝ) ≤ (2 * (translateFactor : ℝ)) * (k : ℝ) * theta1 k :=
    (Nat.cast_le.mpr hS).trans
      (Nat.floor_le (by unfold theta1; positivity))
  simpa only [sourceScale, theta1, mul_assoc] using hfloor

theorem fixed_prior_rich_tail [Inhabited RichBudget] {k degree b : ℕ} {d : Descriptor G} {θ a : ℝ}
    (hk : 0 < k) (hprior : PriorSizeBounds k d) (hθ : 0 < θ) (ha : 0 < a)
    (hS : (d.2.2.2.card : ℝ) ≤ (2 * (translateFactor : ℝ)) * (k : ℝ) * θ) :
    uniformProb (sourcePrior k d) (richObservable d degree b θ a) ≤
      (((Fintype.card G : ℝ) * ((4 * (translateFactor : ℝ)) : ℝ) ^ degree / (degree.factorial : ℝ)) /
        (a / 4)) ^ (b / degree) := by
  have hcap := source_density_cap (by exact_mod_cast hk : (0 : ℝ) < k)
    hprior.density_pos.le hS hprior.density_le
  exact observable_star_deletion_tail_constant (sourceFreeUniverse d) d.2.2.2
    (k - d.2.2.1.card) degree b hprior.remainder_le_free hθ
    (div_pos ha (by norm_num)) hcap

structure PreparedRichParent [Inhabited RichBudget] (p : ℕ) (A T : Finset G) where
  centers : Finset G
  exceptional : Finset G
  targets : Finset G
  rows : G → Finset G
  centers_card : centers.card ≤ H (Nat.sqrt p)
  exceptional_subset : exceptional ⊆ A
  exceptional_card : exceptional.card ≤ 30 * H (Nat.sqrt p)
  clean_multiplicity : ∀ t : G, representationCount (A \ exceptional) centers t ≤ 5
  targets_card : targets.card = nStar (Nat.sqrt p)
  row_card : ∀ x ∈ targets, (rows x).card = M1 (Nat.sqrt p)
  row_sources : ∀ x ∈ targets, rows x ⊆ T
  row_inputs : ∀ x ∈ targets, ∀ t ∈ rows x, x - t ∈ A \ exceptional
  no_loop : ∀ x ∈ targets, x ∉ loopTargets (A \ exceptional) T centers
  no_wedge : ∀ x ∈ targets, x ∉ wedgeTargets (A \ exceptional) T centers
  ordinary_weight : ∀ x ∈ targets, ∀ t ∈ rows x,
    ((ordinarySources T centers (x - t)).card : ℝ) ≤ R (Nat.sqrt p)
  ordinary_cap : ∀ v : G, v ∉ centers →
    (T.filter (fun t => t - v ∈ A)).card ≤ ordinaryCap (Nat.sqrt p)

def richTargets [Inhabited RichBudget] (A T : Finset G) (k : ℕ) : Finset G :=
  Finset.univ.filter (fun x => (k : ℝ) ^ alpha < (representationCount A T x : ℝ))

theorem rich_target_has_two_rows [Inhabited RichBudget] {A T : Finset G} {k : ℕ} {x : G}
    (hx : x ∈ richTargets A T k) : 2 * M1 k ≤ representationCount A T x := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hM : (M1 k : ℝ) ≤ (k : ℝ) ^ alpha / 2 :=
    Nat.floor_le (by positivity)
  have h : 2 * (M1 k : ℝ) ≤ (representationCount A T x : ℝ) := by linarith
  exact_mod_cast h

theorem exists_preparedRichParent [Inhabited RichBudget] (p : ℕ) {A T : Finset G}
    (hk : 0 < Nat.sqrt p) (hAk : A.card = Nat.sqrt p)
    (hT : T.card ≤ translateFactor * Nat.sqrt p)
    (hcode : NonzeroCodegreeBound A (J p))
    (hclean : UniformMultiplicityCleanup A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p)))
    (hcoef : ((translateFactor : ℝ) ^ 2) * ((J p : ℝ) + 1) ≤ (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ))
    (hM : 0 < M1 (Nat.sqrt p))
    (hroom : ((nStar (Nat.sqrt p) : ℝ) + (5 * (translateFactor : ℝ)) * (Nat.sqrt p : ℝ) *
        (1 + (H (Nat.sqrt p) : ℝ) * (J p : ℝ))) * (M1 (Nat.sqrt p) : ℝ) +
      (translateFactor : ℝ) * (Nat.sqrt p : ℝ) *
        (30 * (H (Nat.sqrt p) : ℝ) + (5 * (translateFactor : ℝ)) * (Nat.sqrt p : ℝ) / R (Nat.sqrt p)) ≤
      (N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ))
    (hrich : N (Nat.sqrt p) ≤ (richTargets A T (Nat.sqrt p)).card) :
    Nonempty (PreparedRichParent p A T) := by
  let k := Nat.sqrt p
  let D := MixedEnergy.highCenters A T ((k : ℝ) ^ (3 / 4 : ℝ))
  have hD : D.card ≤ H k := HighCenters.highCenters_card_le_H hk hAk hT hcode hcoef
  obtain ⟨E0, F, hE0A, hE0, hcap, hEFcard, hweight⟩ :=
    HighCenters.cleanup_with_heavy_inputs (hclean D hD) hT (show 0 < R k from Real.rpow_pos_of_pos (by exact_mod_cast hk) delta)
  let Bad := loopTargets (A \ E0) T D ∪ wedgeTargets (A \ E0) T D
  have hcode0 : NonzeroCodegreeBound (A \ E0) (J p) :=
    nonzeroCodegreeBound_mono_input Finset.sdiff_subset hcode
  have hbad0 : Bad.card ≤ (T.card * 5) * (1 + D.card * J p) :=
    card_badAliasTargets_le (fun t _ht => hcap t)
      (fun d₁ _hd₁ d₂ _hd₂ hne => filtered_common_target_card_le_codegree hcode0 T hne)
  have hbad : Bad.card ≤ (5 * translateFactor) * k * (1 + H k * J p) := by
    calc
      Bad.card ≤ (T.card * 5) * (1 + D.card * J p) := hbad0
      _ ≤ (translateFactor * k * 5) * (1 + H k * J p) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right 5 hT)
          (Nat.add_le_add_left (Nat.mul_le_mul_right (J p) hD) 1)
      _ = _ := by ring
  obtain ⟨X0, hX0, hX0card⟩ := Finset.exists_subset_card_eq hrich
  have hrich0 : ∀ x ∈ X0, 2 * M1 k ≤ representationCount A T x :=
    fun x hx => rich_target_has_two_rows (hX0 hx)
  have hroomNat : (nStar k + Bad.card) * M1 k + (E0 ∪ F).card * T.card ≤
      X0.card * M1 k := by
    have hbadR : (Bad.card : ℝ) ≤ (5 * (translateFactor : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ)) := by
      exact_mod_cast hbad
    have hTR : (T.card : ℝ) ≤ (translateFactor : ℝ) * (k : ℝ) := by exact_mod_cast hT
    have hEFR : ((E0 ∪ F).card : ℝ) ≤
        30 * (H k : ℝ) + (5 * (translateFactor : ℝ)) * (k : ℝ) / R k := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hEFcard
    have hbound : ((nStar k : ℝ) + (Bad.card : ℝ)) * (M1 k : ℝ) +
        ((E0 ∪ F).card : ℝ) * (T.card : ℝ) ≤
        (N k : ℝ) * (M1 k : ℝ) := by
      calc
        _ ≤ ((nStar k : ℝ) + (5 * (translateFactor : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ))) *
            (M1 k : ℝ) +
            (30 * (H k : ℝ) + (5 * (translateFactor : ℝ)) * (k : ℝ) / R k) * ((translateFactor : ℝ) * (k : ℝ)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hbadR) (Nat.cast_nonneg _)
          · exact mul_le_mul hEFR hTR (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hEFR)
        _ ≤ _ := by simpa only [mul_comm (30 * (H k : ℝ) + _)] using hroom
    rw [hX0card]
    exact_mod_cast hbound
  obtain ⟨X, hXX0, hXcard, W, hW⟩ :=
    exists_retained_rows A (E0 ∪ F) T X0 Bad (M1 k) (nStar k) hM hrich0 hroomNat
  have hinput : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A \ E0 := by
    intro x hx t ht
    rcases Finset.mem_sdiff.mp ((hW x hx).2.2.1 t ht) with ⟨hinA, hout⟩
    exact Finset.mem_sdiff.mpr ⟨hinA, fun h => hout (Finset.mem_union_left _ h)⟩
  refine ⟨{
    centers := D
    exceptional := E0
    targets := X
    rows := W
    centers_card := hD
    exceptional_subset := hE0A
    exceptional_card := hE0
    clean_multiplicity := hcap
    targets_card := hXcard
    row_card := fun x hx => (hW x hx).2.2.2
    row_sources := fun x hx => (hW x hx).2.1
    row_inputs := hinput
    no_loop := ?_
    no_wedge := ?_
    ordinary_weight := ?_
    ordinary_cap := ?_ }⟩
  · intro x hx hl
    exact (hW x hx).1 (Finset.mem_union_left _ hl)
  · intro x hx hw
    exact (hW x hx).1 (Finset.mem_union_right _ hw)
  · intro x hx t ht
    exact hweight (x - t) ((hW x hx).2.2.1 t ht)
  · intro v hv
    exact Nat.le_floor (MixedEnergy.ordinaryOverlap_le_of_not_mem_highCenters hv)

structure RichParameterConditions [Inhabited RichBudget] (p : ℕ) : Prop where
  k_pos : 0 < Nat.sqrt p
  theta_pos : 0 < theta1 (Nat.sqrt p)
  theta_le_one : theta1 (Nat.sqrt p) ≤ 1
  star_pos : 0 < starScale (Nat.sqrt p)
  root_pos : 0 < rootScale (Nat.sqrt p)
  row_pos : 0 < M1 (Nat.sqrt p)
  moment_pos : 1 ≤ momentOrder (Nat.sqrt p)
  high_coefficient : ((translateFactor : ℝ) ^ 2) * ((J p : ℝ) + 1) ≤ (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ)
  matching_small : 2 * M1 (Nat.sqrt p) * (M1 (Nat.sqrt p) - 2).choose (ell - 2) ≤
    (M1 (Nat.sqrt p)).choose ell
  root_ratio :
    (∑ j ∈ Finset.range (ell + 1), momentChoose (Nat.sqrt p) j *
      rootedDerivativeBound (translateFactor * Nat.sqrt p) (ordinaryCap (Nat.sqrt p)) (J p)
        (M1 (Nat.sqrt p)) ell (theta1 (Nat.sqrt p)) j) /
      (2 * rootScale (Nat.sqrt p)) ≤ (3 / 4 : ℝ)
  source_failure : chosenFailure p + (Nat.sqrt p : ℝ) *
    (3 / 4 : ℝ) ^ momentOrder (Nat.sqrt p) + (1 / 2 : ℝ) < 1
  row_room : ((nStar (Nat.sqrt p) : ℝ) + (5 * (translateFactor : ℝ)) * (Nat.sqrt p : ℝ) *
      (1 + (H (Nat.sqrt p) : ℝ) * (J p : ℝ))) * (M1 (Nat.sqrt p) : ℝ) +
    (translateFactor : ℝ) * (Nat.sqrt p : ℝ) *
      (30 * (H (Nat.sqrt p) : ℝ) + (5 * (translateFactor : ℝ)) * (Nat.sqrt p : ℝ) / R (Nat.sqrt p)) ≤
    (N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ)

theorem eventually_richParameterConditions [Inhabited RichBudget] : ∀ᶠ p : ℕ in atTop,
    RichParameterConditions p := by
  filter_upwards [HighCenters.eventually_highCenter_coefficient,
    Asymptotics.nat_sqrt_tendsto_atTop.eventually eventually_starScale_pos,
    (Asymptotics.M1_tendsto_atTop.comp Asymptotics.nat_sqrt_tendsto_atTop).eventually_ge_atTop 1,
    (momentOrder_tendsto_atTop.comp Asymptotics.nat_sqrt_tendsto_atTop).eventually_ge_atTop 1,
    Asymptotics.nat_sqrt_tendsto_atTop.eventually eventually_matching_three_quarters,
    eventually_rootedMoment_ratio_le_three_quarters,
    eventually_common_source_failure_lt_one, eventually_row_room]
    with p hcoef hstar hrow hmoment hmatch hroot hfailure hroom
  have htheta := source_theta_pos_le_one epsilon1_pos.le (Nat.succ_le_of_lt hcoef.1)
  exact ⟨hcoef.1, htheta.1, htheta.2, hstar, hroot.1,
    Nat.zero_lt_one.trans_le hrow, hmoment, hcoef.2, hmatch,
    by rw [rootedMomentBase_eq]; exact hroot.2, hfailure, hroom⟩

theorem PreparedRichParent.row_inputs_original [Inhabited RichBudget] {p : ℕ} {A T : Finset G}
    (data : PreparedRichParent p A T) :
    ∀ x ∈ data.targets, ∀ t ∈ data.rows x, x - t ∈ A :=
  fun x hx t ht => (Finset.mem_sdiff.mp (data.row_inputs x hx t ht)).1

theorem prepared_score_tail [Inhabited RichBudget] {p : ℕ} {A T : Finset G}
    (hp : RichParameterConditions p) (hAk : A.card = Nat.sqrt p)
    (hcode : NonzeroCodegreeBound A (J p)) (data : PreparedRichParent p A T) :
    bernoulliMean T (theta1 (Nat.sqrt p)) (fun S =>
      if richSourceScore T data.centers data.targets data.rows ell (theta1 (Nat.sqrt p)) S <
        starScale (Nat.sqrt p) / 2 then 1 else 0) ≤ chosenFailure p := by
  let v := (validChosenStars T data.centers data.targets data.rows ell).card
  have hthree : 3 * (data.targets.card * (M1 (Nat.sqrt p)).choose ell) ≤ 4 * v :=
    validChosenStars_card_three_quarters (by exact ell_two_le) data.row_card
      data.row_sources data.row_inputs data.no_loop data.no_wedge hp.matching_small
  rw [data.targets_card] at hthree
  have hv : (3 / 4 : ℝ) * starScale (Nat.sqrt p) ≤ (v : ℝ) := by
    have h : (3 : ℝ) * ((nStar (Nat.sqrt p) : ℝ) *
        ((M1 (Nat.sqrt p)).choose ell : ℝ)) ≤ 4 * (v : ℝ) := by exact_mod_cast hthree
    dsimp only [starScale]
    linarith
  have hgap : starScale (Nat.sqrt p) / 2 < (v : ℝ) := by
    nlinarith [hp.star_pos]
  have htail := valid_free_star_lower_tail (d := ell) data.row_card data.row_sources
    data.row_inputs_original hcode data.ordinary_weight hp.theta_pos hp.theta_le_one hgap
  apply htail.trans
  rw [hAk, chosenMomentBase_eq]
  exact centered_square_gap_le_chosenFailure p hp.star_pos hv
    (le_add_of_nonneg_right (chosenCorrection_nonneg p)) le_rfl

theorem prepared_influence_tail [Inhabited RichBudget] {p : ℕ} {A T : Finset G}
    (hp : RichParameterConditions p) (hT : T.card ≤ translateFactor * Nat.sqrt p)
    (hcode : NonzeroCodegreeBound A (J p)) (data : PreparedRichParent p A T)
    {u : G} (hu : u ∈ A \ data.exceptional) :
    bernoulliMean T (theta1 (Nat.sqrt p)) (fun S =>
      if u ∉ protectedInputs A data.exceptional S data.centers ∧
        2 * rootScale (Nat.sqrt p) < richSourceInfluence T data.centers data.targets
          data.rows ell (theta1 (Nat.sqrt p)) u S then 1 else 0) ≤
      (3 / 4 : ℝ) ^ momentOrder (Nat.sqrt p) := by
  have htail := free_input_influence_tail (d := ell) (z := momentOrder (Nat.sqrt p))
    (t := 2 * rootScale (Nat.sqrt p))
    hT data.row_card data.row_inputs_original data.ordinary_cap hcode
    hp.theta_pos hp.theta_le_one (mul_pos (by norm_num) hp.root_pos) hp.moment_pos hu
  apply htail.trans
  apply pow_le_pow_left₀ _ hp.root_ratio
  apply div_nonneg _ (mul_nonneg (by norm_num) hp.root_pos.le)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (rootedDerivativeBound_nonneg _ _ _ _ _ _ hp.theta_pos.le)

theorem prepared_source_seed [Inhabited RichBudget] {p : ℕ} {A T : Finset G}
    (hp : RichParameterConditions p) (hAk : A.card = Nat.sqrt p)
    (hT : T.card ≤ translateFactor * Nat.sqrt p) (hcode : NonzeroCodegreeBound A (J p))
    (data : PreparedRichParent p A T) :
    ∃ S ⊆ T, (S.card : ℝ) ≤ (2 * (translateFactor : ℝ)) * (Nat.sqrt p : ℝ) * theta1 (Nat.sqrt p) ∧
      richObservable (data.centers, data.exceptional,
        protectedInputs A data.exceptional S data.centers, S)
        ell (richBudget (Nat.sqrt p)) (theta1 (Nat.sqrt p)) (starScale (Nat.sqrt p))
        (A \ protectedInputs A data.exceptional S data.centers) := by
  have hcard : ((A \ data.exceptional).card : ℝ) ≤ (Nat.sqrt p : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : A \ data.exceptional ⊆ A)).trans hAk.le
  have hsmall : chosenFailure p + (1 / 2 : ℝ) + ((A \ data.exceptional).card : ℝ) *
      (3 / 4 : ℝ) ^ momentOrder (Nat.sqrt p) < 1 := by
    have h := mul_le_mul_of_nonneg_right hcard
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (momentOrder (Nat.sqrt p)))
    linarith [hp.source_failure]
  obtain ⟨S, hST, hS, hobs⟩ := exists_seed_for_observable_of_tail_bounds
    data.row_inputs hT hp.theta_pos hp.theta_le_one hp.star_pos
    (mul_nonneg (by norm_num) hp.root_pos.le)
    (richBudget_retention_le (Nat.sqrt p) hp.k_pos)
    (prepared_score_tail hp hAk hcode data)
    (fun u hu => prepared_influence_tail hp hT hcode data hu) hsmall
  refine ⟨S, hST, ?_, hobs⟩
  calc
    (S.card : ℝ) ≤ 2 * ((translateFactor * Nat.sqrt p : ℕ) : ℝ) * theta1 (Nat.sqrt p) := hS
    _ = _ := by push_cast; ring

theorem exists_descriptor_of_rich_parent [Inhabited RichBudget] {p : ℕ} {A T : Finset G}
    (hp : RichParameterConditions p) (hAk : A.card = Nat.sqrt p)
    (hT : T.card ≤ translateFactor * Nat.sqrt p) (hcode : NonzeroCodegreeBound A (J p))
    (hclean : UniformMultiplicityCleanup A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p)))
    (hrich : N (Nat.sqrt p) ≤ (richTargets A T (Nat.sqrt p)).card) :
    ∃ d ∈ richDescriptorFamily (H (Nat.sqrt p))
        (RichDescriptorTail.sourceCardCap (Nat.sqrt p)),
      sourceConsistent (Nat.sqrt p) d A ∧
        richObservable d ell (richBudget (Nat.sqrt p)) (theta1 (Nat.sqrt p))
          (starScale (Nat.sqrt p)) (A \ d.2.2.1) := by
  obtain ⟨data⟩ := exists_preparedRichParent p hp.k_pos hAk hT hcode hclean
    hp.high_coefficient hp.row_pos hp.row_room hrich
  obtain ⟨S, hST, hS, hobs⟩ := prepared_source_seed hp hAk hT hcode data
  exact descriptor_of_source hAk data.exceptional_subset data.centers_card
    data.exceptional_card (Nat.le_floor hS) (fun t _ht => data.clean_multiplicity t) hobs

theorem fixed_prior_rich_tail_comparison [Inhabited RichBudget] {p : ℕ}
    (hp : RichParameterConditions p)
    (hupper : Fintype.card G ≤ 4 * (Nat.sqrt p) ^ 2)
    {d : Descriptor G}
    (hd : d ∈ richDescriptorFamily (H (Nat.sqrt p))
      (RichDescriptorTail.sourceCardCap (Nat.sqrt p)))
    (hprior : PriorSizeBounds (Nat.sqrt p) d) :
    uniformProb (sourcePrior (Nat.sqrt p) d)
      (richObservable d ell (richBudget (Nat.sqrt p)) (theta1 (Nat.sqrt p))
        (starScale (Nat.sqrt p))) ≤
      RichDescriptorTail.deletionBase (Nat.sqrt p) ^
        RichDescriptorTail.deletionOrder (Nat.sqrt p) := by
  have hcaps := richDescriptorFamily_sizeCaps hd
  have hS : (d.2.2.2.card : ℝ) ≤ (2 * (translateFactor : ℝ)) * (Nat.sqrt p : ℝ) * theta1 (Nat.sqrt p) := by
    simpa only [sourceScale, theta1, mul_assoc] using hcaps.sources
  have hraw := fixed_prior_rich_tail (degree := ell) (b := richBudget (Nat.sqrt p))
    hp.k_pos hprior hp.theta_pos hp.star_pos hS
  have hbase :
      (((Fintype.card G : ℝ) * ((4 * (translateFactor : ℝ)) : ℝ) ^ ell / (ell.factorial : ℝ)) /
        (starScale (Nat.sqrt p) / 4)) =
      2 * (Fintype.card G : ℝ) * RichDescriptorTail.meanConstant /
        (starScale (Nat.sqrt p) / 2) := by
    unfold RichDescriptorTail.meanConstant
    simp only [div_div_eq_mul_div]
    ring
  rw [hbase] at hraw
  exact hraw.trans (RichDescriptorTail.fixedPriorTail_le_deletionTail hupper)

def originalInputGate (p : ℕ) (A : Finset G) : Prop :=
  NonzeroCodegreeBound A (J p) ∧
    UniformMultiplicityCleanup A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p))

def hasRichParent [Inhabited RichBudget] (p : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card ≤ translateFactor * Nat.sqrt p ∧
    N (Nat.sqrt p) ≤ (richTargets A T (Nat.sqrt p)).card

theorem rich_failure_bound [Inhabited RichBudget] {p : ℕ} (hp : RichParameterConditions p)
    (hcard : 2 ≤ Fintype.card G)
    (hupper : Fintype.card G ≤ 4 * (Nat.sqrt p) ^ 2)
    (hprior : ∀ d ∈ richDescriptorFamily (G := G) (H (Nat.sqrt p))
        (RichDescriptorTail.sourceCardCap (Nat.sqrt p)), PriorSizeBounds (Nat.sqrt p) d) :
    uniformProb (exactSlice (Finset.univ : Finset G) (Nat.sqrt p)) (hasRichParent p) ≤
      uniformProb (exactSlice (Finset.univ : Finset G) (Nat.sqrt p))
        (fun A => ¬ originalInputGate p A) +
      RichDescriptorTail.richDescriptorTail (Nat.sqrt p) := by
  let family := richDescriptorFamily (G := G) (H (Nat.sqrt p))
    (RichDescriptorTail.sourceCardCap (Nat.sqrt p))
  let tail := RichDescriptorTail.deletionBase (Nat.sqrt p) ^
    RichDescriptorTail.deletionOrder (Nat.sqrt p)
  have hunion := DescriptorUnion.probability_le_gate_failure_add_card_mul
    (exactSlice (Finset.univ : Finset G) (Nat.sqrt p)) family (originalInputGate p) (hasRichParent p)
    (fun d A => sourceConsistent (Nat.sqrt p) d A ∧ richObservable d ell (richBudget (Nat.sqrt p))
      (theta1 (Nat.sqrt p)) (starScale (Nat.sqrt p)) (A \ d.2.2.1)) tail
    (fun A hA hgood ⟨T, hT, hrich⟩ => exists_descriptor_of_rich_parent hp
      (mem_exactSlice.mp hA).2 hT hgood.1 hgood.2 hrich)
    (fun d hd => (source_joint_probability_le _ d (hprior d hd).protected_le _).trans
      (fixed_prior_rich_tail_comparison hp hupper hd (hprior d hd)))

  have hfamily : (family.card : ℝ) ≤ RichDescriptorTail.descriptorFactor (Nat.sqrt p) := by
    have hc : (family.card : ℝ) ≤ (Fintype.card G : ℝ) ^
        (122 * H (Nat.sqrt p) + 12 * RichDescriptorTail.sourceCardCap (Nat.sqrt p)) := by
      exact_mod_cast (richDescriptorFamily_card_le (H (Nat.sqrt p))
        (RichDescriptorTail.sourceCardCap (Nat.sqrt p)) hcard)
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hupper) _)
  exact hunion.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hfamily
      (pow_nonneg (RichDescriptorTail.deletionBase_nonneg _) _)))

noncomputable def primeRichFailure [Inhabited RichBudget] (p : PrimeIndex) : ℝ :=
  uniformProb (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (hasRichParent (p : ℕ))

theorem eventually_primeRichFailure_le [Inhabited RichBudget] : ∀ᶠ p : PrimeIndex in atTop,
    primeRichFailure p ≤ CodegreeMultiplicityTail.primeCommonInputFailure p +
      RichDescriptorTail.richDescriptorTail (Nat.sqrt (p : ℕ)) := by
  filter_upwards [Asymptotics.prime_val_tendsto_atTop.eventually
      eventually_richParameterConditions,
    Asymptotics.prime_val_tendsto_atTop.eventually
      (eventually_uniform_sqrt_prior_size_bounds epsilon1_pos (by positivity : (0 : ℝ) ≤ (2 * (translateFactor : ℝ))))]
    with p hp hpriors
  have hcard : 2 ≤ Fintype.card (ZMod (p : ℕ)) := by
    simpa only [ZMod.card] using p.property.two_le
  have hupper : Fintype.card (ZMod (p : ℕ)) ≤ 4 * (Nat.sqrt (p : ℕ)) ^ 2 := by
    have hs := Nat.lt_succ_sqrt' (p : ℕ)
    have hk : 1 ≤ Nat.sqrt (p : ℕ) := Nat.succ_le_of_lt hp.k_pos
    have hm := Nat.mul_le_mul_left (Nat.sqrt (p : ℕ)) hk
    simpa only [ZMod.card] using (show (p : ℕ) ≤ 4 * (Nat.sqrt (p : ℕ)) ^ 2 by nlinarith)
  have hprior : ∀ d ∈ richDescriptorFamily (G := ZMod (p : ℕ)) (H (Nat.sqrt (p : ℕ)))
      (RichDescriptorTail.sourceCardCap (Nat.sqrt (p : ℕ))),
      PriorSizeBounds (Nat.sqrt (p : ℕ)) d := by
    intro d hd
    exact hpriors (ZMod (p : ℕ)) d (by simp only [ZMod.card])
      (richDescriptorFamily_sizeCaps hd)
  exact rich_failure_bound hp hcard hupper hprior

theorem primeRichFailure_tendsto_zero [Inhabited RichBudget] :
    Tendsto primeRichFailure atTop (𝓝 (0 : ℝ)) := by
  have hupper : Tendsto (fun p : PrimeIndex =>
      CodegreeMultiplicityTail.primeCommonInputFailure p +
        RichDescriptorTail.richDescriptorTail (Nat.sqrt (p : ℕ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using
      CodegreeMultiplicityTail.primeCommonInputFailure_tendsto_zero.add
        RichDescriptorTail.prime_richDescriptorTail_tendsto_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall (fun p => uniformProb_nonneg _ _)
  · exact eventually_primeRichFailure_le

end

end Green39Submission.RichObstruction

end

end

namespace Green39Rich
open Filter Topology Green39Submission

noncomputable def threshold (d k : ℕ) : ℝ :=
  (k : ℝ) ^ Green39BudgetPowers.alpha (Green39BudgetPowers.degree d)

noncomputable def allowance (d k : ℕ) : ℕ :=
  ⌊(k : ℝ) ^ (2 - Green39BudgetPowers.delta (Green39BudgetPowers.degree d))⌋₊

def bad {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d k : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card ≤ d * k ∧
    allowance d k ≤ (Integration.richTargets A T (threshold d k)).card

noncomputable def probability (d : ℕ) (p : PrimeIndex) : ℝ :=
  uniformProb (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (bad d (Nat.sqrt (p : ℕ)))

theorem probability_zero_budget (p : PrimeIndex) : probability 0 p = 0 := by
  classical
  let k := Nat.sqrt (p : ℕ)
  have hk : 1 ≤ k := Nat.le_sqrt.mpr (by simpa using p.2.one_lt.le)
  have hL := Green39BudgetPowers.budget_power_gates 0
  have hδ : Green39BudgetPowers.delta (Green39BudgetPowers.degree 0) < 2 := by
    have h := hL.rich_thinning
    unfold Green39BudgetPowers.epsilonRich at h
    linarith
  have hN : 1 ≤ allowance 0 k := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk) (sub_nonneg.mpr hδ.le)
  have hempty (A : Finset (ZMod (p : ℕ))) : ¬ bad 0 k A := by
    rintro ⟨T, hT, hc⟩
    have he : T = ∅ := Finset.card_eq_zero.mp (by simpa using hT)
    subst T
    have ht : 0 ≤ threshold 0 k := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hx : Integration.richTargets A ∅ (threshold 0 k) = ∅ := by
      ext x
      simp [Integration.mem_richTargets, representationCount, not_lt.mpr ht]
    rw [hx, Finset.card_empty] at hc
    omega
  simp only [probability, uniformProb]
  change (((exactSlice Finset.univ k).filter (bad 0 k)).card : ℝ) / _ = 0
  simp [Finset.filter_false_of_mem (fun A _ => hempty A)]

end Green39Rich

namespace Green39Rich
open Filter Topology Green39Submission

theorem richTargets_eq [Inhabited RichBudget] {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] (A T : Finset G) (k : ℕ) :
    RichObstruction.richTargets A T k = Integration.richTargets A T (threshold translateFactor k) := by
  classical
  unfold RichObstruction.richTargets Integration.richTargets
  apply Finset.filter_congr
  intro x _
  rfl

theorem primeRichFailure_eq [Inhabited RichBudget] (p : PrimeIndex) :
    RichObstruction.primeRichFailure p = probability translateFactor p := by
  apply uniformProb_congr
  intro A _
  simp only [RichObstruction.hasRichParent, bad, richTargets_eq, allowance,
    Parameters.N, Parameters.delta, Parameters.alpha, Parameters.L,
    Green39BudgetPowers.delta, Green39BudgetPowers.alpha]

theorem rich_failure_limit (d : ℕ) :
    Tendsto (probability d) atTop (𝓝 (0 : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact tendsto_const_nhds.congr (fun p => (probability_zero_budget p).symm)
  · let : Inhabited RichBudget := ⟨⟨d, hd⟩⟩
    exact RichObstruction.primeRichFailure_tendsto_zero.congr primeRichFailure_eq

end Green39Rich

end

section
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

end

section
open Filter Topology Green39Submission Green39BudgetPowers
open scoped Pointwise

namespace G39Integration

def CertificateTheorem : Prop :=
  ∀ d : ℕ, 0 < d → ∃ Cμ Cδ : ℝ, 0 ≤ Cμ ∧ 0 < Cδ ∧
    G39Sparse.SourceObligation d (Scalar.newtonCoeff (degree d) (d + 1))
      (Scalar.budgetMargin (degree d) (d + 1)) Cμ Cδ

theorem coverable_subset {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d k : ℕ) (γ : ℝ) (hγ : 0 < γ) (A : Finset G)
    (h : ∃ T : Finset G, T.card ≤ d * k ∧ A + T = Finset.univ) :
    Green39Rich.bad d k A ∨ ¬ Integration.SparseHoleObstruction A (d * k)
      (G39Sparse.profileThreshold (degree d) k) (G39Sparse.maskAllowance (degree d) k) γ := by
  obtain ⟨T, ht, hcover⟩ := h
  by_cases hr : Green39Rich.bad d k A
  · exact Or.inl hr
  right
  intro hs
  let X := Integration.richTargets A T (Green39Rich.threshold d k)
  have hX : X.card < Green39Rich.allowance d k := lt_of_not_ge (fun h => hr ⟨T, ht, h⟩)
  have holes := hs T ht X hX.le (fun x hx => le_of_not_gt (fun h =>
    hx ((Integration.mem_richTargets A T _ x).2 h)))
  rw [holeSet, hcover, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] at holes
  exact (not_le_of_gt (mul_pos hγ (Nat.cast_pos.mpr Fintype.card_pos))) holes

theorem coverable_eq (p : PrimeIndex) (d : ℕ) :
    (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ) =
    uniformProb (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt p))
      (fun A => ∃ T : Finset (ZMod (p : ℕ)), T.card ≤ d * Nat.sqrt p ∧ A + T = Finset.univ) := by
  classical
  unfold Green39.proportionCoverable uniformProb exactSlice
  simp only [dif_neg p.property.ne_zero, if_neg (not_lt.mpr (Nat.sqrt_le_self _))]
  push_cast
  congr

theorem coverable_bound (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (p : PrimeIndex) :
    (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ) ≤
    Green39Rich.probability d p + G39Sparse.failure d
      (fun q => G39Sparse.profileThreshold (degree d) (Nat.sqrt q))
      (fun q => G39Sparse.maskAllowance (degree d) (Nat.sqrt q)) γ p := by
  rw [coverable_eq]
  exact (uniformProb_mono _ _ _ (fun A _ => coverable_subset d _ γ hγ A)).trans
    (uniformProb_or_le _ _ _)

theorem zero_of_certificate (hs : CertificateTheorem) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun p : PrimeIndex =>
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Cμ, Cδ, hμ, hδ, hcert⟩ := hs d hd
  have hβ := Scalar.budgetMargin_pos (degree_gates d).2.2
  have ht := G39Sparse.squareRoot_sparse_limit d (Scalar.newtonCoeff_top_neg (degree_gates d).2.1)
    hβ hμ hδ hcert
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (Green39Rich.rich_failure_limit d).add ht)
    (Eventually.of_forall fun p => by rw [coverable_eq]; exact uniformProb_nonneg _ _)
    (Eventually.of_forall (coverable_bound d (div_pos hβ (by norm_num))))

theorem disproof_of_certificate (hs : CertificateTheorem) :
    ¬ (type_of% @Green39.green_39.variant_theta) :=
  G39Theta.bridge_of_cofinal_zero fun n =>
    ⟨n + 1, Nat.le_succ n, zero_of_certificate hs (n + 1) (Nat.succ_pos n)⟩

end G39Integration

end

section
namespace G39Certificate
open Filter Topology Asymptotics Green39BudgetPowers G39Sparse
noncomputable section

abbrev coeff (d : ℕ) := Green39Submission.Scalar.newtonCoeff (degree d) (d + 1)
abbrev margin (d : ℕ) := Green39Submission.Scalar.budgetMargin (degree d) (d + 1)
abbrev amplitude (L : ℕ) := (2 : ℝ) ^ L
abbrev rowConstant (d : ℕ) := Green39Submission.ConditionalMean.absoluteRowConstant
  (degree d) (d + 1 : ℕ)

def orderBound (e : ℝ) (f : ℕ → ℝ) : Prop :=
  f =O[atTop] fun k : ℕ => (k : ℝ) ^ e

variable {e a b : ℝ} {f g : ℕ → ℝ}

theorem power_order (e : ℝ) : orderBound e (fun k : ℕ => (k : ℝ) ^ e) :=
  isBigO_refl _ _

theorem orderBound.mul (h : orderBound a f) (h' : orderBound b g) :
    orderBound (a+b) (fun k => f k * g k) := by
  apply (Asymptotics.IsBigO.mul h h').congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (Real.rpow_add (by exact_mod_cast hk : (0:ℝ) < k) a b).symm

theorem orderBound.pow (h : orderBound a f) (n : ℕ) :
    orderBound (a*n) (fun k => f k ^ n) := by
  apply (Asymptotics.IsBigO.pow h n).congr_right
  intro k
  exact (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm

theorem orderBound.raise (h : orderBound a f) (hab : a ≤ b) : orderBound b f := by
  apply Asymptotics.IsBigO.trans h
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hab

theorem orderBound.small (h : orderBound a f) (hab : a < b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, f k ≤ c * (k:ℝ)^b := by
  obtain ⟨C,hC⟩ := h.bound
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hc, hC, eventually_ge_atTop 1] with k hlim hbound hk
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  change C * (k:ℝ)^(-(b-a)) ≤ c at hlim
  rw [neg_sub, Real.rpow_sub hpos, ← mul_div_assoc] at hlim
  have := (div_le_iff₀ (Real.rpow_pos_of_pos hpos b)).mp hlim
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at hbound
  exact (le_abs_self _).trans (hbound.trans this)

theorem orderBound.dom {g : ℕ → ℝ} (h : orderBound a g)
    (hfg : ∀ᶠ k in atTop, 0 ≤ f k ∧ f k ≤ g k) : orderBound a f := by
  apply Asymptotics.IsBigO.trans _ h
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [hfg] with k hk
  simpa only [Real.norm_eq_abs, abs_of_nonneg hk.1] using hk.2

theorem orderBound.add (hf : orderBound a f) (hg : orderBound a g) :
    orderBound a (fun k => f k + g k) := Asymptotics.IsBigO.add hf hg

theorem orderBound.scale (h : orderBound a f) (c : ℝ) : orderBound a (fun k => c * f k) :=
  Asymptotics.IsBigO.const_mul_left h c

theorem one_order : orderBound 1 (fun k : ℕ => (k:ℝ)) := by
  simpa only [Real.rpow_one] using power_order 1

theorem const_order (c : ℝ) : orderBound 0 (fun _ => c) := by
  simpa only [Real.rpow_zero, mul_one] using (power_order 0).scale c

theorem M_order {L : ℕ} (hL : 2 ≤ L) : orderBound (alpha L) (fun k => (M L k : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop 1] with k hk
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using (M_bounds hL hk).2

theorem inv_theta_order (L : ℕ) : orderBound (epsilonSparse L) (fun k => (theta L k)⁻¹) := by
  simpa only [theta, Real.rpow_neg (Nat.cast_nonneg _), inv_inv] using power_order (epsilonSparse L)

theorem budget_order {L : ℕ} (hL : 2 ≤ L) :
    orderBound (deletionPower L) (fun k => (budget L k : ℝ)) :=
  (power_order _).dom <| by
    filter_upwards [eventually_ge_atTop 1] with k hk using ⟨Nat.cast_nonneg _,(budget_bounds hL hk).2⟩

end
end G39Certificate

end

section
open Finset (mem_add mem_filter mul_sum range sum_congr sum_le_sum sum_nonneg)
section
section

namespace Green39Submission

open scoped BigOperators Pointwise

universe u v

theorem mem_holeSet {G : Type v} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (A T : Finset G) (x : G) :
    x ∈ holeSet A T ↔ x ∉ A + T := by
  simp [holeSet]

end Green39Submission

end

section

namespace Green39Submission

open scoped BigOperators Pointwise

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem representationCount_pos_iff {A T : Finset G} {x : G} :
    0 < representationCount A T x ↔ x ∈ A + T := by
  classical
  rw [representationCount, Finset.card_pos]
  constructor
  · rintro ⟨t, ht⟩
    rcases mem_filter.mp ht with ⟨ht, hxt⟩
    exact mem_add.mpr ⟨x - t, hxt, t, ht, sub_add_cancel x t⟩
  · intro hx
    rcases mem_add.mp hx with ⟨a, ha, t, ht, rfl⟩
    exact ⟨t, mem_filter.mpr ⟨ht, by simpa using ha⟩⟩

theorem representationCount_eq_zero_iff {A T : Finset G} {x : G} :
    representationCount A T x = 0 ↔ x ∉ A + T := by
  rw [← representationCount_pos_iff]
  omega

theorem representationCount_mono {A A' T T' : Finset G}
    (hA : A ⊆ A') (hT : T ⊆ T') (x : G) :
    representationCount A T x ≤ representationCount A' T' x := by
  apply Finset.card_le_card
  intro t ht
  rcases mem_filter.mp ht with ⟨ht, hxt⟩
  exact mem_filter.mpr ⟨hT ht, hA hxt⟩

section Finite

variable [Fintype G]

theorem holeSet_eq_filter_zero (A T : Finset G) :
    holeSet A T = Finset.univ.filter (fun x => representationCount A T x = 0) := by
  ext x
  simp [mem_holeSet, representationCount_eq_zero_iff]

end Finite

end Green39Submission

end

section

namespace Green39Submission.RichStar

open scoped BigOperators Pointwise

section SourceStarConcentration

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

open SourceProbability RawMoments

open scoped Classical

theorem exists_source_sample_of_bad_sum_lt_one
    {κ : Type*} (T : Finset V) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (J : Finset κ) (good : κ → Finset V → Prop)
    (hsmall : (∑ j ∈ J,
      bernoulliMean T θ (fun S => if good j S then 0 else 1)) < 1) :
    ∃ S ⊆ T, ∀ j ∈ J, good j S := by
  classical
  by_contra hnone
  have hpoint : ∀ S, S ⊆ T →
      (1 : ℝ) ≤ ∑ j ∈ J, if good j S then 0 else 1 := by
    intro S hST
    have hbad : ∃ j ∈ J, ¬ good j S := by
      by_contra h
      apply hnone
      refine ⟨S, hST, ?_⟩
      intro j hj
      by_contra hgj
      exact h ⟨j, hj, hgj⟩
    obtain ⟨j, hj, hgj⟩ := hbad
    have hn (i : κ) (_hi : i ∈ J) :
        (0 : ℝ) ≤ if good i S then 0 else 1 := by split_ifs <;> norm_num
    simpa only [if_neg hgj] using Finset.single_le_sum hn hj
  have hm := bernoulliMean_mono T hθ hθ1 hpoint
  rw [bernoulliMean_one, bernoulliMean_sum] at hm
  linarith

end SourceStarConcentration

end Green39Submission.RichStar

end

section

namespace Green39Submission.RootedDerivativeBounds

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem sourceDerivative_const_mul {G : Type*} [DecidableEq G] {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι → Finset G) (weight : ι → ℝ)
    (K θ : ℝ) (B : Finset G) :
    RawMoments.sourceDerivative I support (fun i => K * weight i) θ B =
      K * RawMoments.sourceDerivative I support weight θ B := by
  classical
  unfold RawMoments.sourceDerivative
  rw [mul_sum]
  apply sum_congr rfl
  intro i _hi
  split_ifs <;> simp [mul_assoc]

theorem sourceDerivative_scaled_subfamily_le_profile
    {S A : Finset G} {W : G → Finset G} {I : Finset (G × Finset G)}
    {u : G} {d M Q J : ℕ} (hI : I ⊆ rootedStars S W d)
    (hM : ∀ t ∈ S, (W t).card ≤ M)
    (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hQ : ∀ q ∈ S, (S.filter (fun t => u + t - q ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (B : Finset G) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) :
    RawMoments.sourceDerivative I (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) θ B ≤
      K * rootedDerivativeBound S.card Q J M d θ B.card := by
  rw [sourceDerivative_const_mul]
  simp only [inv_pow]
  exact mul_le_mul_of_nonneg_left
    (sourceDerivative_subfamily_le_profile hI hM hA hQ hJ B hθ) hK

end Green39Submission.RootedDerivativeBounds

end

section

namespace Green39Submission.ProtectedScores

open scoped BigOperators Pointwise Classical

open Green39Submission.SourceProbability Green39Submission.RawMoments

universe u v w

section Newton

theorem newtonValue_zero (a : ℕ → ℝ) (L : ℕ) :
    newtonValue a L 0 = a 0 := by
  induction L with
  | zero => simp [newtonValue]
  | succ L ih =>
      simpa [newtonValue, Finset.sum_range_succ] using ih

theorem clippedInverseNewton_eq_zero (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    {n : ℕ} (h : L < n) : clippedInverseNewton a L θ n = 0 := by
  simp [clippedInverseNewton, Nat.not_le.mpr h]

theorem abs_clippedInverseNewton_sub_le (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (m n : ℕ) :
    |clippedInverseNewton a L θ m - clippedInverseNewton a L θ n| ≤
      2 * inverseNewtonBound a L θ := by
  exact (abs_sub _ _).trans (by
    have hm := abs_clippedInverseNewton_le a L θ m
    have hn := abs_clippedInverseNewton_le a L θ n
    linarith)

private theorem inverseNewtonBound_le_sum (a : ℕ → ℝ) (L : ℕ) {θ A : ℝ}
    (hθ : 0 ≤ θ) (ha : ∀ j, j ≤ L → |a j| ≤ A) :
    inverseNewtonBound a L θ ≤ A * ∑ j ∈ range (L+1), (θ⁻¹)^j * (L.choose j : ℝ) := by
  rw [inverseNewtonBound, abs_of_nonneg (inv_nonneg.mpr hθ), mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha j (Finset.mem_range_succ_iff.mp hj)) (by positivity))
    (Nat.cast_nonneg _)

theorem inverseNewtonBound_le (a : ℕ → ℝ) (L : ℕ) {θ A : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A)
    (ha : ∀ j, j ≤ L → |a j| ≤ A) :
    inverseNewtonBound a L θ ≤ A * (2 : ℝ) ^ L * (θ⁻¹) ^ L := by
  have hi := (one_le_inv₀ hθ).mpr hθ1
  unfold inverseNewtonBound
  rw [abs_of_nonneg (inv_nonneg.mpr hθ.le), mul_right_comm]
  apply sum_le_binomial_mass (L+1) L le_rfl (by positivity)
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha j hj') (pow_le_pow_right₀ hi hj')
    (by positivity) hA) (Nat.cast_nonneg _)

noncomputable def jumpEnvelope (L : ℕ) (θ K : ℝ) (n : ℕ) : ℝ :=
  K * θ⁻¹ * ∑ j ∈ range L, (θ⁻¹) ^ j * (n.choose j : ℝ)

theorem jumpEnvelope_nonneg (L : ℕ) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (n : ℕ) : 0 ≤ jumpEnvelope L θ K n := by
  apply mul_nonneg (mul_nonneg hK (inv_nonneg.mpr hθ))
  exact sum_nonneg (fun j _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hθ) j) (Nat.cast_nonneg _))

theorem jumpEnvelope_mono (L : ℕ) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    {m n : ℕ} (hmn : m ≤ n) : jumpEnvelope L θ K m ≤ jumpEnvelope L θ K n := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (inv_nonneg.mpr hθ))
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hθ) j)
  exact_mod_cast Nat.choose_le_choose j hmn

theorem inverseNewton_succ_sub (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) :
    inverseNewton a (L + 1) θ (n + 1) - inverseNewton a (L + 1) θ n =
      θ⁻¹ * ∑ j ∈ range (L + 1), a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ) := by
  unfold inverseNewton
  rw [newtonValue_succ_sub]
  unfold newtonValue
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [pow_succ]
  ring

theorem inverseNewtonBound_boundary_le (a : ℕ → ℝ) (L : ℕ) {θ A : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A)
    (ha : ∀ j, j ≤ L + 1 → |a j| ≤ A) :
    inverseNewtonBound a (L + 1) θ ≤ jumpEnvelope (L + 1) θ (2 * A) (L + 1) := by
  let F := ∑ j ∈ range (L+1), (θ⁻¹)^j * ((L+1).choose j : ℝ)
  have hi := (one_le_inv₀ hθ).mpr hθ1
  have hj : (θ⁻¹)^L ≤ F := by
    have hc : (1:ℝ) ≤ (L+1).choose L := by exact_mod_cast Nat.choose_pos (Nat.le_succ L)
    exact (le_mul_of_one_le_right (by positivity) hc).trans (Finset.single_le_sum
      (f:=fun j => (θ⁻¹)^j * ((L+1).choose j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range_succ_iff.mpr le_rfl))
  have hF : 0 ≤ F := (pow_nonneg (inv_nonneg.mpr hθ.le) L).trans hj
  refine (inverseNewtonBound_le_sum a (L+1) hθ.le ha).trans ?_
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
  change A*(F+(θ⁻¹)^L*θ⁻¹) ≤ 2*A*θ⁻¹*F
  calc
    _ ≤ A*(F*θ⁻¹+F*θ⁻¹) := by gcongr; exact le_mul_of_one_le_right hF hi
    _ = _ := by ring

theorem abs_clippedInverseNewton_succ_sub_le (a : ℕ → ℝ) (L : ℕ) {θ A : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A)
    (ha : ∀ j, j ≤ L + 1 → |a j| ≤ A) (n : ℕ) :
    |clippedInverseNewton a (L + 1) θ (n + 1) -
        clippedInverseNewton a (L + 1) θ n| ≤
      jumpEnvelope (L + 1) θ (2 * A) n := by
  have hi0 : 0 ≤ θ⁻¹ := inv_nonneg.mpr hθ.le
  by_cases hn : n + 1 ≤ L + 1
  · rw [clippedInverseNewton, if_pos hn, clippedInverseNewton,
      if_pos (show n ≤ L + 1 by omega), inverseNewton_succ_sub,
      abs_mul, abs_of_nonneg hi0]
    have hs :
        |∑ j ∈ range (L + 1), a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ)| ≤
          A * ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) := by
      calc
        _ ≤ ∑ j ∈ range (L + 1),
            |a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range (L + 1),
            A * ((θ⁻¹) ^ j * (n.choose j : ℝ)) := by
          apply sum_le_sum
          intro j hj
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hi0,
            abs_of_nonneg (Nat.cast_nonneg (n.choose j) : (0 : ℝ) ≤ _)]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (ha (j + 1) (by
            have := Finset.mem_range.mp hj
            omega)) (mul_nonneg (pow_nonneg hi0 j) (Nat.cast_nonneg _))
        _ = _ := (mul_sum ..).symm
    have hsum : 0 ≤ ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) :=
      sum_nonneg (fun j _ =>
        mul_nonneg (pow_nonneg hi0 j) (Nat.cast_nonneg _))
    have hprod : 0 ≤ A * θ⁻¹ *
        ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) :=
      mul_nonneg (mul_nonneg hA hi0) hsum
    unfold jumpEnvelope
    exact (mul_le_mul_of_nonneg_left hs hi0).trans (by nlinarith)
  · by_cases hnL : n = L + 1
    · subst n
      rw [clippedInverseNewton_eq_zero a (L + 1) θ (by omega), zero_sub, abs_neg]
      exact (abs_clippedInverseNewton_le a (L + 1) θ (L + 1)).trans
        (inverseNewtonBound_boundary_le a L hθ hθ1 hA ha)
    · have hL : L + 1 < n := by omega
      rw [clippedInverseNewton_eq_zero a (L + 1) θ (by omega),
        clippedInverseNewton_eq_zero a (L + 1) θ hL, sub_self, abs_zero]
      exact jumpEnvelope_nonneg (L + 1) hθ.le (mul_nonneg (by norm_num) hA) n

end Newton

section SourceVariance

variable {α : Type u} [DecidableEq α]

noncomputable def bernoulliVariance (T : Finset α) (θ : ℝ)
    (f : Finset α → ℝ) : ℝ :=
  bernoulliMean T θ (fun S => (f S) ^ 2) - (bernoulliMean T θ f) ^ 2

theorem bernoulliMean_sub (T : Finset α) (θ : ℝ) (f g : Finset α → ℝ) :
    bernoulliMean T θ (fun S => f S - g S) =
      bernoulliMean T θ f - bernoulliMean T θ g := by
  simp only [bernoulliMean, mul_sub, Finset.sum_sub_distrib]

theorem abs_bernoulliMean_sub_le (T : Finset α) {θ K : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (f g : Finset α → ℝ)
    (hfg : ∀ S, S ⊆ T → |f S - g S| ≤ K) :
    |bernoulliMean T θ f - bernoulliMean T θ g| ≤ K := by
  apply abs_le.mpr
  constructor
  · have h := bernoulliMean_mono T hθ hθ1
      (f := fun _ => -K) (g := fun S => f S - g S)
      (fun S hS => (abs_le.mp (hfg S hS)).1)
    simpa only [bernoulliMean_const, bernoulliMean_sub] using h
  · have h := bernoulliMean_mono T hθ hθ1
      (f := fun S => f S - g S) (g := fun _ => K)
      (fun S hS => (abs_le.mp (hfg S hS)).2)
    simpa only [bernoulliMean_const, bernoulliMean_sub] using h

theorem bernoulliMean_insert {T : Finset α} {t : α} (ht : t ∉ T)
    (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean (insert t T) θ f =
      (1 - θ) * bernoulliMean T θ f +
        θ * bernoulliMean T θ (fun S => f (insert t S)) := by
  unfold bernoulliMean
  rw [Finset.sum_powerset_insert ht]
  simp only [mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro S hS
    have htS : t ∉ S := fun h => ht (Finset.mem_powerset.mp hS h)
    have htD : t ∉ T \ S := fun h => ht (Finset.mem_sdiff.mp h).1
    rw [bernoulliWeight, Finset.insert_sdiff_of_notMem T htS,
      Finset.card_insert_of_notMem htD, pow_succ]
    unfold bernoulliWeight
    ring
  · apply sum_congr rfl
    intro S hS
    have htS : t ∉ S := fun h => ht (Finset.mem_powerset.mp hS h)
    have hD : insert t T \ insert t S = T \ S := by
      ext x
      by_cases hx : x = t
      · subst x
        simp [ht]
      · simp [hx]
    rw [bernoulliWeight, hD, Finset.card_insert_of_notMem htS, pow_succ]
    unfold bernoulliWeight
    ring

theorem bernoulliVariance_insert {T : Finset α} {t : α} (ht : t ∉ T)
    (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliVariance (insert t T) θ f =
      (1 - θ) * bernoulliVariance T θ f +
      θ * bernoulliVariance T θ (fun S => f (insert t S)) +
      θ * (1 - θ) *
        (bernoulliMean T θ (fun S => f (insert t S)) - bernoulliMean T θ f) ^ 2 := by
  unfold bernoulliVariance
  rw [bernoulliMean_insert ht, bernoulliMean_insert ht]
  ring

theorem bernoulliVariance_le_card_mul (T : Finset α) {θ K : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (f : Finset α → ℝ)
    (hjump : ∀ t ∈ T, ∀ S : Finset α, S ⊆ T → t ∉ S →
      |f (insert t S) - f S| ≤ K) :
    bernoulliVariance T θ f ≤ (T.card : ℝ) * θ * (1 - θ) * K ^ 2 := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
      simp [bernoulliVariance, bernoulliMean, bernoulliWeight]
  | @insert t T ht ih =>
      have h0 := ih f (by
        intro q hq S hS hqS
        exact hjump q (Finset.mem_insert_of_mem hq) S
          (hS.trans (Finset.subset_insert t T)) hqS)
      have h1 := ih (fun S => f (insert t S)) (by
        intro q hq S hS hqS
        have hqt : q ≠ t := fun h => ht (h ▸ hq)
        have hqSt : q ∉ insert t S := by simp [hqt, hqS]
        have h := hjump q (Finset.mem_insert_of_mem hq) (insert t S)
          (Finset.insert_subset_insert t hS) hqSt
        simpa only [Finset.insert_comm] using h)
      have hmean := abs_bernoulliMean_sub_le T hθ hθ1
        (fun S => f (insert t S)) f (by
          intro S hS
          exact hjump t (Finset.mem_insert_self t T) S
            (hS.trans (Finset.subset_insert t T)) (fun h => ht (hS h)))
      have hs := pow_le_pow_left₀ (abs_nonneg _) hmean 2
      rw [sq_abs] at hs
      rw [bernoulliVariance_insert ht]
      refine (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left h1 hθ))
        (mul_le_mul_of_nonneg_left hs (mul_nonneg hθ (sub_nonneg.mpr hθ1)))).trans_eq ?_
      rw [Finset.card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
      ring

theorem abs_delete_sub_le_sum (A E : Finset α) (f : Finset α → ℝ)
    (K : α → ℝ)
    (hjump : ∀ t ∈ A, ∀ B : Finset α, B ⊆ A → t ∉ B →
      |f (insert t B) - f B| ≤ K t)
    (hEA : E ⊆ A) :
    |f (A \ E) - f A| ≤ ∑ t ∈ E, K t := by
  revert hEA
  induction E using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert t E ht ih =>
      intro hEA
      have htA : t ∈ A := hEA (Finset.mem_insert_self _ _)
      have hEA' : E ⊆ A := fun x hx => hEA (Finset.mem_insert_of_mem hx)
      have hset : insert t (A \ insert t E) = A \ E := by
        ext x
        by_cases hx : x = t
        · subst x
          simp [htA, ht]
        · simp [hx]
      have hstep := hjump t htA (A \ insert t E) Finset.sdiff_subset (by simp)
      rw [hset] at hstep
      calc
        |f (A \ insert t E) - f A| ≤
            |f (A \ insert t E) - f (A \ E)| + |f (A \ E) - f A| :=
          abs_sub_le _ _ _
        _ ≤ K t + ∑ s ∈ E, K s :=
          add_le_add (by simpa only [abs_sub_comm] using hstep) (ih hEA')
        _ = ∑ s ∈ insert t E, K s := by rw [Finset.sum_insert ht]

end SourceVariance

section ForcedFree

variable {G : Type v} [AddCommGroup G] [DecidableEq G]

theorem representationCount_insert_source (A S : Finset G) (t x : G)
    (ht : t ∉ S) :
    representationCount A (insert t S) x =
      if x - t ∈ A then representationCount A S x + 1 else representationCount A S x := by
  by_cases hx : x - t ∈ A <;>
    simp [representationCount, Finset.filter_insert, hx, ht]

theorem fullScore_comm [Fintype G] (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (A S : Finset G) : fullScore a L θ A S = fullScore a L θ S A := by
  unfold fullScore
  apply sum_congr rfl
  intro x _
  rw [RichStarGeometry.representationCount_comm]

theorem abs_fullScore_insert_source_sub_le [Fintype G] (a : ℕ → ℝ) (L : ℕ)
    (θ : ℝ) (A S : Finset G) (t : G) (ht : t ∉ S) :
    |fullScore a L θ A (insert t S) - fullScore a L θ A S| ≤
      (A.card : ℝ) * (2 * inverseNewtonBound a L θ) := by
  classical
  unfold fullScore
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x : G, (clippedInverseNewton a L θ (representationCount A (insert t S) x) -
        clippedInverseNewton a L θ (representationCount A S x))|
        ≤ ∑ x : G, |clippedInverseNewton a L θ (representationCount A (insert t S) x) -
            clippedInverseNewton a L θ (representationCount A S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : G, if x - t ∈ A then 2 * inverseNewtonBound a L θ else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x - t ∈ A
      · rw [if_pos hx]
        exact abs_clippedInverseNewton_sub_le a L θ _ _
      · rw [representationCount_insert_source A S t x ht, if_neg hx,
          sub_self, abs_zero, if_neg hx]
    _ = (A.card : ℝ) * (2 * inverseNewtonBound a L θ) := by
      rw [← Finset.sum_filter]
      simp [card_targets_for_source]

theorem abs_fullScore_insert_input_sub_le [Fintype G] (a : ℕ → ℝ) (L : ℕ)
    (θ : ℝ) (A S : Finset G) (u : G) (hu : u ∉ A) :
    |fullScore a L θ (insert u A) S - fullScore a L θ A S| ≤
      (S.card : ℝ) * (2 * inverseNewtonBound a L θ) := by
  rw [fullScore_comm a L θ (insert u A) S, fullScore_comm a L θ A S]
  exact abs_fullScore_insert_source_sub_le a L θ S A u hu

theorem fullScore_variance_le [Fintype G] (a : ℕ → ℝ) (L : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (A T : Finset G) :
    bernoulliVariance T θ (fullScore a L θ A) ≤
      (T.card : ℝ) * θ * (1 - θ) *
        ((A.card : ℝ) * (2 * inverseNewtonBound a L θ)) ^ 2 := by
  apply bernoulliVariance_le_card_mul T hθ hθ1
  intro t _ S _ htS
  exact abs_fullScore_insert_source_sub_le a L θ A S t htS

theorem abs_fullScore_delete_sub_le [Fintype G] (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (A E S : Finset G) (hEA : E ⊆ A) :
    |fullScore a L θ (A \ E) S - fullScore a L θ A S| ≤
      (E.card : ℝ) * (S.card : ℝ) * (2 * inverseNewtonBound a L θ) := by
  have h := abs_delete_sub_le_sum A E (fun B => fullScore a L θ B S)
    (fun _ => (S.card : ℝ) * (2 * inverseNewtonBound a L θ))
    (fun t _ B _ htB => abs_fullScore_insert_input_sub_le a L θ B S t htB) hEA
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using h

end ForcedFree

end Green39Submission.ProtectedScores

end

end

end
section
namespace G39Certificate
open Filter Topology Green39BudgetPowers G39Sparse
noncomputable section

def codeCap (k : ℕ) := ⌊(k : ℝ)^(1/16 : ℝ)⌋₊
def ordinaryCap (k : ℕ) := ⌊(k : ℝ)^(3/4 : ℝ)⌋₊
def badCap (d k : ℕ) := (d*k*5)*(1+centers k*codeCap k)
def scalarCap (L k : ℕ) := amplitude L * ((theta L k)⁻¹)^L
def moment (L : ℕ) := ⌈2 / alpha L⌉₊ + 1
def rootConstant (d L : ℕ) : ℝ := 2 * (L+1 : ℕ) * (2:ℝ)^(L * moment L) * (d+L+1 : ℕ)
def rootThreshold (d L k : ℕ) : ℝ := rootConstant d L * k * (M L k : ℝ)^(L+1)

theorem sparse_product {L : ℕ} (hL : 2 ≤ L) : (L:ℝ)*epsilonSparse L < 1/8 := by
  have h := (gates hL).sparse_root_endpoint
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : (L:ℝ)*etaSparse L = 1/4 := by unfold etaSparse; field_simp
  linarith only [h,he]

theorem floor_order (e : ℝ) : orderBound e (fun k => (⌊(k:ℝ)^e⌋₊ : ℕ)) :=
  (power_order e).dom (.of_forall fun _ => ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩)

theorem cap_order (d L : ℕ) : orderBound (1-epsilonSparse L) (fun k => (cap d L k : ℝ)) :=
  ((power_order _).scale (2*d)).dom (.of_forall fun k => ⟨Nat.cast_nonneg _,cap_le d L k⟩)

theorem bad_order (d : ℕ) : orderBound (27/16) (fun k => (badCap d k : ℝ)) := by
  have hr := ((const_order 1).raise (show (0:ℝ) ≤ 5/8 + 1/16 by norm_num)).add
    ((floor_order (5/8)).mul (floor_order (1/16)))
  have h := (one_order.mul hr).scale (d * 5)
  convert h using 1
  · norm_num
  · funext k
    simp [badCap, centers, codeCap]
    ring

theorem scalar_order (L : ℕ) : orderBound (epsilonSparse L * L) (scalarCap L) :=
  ((inv_theta_order L).pow L).scale (amplitude L)

theorem root_order (d : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    orderBound (1 + alpha L * (L+1 : ℕ)) (rootThreshold d L) := by
  have h := (one_order.mul ((M_order hL).pow (L+1))).scale (rootConstant d L)
  change orderBound _ (fun k : ℕ => rootConstant d L * k * (M L k : ℝ)^(L+1))
  simpa only [mul_assoc] using h

theorem prefix_le {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    (∑ j ∈ Finset.range L, ((m-1).choose j : ℝ)) ≤ (L:ℝ)*(m:ℝ)^L := by
  calc
    _ ≤ ∑ _j ∈ Finset.range L, (m:ℝ)^L := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast (Nat.choose_le_pow (m-1) j).trans
        ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le))
    _ = _ := by simp

theorem mask_card_order (L : ℕ) :
    orderBound (2-delta L) (fun k => (maskAllowance L k : ℝ)) := floor_order _

structure DeterministicBudgets (d L k : ℕ) (β : ℝ) : Prop where
  excluded : (maskAllowance L k : ℝ) + (badCap d k : ℝ) + 5*(cap d L k : ℝ)^2 ≤ (k:ℝ)^2/4
  masked : scalarCap L k * ((maskAllowance L k : ℝ) + (badCap d k : ℝ)) ≤ β*(k:ℝ)^2/16
  score : (30*centers k : ℕ)*(cap d L k : ℝ)*(2*scalarCap L k) +
    (budget L k : ℝ)*((L:ℝ)*rootThreshold d L k) +
    2*scalarCap L k*(maskAllowance L k : ℝ) ≤ 3*β*(k:ℝ)^2/64

theorem eventually_deterministic (d : ℕ) {L : ℕ} {β : ℝ} (hL : 2 ≤ L) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop, DeterministicBudgets d L k β := by
  have g := gates hL
  have hl := sparse_product hL
  have hp : (0:ℝ) < alpha L := g.alpha_pos
  have hn := (mask_card_order L).small (b := 2) (by linarith [g.delta_gt_alpha]) (c := 1/16) (by norm_num)
  have hbad := (bad_order d).small (b := 2) (by norm_num) (c := 1/16) (by norm_num)
  have hforced := (((cap_order d L).pow 2).scale 5).small (b := 2)
    (by push_cast; linarith [g.sparse_thinning_pos]) (c := 1/16) (by norm_num)
  have hmask := ((scalar_order L).mul (mask_card_order L)).small (b := 2)
    (by linarith [g.sparse_mask]) (c := β/64) (by positivity)
  have hloop := ((scalar_order L).mul (bad_order d)).small (b := 2)
    (by linarith) (c := β/64) (by positivity)
  have hinit := ((((floor_order (5/8)).mul (cap_order d L)).mul (scalar_order L)).scale 60).small
    (b := 2) (by linarith [g.sparse_thinning_pos]) (c := β/128) (by positivity)
  have hfree := (((budget_order hL).mul (root_order d hL)).scale L).small (b := 2)
    (by unfold deletionPower; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg L) hp.le])
    (c := β/128) (by positivity)
  filter_upwards [hn,hbad,hforced,hmask,hloop,hinit,hfree] with k h1 h2 h3 h4 h5 h6 h7
  simp only [Real.rpow_two] at h1 h2 h3 h4 h5 h6 h7
  change 60 * ((centers k : ℝ) * (cap d L k : ℝ) * scalarCap L k) ≤ _ at h6
  constructor
  · linarith
  · linarith only [h4,h5,mul_nonneg hβ.le (sq_nonneg (k:ℝ))]
  · push_cast
    linarith

end
end G39Certificate

end

section
section

namespace Green39Submission

namespace WeightedCleanup

open scoped BigOperators FinsetFamily

universe u v

open SourceProbability

section WeightedContainment

variable {α : Type u} {ι : Type v} [DecidableEq α]

theorem weightedOverlap_eq_sum (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (θ : ℝ) :
    weightedOverlap I support weight θ =
      ∑ i ∈ I, ∑ j ∈ I,
        if Disjoint (support i) (support j) then 0 else
          weight i * weight j * θ ^ (support i ∪ support j).card := by
  classical
  unfold weightedOverlap localOverlap
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Disjoint (support i) (support j) <;> simp [h, mul_assoc]

end WeightedContainment

end WeightedCleanup

end Green39Submission

end

section

namespace Green39Submission

namespace SourceCanonicalMask

open scoped BigOperators Pointwise

open DescriptorPrior CanonicalMask

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem mem_forcedSources {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SourceDescriptor G)
    (x t : G) : t ∈ forcedSources d x ↔ t ∈ d.2.2.2 ∧ x - t ∈ sourceForcedSet d := by
  simp [forcedSources]

theorem card_forcedSources {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SourceDescriptor G) (x : G) :
    (forcedSources d x).card = sourceForcedCount d x := rfl

theorem external_has_forced_count (d : SourceDescriptor G)
    (x : G) (hx : x ∈ externalTargets d) : 0 < sourceForcedCount d x := by
  classical
  obtain ⟨t, ht, q, hq, hD, hnot⟩ := (Finset.mem_filter.mp hx).2
  rw [← card_forcedSources]
  exact Finset.card_pos.mpr ⟨t, ht⟩

theorem label_markers_subset (d : SourceDescriptor G)
    (L : ℕ) (i : G × Finset G) (hi : i ∈ nonconstantLabels d L) :
    i.2.image (fun u => i.1 - u) ⊆ d.2.2.2 := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
  have hrow := ((mem_nonconstantLabels d L i).mp hi).2.1 hu
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hrow).1 with ⟨s, hs, hsu⟩
  rw [← hsu]
  simpa using hs

theorem abs_signedWeight_le (a : ℕ → ℝ) (θ : ℝ)
    (d : SourceDescriptor G) (Y : Finset G)
    (i : G × Finset G) :
    |signedWeight a θ d Y i| ≤
      |ProtectedScores.shiftedCoeff a θ (sourceForcedCount d i.1) i.2.card| := by
  classical
  unfold signedWeight
  split_ifs
  · simp
  · by_cases hw : 0 ≤ ProtectedScores.shiftedCoeff a θ (sourceForcedCount d i.1) i.2.card
    · rw [min_eq_right hw, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left (le_of_not_ge hw)]
  · exact le_rfl

theorem positiveWeight_le_abs_shiftedCoeff (a : ℕ → ℝ) (θ : ℝ)
    (d : SourceDescriptor G) (Y : Finset G)
    (i : G × Finset G) :
    positiveWeight a θ d Y i ≤
      |ProtectedScores.shiftedCoeff a θ (sourceForcedCount d i.1) i.2.card| := by
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (abs_signedWeight_le a θ d Y i)

theorem negativeWeight_le_abs_shiftedCoeff (a : ℕ → ℝ) (θ : ℝ)
    (d : SourceDescriptor G) (Y : Finset G)
    (i : G × Finset G) :
    negativeWeight a θ d Y i ≤
      |ProtectedScores.shiftedCoeff a θ (sourceForcedCount d i.1) i.2.card| := by
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (abs_signedWeight_le a θ d Y i)

end SourceCanonicalMask

end Green39Submission

end

end

section
namespace G39Certificate
open Filter Topology Green39BudgetPowers G39Sparse
noncomputable section

theorem variance_small (d : ℕ) {L : ℕ} {β : ℝ} (hL : 2 ≤ L) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop,
      (d:ℝ)*k*theta L k * ((k:ℝ)*(2*scalarCap L k))^2 ≤ (1/10)* (β*(k:ℝ)^2/256)^2 := by
  have h := (((one_order.scale d).mul (power_order (-epsilonSparse L))).mul
    ((one_order.mul ((scalar_order L).scale 2)).pow 2)).small (b := 4)
    (by push_cast; linarith [(gates hL).sparse_variance]) (c := (1/10)*(β/256)^2) (by positivity)
  filter_upwards [h] with k hk
  change (d:ℝ)*k*theta L k * ((k:ℝ)*(2*scalarCap L k))^2 ≤ (1/10)*(β/256)^2*(k:ℝ)^(4:ℝ) at hk
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hk
  linarith only [hk]

theorem external_small (d : ℕ) {L : ℕ} {β R : ℝ} (hL : 2 ≤ L) (hβ : 0 < β) (hR : 0 < R) :
    ∀ᶠ k : ℕ in atTop, 5*((d:ℝ)*k)^2 * theta L k *
      (∑ j ∈ Finset.range L, ((M L k-1).choose j : ℝ)) ≤
      (1/10)*(β*(k:ℝ)^2/(16*R)) := by
  have h := (((one_order.scale d).pow 2).scale 5).mul (power_order (-epsilonSparse L))
  have hv := (h.mul (((M_order hL).pow L).scale L)).small (b := 2)
    (by unfold epsilonSparse; push_cast; nlinarith [(gates hL).alpha_pos,
      mul_nonneg (Nat.cast_nonneg L) (gates hL).alpha_pos.le])
    (c := (1/10)*(β/(16*R))) (by positivity)
  filter_upwards [hv,eventually_ge_atTop 1] with k hk hk1
  rw [Real.rpow_two] at hk
  have hp := prefix_le (show 1 ≤ M L k by exact_mod_cast M_one hL hk1) L
  refine (mul_le_mul_of_nonneg_left hp (by unfold theta; positivity)).trans ?_
  change 5*((d:ℝ)*k)^2 * theta L k * (L*(M L k:ℝ)^L) ≤ (1/10)*(β/(16*R))*(k:ℝ)^2 at hk
  exact hk.trans_eq (by ring)

theorem size_small {d L : ℕ} (hd : 0 < d) (hL : 2 ≤ L) :
    ∀ᶠ k : ℕ in atTop, (((d*k:ℕ):ℝ)*theta L k)^(-1/2:ℝ) ≤ 1/10 := by
  have h := (natPower_top (show 0 < 1-epsilonSparse L by
    linarith [(gates hL).epsilon_order,(gates hL).rich_thinning])).const_mul_atTop (by exact_mod_cast hd : (0:ℝ)<d)
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp h
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<1/10),eventually_ge_atTop 1] with k hk hk1
  change ((d:ℝ)*sourceScale L k)^(-(1/2):ℝ) ≤ _ at hk
  simpa only [sourceScale_eq hk1,Nat.cast_mul,mul_assoc,neg_div] using hk

end
end G39Certificate

end

section
open Finset (mem_filter mem_sdiff range sum_congr sum_filter sum_le_sum sum_nonneg)
section
section

namespace Green39Submission.MaskedScoreDeletion

open scoped BigOperators Pointwise

open ProtectedScores

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def restrictedScore (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (A S X : Finset G) : ℝ :=
  ∑ x ∈ Finset.univ \ X, clippedInverseNewton a L θ (representationCount A S x)

noncomputable def restrictedInputInfluence (L : ℕ) (θ K : ℝ)
    (A S X : Finset G) (u : G) : ℝ :=
  ∑ t ∈ S.filter (fun t => u + t ∉ X),
    jumpEnvelope L θ K (representationCount A S (u + t) - 1)

theorem fullScore_eq_restricted_add_mask (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (A S X : Finset G) :
    fullScore a L θ A S = restrictedScore a L θ A S X +
      ∑ x ∈ X, clippedInverseNewton a L θ (representationCount A S x) := by
  exact (Finset.sum_sdiff (Finset.subset_univ X)).symm

theorem mask_score_difference_le {G : Type*} [AddCommGroup G] [DecidableEq G] (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (A B S X : Finset G) :
    |(∑ x ∈ X, clippedInverseNewton a L θ (representationCount B S x)) -
        ∑ x ∈ X, clippedInverseNewton a L θ (representationCount A S x)| ≤
      2 * inverseNewtonBound a L θ * (X.card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [mul_comm] using X.sum_le_card_nsmul _ _ fun x _ => abs_clippedInverseNewton_sub_le a L θ
    (representationCount B S x) (representationCount A S x)

theorem abs_restrictedScore_insert_le_influence (a : ℕ → ℝ) (L : ℕ)
    (hL : 1 ≤ L) {θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ j, j ≤ L → |a j| ≤ C)
    (A B S X : Finset G) (u : G) (hBA : B ⊆ A) (huA : u ∈ A) (huB : u ∉ B) :
    |restrictedScore a L θ (insert u B) S X - restrictedScore a L θ B S X| ≤
      restrictedInputInfluence L θ (2 * C) A S X u := by
  classical
  have hrepr (x : G) : representationCount (insert u B) S x =
      if x - u ∈ S then representationCount B S x + 1 else representationCount B S x := by
    rw [RichStarGeometry.representationCount_comm (insert u B) S,
      representationCount_insert_source S B u x huB,
      RichStarGeometry.representationCount_comm S B]
  have hscalar (n : ℕ) :
      |clippedInverseNewton a L θ (n + 1) - clippedInverseNewton a L θ n| ≤
        jumpEnvelope L θ (2 * C) n := by
    have h := abs_clippedInverseNewton_succ_sub_le a (L - 1) hθ hθ1 hC
      (fun j hj => ha j (by omega)) n
    simpa only [Nat.sub_add_cancel hL] using h
  have hK : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
  unfold restrictedScore
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ Finset.univ \ X,
        |clippedInverseNewton a L θ (representationCount (insert u B) S x) -
          clippedInverseNewton a L θ (representationCount B S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.univ \ X, if x - u ∈ S then
        jumpEnvelope L θ (2 * C) (representationCount A S x - 1) else 0 := by
      apply sum_le_sum
      intro x _
      rw [hrepr]
      by_cases hx : x - u ∈ S
      · rw [if_pos hx, if_pos hx]
        have hcount : representationCount B S x + 1 ≤ representationCount A S x := by
          have h := representationCount_mono
            (Finset.insert_subset_iff.mpr ⟨huA, hBA⟩) (Finset.Subset.refl S) x
          rw [hrepr, if_pos hx] at h
          exact h
        exact (hscalar _).trans
          (jumpEnvelope_mono L hθ.le hK (by omega))
      · rw [if_neg hx, if_neg hx, sub_self, abs_zero]
    _ = restrictedInputInfluence L θ (2 * C) A S X u := by
      unfold restrictedInputInfluence
      rw [← sum_filter]
      refine Finset.sum_bij (fun x _ => x - u) ?_ ?_ ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxX, hxuS⟩
        apply mem_filter.mpr
        refine ⟨hxuS, ?_⟩
        have hcancel : u + (x - u) = x := by abel
        rw [hcancel]
        exact (mem_sdiff.mp hxX).2
      · intro x _ y _ hxy
        exact sub_left_inj.mp hxy
      · intro t ht
        rcases mem_filter.mp ht with ⟨htS, hutX⟩
        refine ⟨u + t, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_sdiff.mpr ⟨Finset.mem_univ _, hutX⟩
        · simpa only [add_sub_cancel_left] using htS
        · exact add_sub_cancel_left u t
      · intro x _
        have hx : u + (x - u) = x := by abel
        rw [hx]

theorem abs_restrictedScore_delete_le_influence (a : ℕ → ℝ) (L : ℕ)
    (hL : 1 ≤ L) {θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ j, j ≤ L → |a j| ≤ C)
    (A E S X : Finset G) (hEA : E ⊆ A) :
    |restrictedScore a L θ (A \ E) S X - restrictedScore a L θ A S X| ≤
      ∑ u ∈ E, restrictedInputInfluence L θ (2 * C) A S X u := by
  exact abs_delete_sub_le_sum A E (fun B => restrictedScore a L θ B S X)
    (restrictedInputInfluence L θ (2 * C) A S X)
    (fun u hu B hBA huB =>
      abs_restrictedScore_insert_le_influence a L hL hθ hθ1 hC ha A B S X u hBA hu huB)
    hEA

theorem abs_fullScore_delete_le_restrictedInfluence (a : ℕ → ℝ) (L : ℕ)
    (hL : 1 ≤ L) {θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ j, j ≤ L → |a j| ≤ C)
    (A E S X : Finset G) (hEA : E ⊆ A) :
    |fullScore a L θ (A \ E) S - fullScore a L θ A S| ≤
      (∑ u ∈ E, restrictedInputInfluence L θ (2 * C) A S X u) +
        2 * inverseNewtonBound a L θ * (X.card : ℝ) := by
  rw [fullScore_eq_restricted_add_mask a L θ (A \ E) S X, fullScore_eq_restricted_add_mask a L θ A S X,
    add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add
    (abs_restrictedScore_delete_le_influence a L hL hθ hθ1 hC ha A E S X hEA)
    (mask_score_difference_le a L θ A (A \ E) S X))

theorem fullScore_delete_upper_of_restricted_bounds (a : ℕ → ℝ) (L : ℕ)
    (hL : 1 ≤ L) {θ C K : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : ∀ j, j ≤ L → |a j| ≤ C)
    (A E S X : Finset G) (b : ℕ) (hEA : E ⊆ A) (hEb : E.card ≤ b)
    (hinf : ∀ u ∈ E, restrictedInputInfluence L θ (2 * C) A S X u ≤ K) :
    fullScore a L θ (A \ E) S ≤ fullScore a L θ A S +
      (b : ℝ) * K + 2 * inverseNewtonBound a L θ * (X.card : ℝ) := by
  have h := (le_abs_self (fullScore a L θ (A \ E) S - fullScore a L θ A S)).trans
    (abs_fullScore_delete_le_restrictedInfluence a L hL hθ hθ1 hC ha A E S X hEA)
  have hsum : (∑ u ∈ E, restrictedInputInfluence L θ (2 * C) A S X u) ≤ (b : ℝ) * K := by
    calc
      _ ≤ ∑ _u ∈ E, K := sum_le_sum hinf
      _ = (E.card : ℝ) * K := by simp
      _ ≤ (b : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hEb) hK
  linarith

end Green39Submission.MaskedScoreDeletion

end

section

namespace Green39Submission.ScoreInfluence

open scoped BigOperators Pointwise Classical

open ProtectedScores SourceProbability RootedDerivativeBounds

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def scoreRows (A T X : Finset G) (u t : G) : Finset G :=
  if u + t ∈ X then ∅ else T.filter (fun q => u + t - q ∈ A)

theorem scoreRows_card_le (A T X : Finset G) (u : G) (M : ℕ)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M) (t : G) :
    (scoreRows A T X u t).card ≤ M := by
  by_cases hx : u + t ∈ X
  · simp [scoreRows, hx]
  · simpa only [scoreRows, if_neg hx, representationCount] using hM (u + t) hx

theorem scoreRows_geometry (A T X : Finset G) (u t q : G)
    (hq : q ∈ scoreRows A T X u t) : u + t - q ∈ A := by
  by_cases hx : u + t ∈ X
  · simp [scoreRows, hx] at hq
  · exact (mem_filter.mp (show q ∈ T.filter (fun q => u+t-q ∈ A) by simpa [scoreRows,hx] using hq)).2

theorem scoreRows_inter (A T X S : Finset G) (u t : G) (hST : S ⊆ T)
    (hx : u + t ∉ X) :
    scoreRows A T X u t ∩ S = S.filter (fun q => u + t - q ∈ A) := by
  ext q
  simp only [scoreRows, if_neg hx, Finset.mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hST h.1,h.2⟩,h.1⟩⟩

theorem selected_rootedStars_eq (E S : Finset G) (W : G → Finset G) (d : ℕ)
    (hSE : S ⊆ E) :
    (rootedStars E W d).filter (fun i => i.2 ⊆ S) = rootedStars S W d := by
  ext i
  simp only [mem_filter, mem_rootedStars]
  constructor
  · rintro ⟨⟨_htE, hQWE, hcard, htQ⟩, hQS⟩
    exact ⟨hQS htQ, Finset.subset_inter (hQWE.trans Finset.inter_subset_left) hQS,
      hcard, htQ⟩
  · rintro ⟨htS, hQWS, hcard, htQ⟩
    exact ⟨⟨hSE htS, Finset.subset_inter (hQWS.trans Finset.inter_subset_left)
      ((hQWS.trans Finset.inter_subset_right).trans hSE), hcard, htQ⟩,
      hQWS.trans Finset.inter_subset_right⟩

theorem card_score_rootedStars (A T X S : Finset G) (u : G) (j : ℕ)
    (hST : S ⊆ T) (hu : u ∈ A) :
    (rootedStars S (scoreRows A T X u) (j + 1)).card =
      ∑ t ∈ S.filter (fun t => u + t ∉ X),
        (representationCount A S (u + t) - 1).choose j := by
  have hroot : (rootedStars S (scoreRows A T X u) (j + 1)).card =
      ∑ t ∈ S, (((scoreRows A T X u t ∩ S).powersetCard (j + 1)).filter
        (fun Q => {t} ⊆ Q)).card := by
    have heq : rootedStars S (scoreRows A T X u) (j + 1) =
        RichStar.labelledRows S (fun t =>
          ((scoreRows A T X u t ∩ S).powersetCard (j + 1)).filter
            (fun Q => {t} ⊆ Q)) := by
      ext ⟨t, Q⟩
      simp only [mem_rootedStars, RichStar.mem_labelledRows, mem_filter,
        Finset.mem_powersetCard, Finset.singleton_subset_iff]
      tauto
    rw [heq, RichStar.card_labelledRows]
  rw [hroot, sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases hx : u + t ∈ X
  · simp [scoreRows, hx]
  · rw [if_pos hx]
    have htrow : {t} ⊆ scoreRows A T X u t ∩ S := by
      apply Finset.singleton_subset_iff.mpr
      rw [scoreRows_inter A T X S u t hST hx]
      exact mem_filter.mpr ⟨ht, by simpa only [add_sub_cancel_right] using hu⟩
    rw [Finset.card_filter_powersetCard_subset {t}
      (scoreRows A T X u t ∩ S) (j + 1) htrow (by simp)]
    rw [scoreRows_inter A T X S u t hST hx]
    simp only [Finset.card_singleton, Nat.add_sub_cancel]
    rfl

noncomputable def scoreDegree (E A T X : Finset G) (u : G) (d : ℕ)
    (θ K : ℝ) (S : Finset G) : ℝ :=
  containmentSum (rootedStars E (scoreRows A T X u) d)
    (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) S

theorem scoreDegree_eq_sum (E A T X S : Finset G) (u : G) (j : ℕ)
    (θ K : ℝ) (hSE : S ⊆ E) (hST : S ⊆ T) (hu : u ∈ A) :
    scoreDegree E A T X u (j + 1) θ K S =
      ∑ t ∈ S.filter (fun t => u + t ∉ X),
        K * (θ⁻¹) ^ (j + 1) *
          ((representationCount A S (u + t) - 1).choose j : ℝ) := by
  unfold scoreDegree
  rw [RichStar.containmentSum_const_eq_card, selected_rootedStars_eq E S _ _ hSE,
    card_score_rootedStars A T X S u j hST hu, Nat.cast_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype G]

theorem restrictedInputInfluence_mono_input {G : Type*} [AddCommGroup G] [DecidableEq G] (A B S X : Finset G) (u : G) (L : ℕ)
    {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hBA : B ⊆ A) :
    MaskedScoreDeletion.restrictedInputInfluence L θ K B S X u ≤
      MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u := by
  apply sum_le_sum
  intro t _
  exact jumpEnvelope_mono L hθ hK
    (Nat.sub_le_sub_right (representationCount_mono hBA (Finset.Subset.refl S) (u + t)) 1)

theorem restrictedInputInfluence_eq_sum_degrees {G : Type*} [AddCommGroup G] [DecidableEq G]
    (E A T X S : Finset G) (u : G) (L : ℕ) (θ K : ℝ)
    (hSE : S ⊆ E) (hST : S ⊆ T) (hu : u ∈ A) :
    MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u =
      ∑ j ∈ range L, scoreDegree E A T X u (j + 1) θ K S := by
  simp_rw [scoreDegree_eq_sum E A T X S u _ θ K hSE hST hu]
  rw [Finset.sum_comm]
  unfold MaskedScoreDeletion.restrictedInputInfluence
  apply sum_congr rfl
  intro t _
  unfold jumpEnvelope
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem scoreDegree_derivative_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A T D X : Finset G} {M d Q J nRoots : ℕ} {θ K : ℝ}
    (hT : T.card ≤ nRoots)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun t => t - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hθ : 0 < θ) (hK : 0 ≤ K) (u : G) (B : Finset G) :
    RawMoments.sourceDerivative
        (rootedStars (RichStar.eligibleSources T D u) (scoreRows A T X u) d)
        (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) θ B ≤
      K * rootedDerivativeBound nRoots Q J M d θ B.card := by
  have hc : (RichStar.eligibleSources T D u).card ≤ nRoots :=
    (Finset.card_le_card (RichStar.eligibleSources_subset T D u)).trans hT
  exact (sourceDerivative_scaled_subfamily_le_profile (Finset.Subset.refl _)
    (fun t _ => scoreRows_card_le A T X u M hM t)
    (fun t _ q hq => scoreRows_geometry A T X u t q hq)
    (RichStar.eligible_root_overlap_cap hQ u) hJ B hK hθ).trans
    (mul_le_mul_of_nonneg_left
      (RichStar.rootedDerivativeBound_mono_roots hc Q J M d B.card hθ.le) hK)

theorem free_scoreDegree_tail {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A E0 T D X : Finset G} {M d Q J nRoots z : ℕ} {θ K t : ℝ}
    (hT : T.card ≤ nRoots)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun s => s - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (ht : 0 < t) (hz : 1 ≤ z)
    {u : G} (hu : u ∈ A \ E0) :
    bernoulliMean T θ (fun S =>
      if u ∉ protectedInputs A E0 S D ∧
          t < scoreDegree (RichStar.eligibleSources T D u) A T X u d θ K S
        then 1 else 0) ≤
      ((∑ j ∈ range (d + 1), ((d * z).choose j : ℝ) *
        (K * rootedDerivativeBound nRoots Q J M d θ j)) / t) ^ z := by
  let V := RichStarGeometry.ordinarySources T D u
  let E := RichStar.eligibleSources T D u
  let Z := scoreDegree E A T X u d θ K
  have hVT : V ⊆ T := Finset.filter_subset _ _
  have hpoint : ∀ S, S ⊆ T →
      (if u ∉ protectedInputs A E0 S D ∧ t < Z S then (1 : ℝ) else 0) ≤
        (if Disjoint V S ∧ t < Z S then 1 else 0) := by
    intro S hST
    by_cases hbad : u ∉ protectedInputs A E0 S D ∧ t < Z S
    · have havoid : Disjoint V S :=
        (RichStar.free_input_iff_ordinary_absent hST (mem_sdiff.mp hu).1
          (mem_sdiff.mp hu).2).mp hbad.1
      simp only [if_pos hbad, if_pos (And.intro havoid hbad.2), le_refl]
    · rw [if_neg hbad]
      split_ifs <;> norm_num
  calc
    _ ≤ bernoulliMean T θ (fun S => if Disjoint V S ∧ t < Z S then 1 else 0) :=
      bernoulliMean_mono T hθ.le hθ1 hpoint
    _ ≤ bernoulliMean E θ (fun S => if t < Z S then 1 else 0) :=
      RichStar.source_joint_avoid_event_le hVT hθ.le hθ1 (fun S => t < Z S)
    _ ≤ _ := by
      apply RichStar.source_raw_moment_tail E
        (rootedStars E (scoreRows A T X u) d) (fun i => i.2)
        (fun _ => K * (θ⁻¹) ^ d) hθ.le hθ1 ht
        (fun _i hi => rooted_support_subset hi)
        (fun _i _hi => mul_nonneg hK (pow_nonneg (inv_nonneg.mpr hθ.le) d)) d z hz
        (fun _i hi => le_of_eq (mem_rootedStars.mp hi).2.2.1)
      · intro j
        exact mul_nonneg hK (RichStar.rootedDerivativeBound_nonneg _ _ _ _ _ _ hθ.le)
      · intro j hj
        rw [RichStar.rootedDerivativeBound_eq_zero_of_lt _ _ _ _ _ _ _ hj, mul_zero]
      · intro B
        exact scoreDegree_derivative_bound hT hM hQ hJ hθ hK u B

theorem free_restrictedInputInfluence_tail {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {A E0 T D X : Finset G} {L M Q J nRoots z : ℕ} {θ K : ℝ}
    (threshold : ℕ → ℝ)
    (hT : T.card ≤ nRoots)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun s => s - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 ≤ z)
    {u : G} (hu : u ∈ A \ E0) :
    bernoulliMean T θ (fun S =>
      if u ∉ protectedInputs A E0 S D ∧
          (∑ j ∈ range L, threshold (j + 1)) <
            MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u
        then 1 else 0) ≤
      ∑ j ∈ range L,
        ((∑ r ∈ range (j + 1 + 1), (((j + 1) * z).choose r : ℝ) *
          (K * rootedDerivativeBound nRoots Q J M (j + 1) θ r)) /
            threshold (j + 1)) ^ z := by
  let E := RichStar.eligibleSources T D u
  let degreeEvent (j : ℕ) (S : Finset G) :=
    u ∉ protectedInputs A E0 S D ∧
      threshold (j + 1) < scoreDegree E A T X u (j + 1) θ K S
  have hpoint : ∀ S, S ⊆ T →
      (if u ∉ protectedInputs A E0 S D ∧
          (∑ j ∈ range L, threshold (j + 1)) <
            MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u
        then (1 : ℝ) else 0) ≤
      ∑ j ∈ range L, if degreeEvent j S then 1 else 0 := by
    intro S hST
    by_cases hbad : u ∉ protectedInputs A E0 S D ∧
        (∑ j ∈ range L, threshold (j + 1)) <
          MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u
    · rw [if_pos hbad]
      have havoid := (RichStar.free_input_iff_ordinary_absent hST
        (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2).mp hbad.1
      have hSE : S ⊆ E := RichStar.source_subset_eligible_of_avoid hST havoid
      have hsum := hbad.2
      rw [restrictedInputInfluence_eq_sum_degrees E A T X S u L θ K
        hSE hST (mem_sdiff.mp hu).1] at hsum
      obtain ⟨j, hj, hhigh⟩ : ∃ j ∈ range L,
          threshold (j + 1) < scoreDegree E A T X u (j + 1) θ K S := by
        by_contra! h
        exact (not_le_of_gt hsum) (sum_le_sum h)
      have hjbad : degreeEvent j S := ⟨hbad.1, hhigh⟩
      simpa only [if_pos hjbad] using
        (Finset.single_le_sum (f := fun j => if degreeEvent j S then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hj)
    · rw [if_neg hbad]
      exact sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    _ ≤ bernoulliMean T θ
        (fun S => ∑ j ∈ range L, if degreeEvent j S then 1 else 0) :=
      bernoulliMean_mono T hθ.le hθ1 hpoint
    _ = ∑ j ∈ range L,
        bernoulliMean T θ (fun S => if degreeEvent j S then 1 else 0) :=
      bernoulliMean_sum _ _ _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      exact free_scoreDegree_tail hT hM hQ hJ hθ hθ1 hK (ht j hj) hz hu

noncomputable def influenceTailBudget (L M Q J nRoots z : ℕ) (θ K : ℝ)
    (threshold : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range L,
    ((∑ r ∈ range (j + 1 + 1), (((j + 1) * z).choose r : ℝ) *
      (K * rootedDerivativeBound nRoots Q J M (j + 1) θ r)) /
        threshold (j + 1)) ^ z

theorem influenceTailBudget_nonneg (L M Q J nRoots z : ℕ) {θ K : ℝ}
    (hθ : 0 ≤ θ) (hK : 0 ≤ K) (threshold : ℕ → ℝ)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) :
    0 ≤ influenceTailBudget L M Q J nRoots z θ K threshold := by
  apply sum_nonneg
  intro j hj
  apply pow_nonneg
  apply div_nonneg _ (ht j hj).le
  apply sum_nonneg
  intro r _
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hK (RichStar.rootedDerivativeBound_nonneg _ _ _ _ _ _ hθ))

theorem all_free_restrictedInputInfluence_tail
    {A E0 T D X : Finset G} {L M Q J nRoots z : ℕ} {θ K : ℝ}
    (threshold : ℕ → ℝ)
    (hT : T.card ≤ nRoots)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun s => s - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 ≤ z) :
    bernoulliMean T θ (fun S => if
        ∃ u ∈ A \ E0, u ∉ protectedInputs A E0 S D ∧
          (∑ j ∈ range L, threshold (j + 1)) <
            MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u
        then 1 else 0) ≤
      (A.card : ℝ) * influenceTailBudget L M Q J nRoots z θ K threshold := by
  let bad (u : G) (S : Finset G) := u ∉ protectedInputs A E0 S D ∧
    (∑ j ∈ range L, threshold (j + 1)) <
      MaskedScoreDeletion.restrictedInputInfluence L θ K A S X u
  have hpoint : ∀ S, S ⊆ T →
      (if ∃ u ∈ A \ E0, bad u S then (1 : ℝ) else 0) ≤
        ∑ u ∈ A \ E0, if bad u S then 1 else 0 := by
    intro S _hS
    by_cases hbad : ∃ u ∈ A \ E0, bad u S
    · rw [if_pos hbad]
      obtain ⟨u, hu, hbad⟩ := hbad
      simpa only [if_pos hbad] using
        (Finset.single_le_sum (f := fun u => if bad u S then (1 : ℝ) else 0)
          (fun u _ => by split_ifs <;> norm_num) hu)
    · rw [if_neg hbad]
      exact sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  calc
    _ ≤ bernoulliMean T θ
        (fun S => ∑ u ∈ A \ E0, if bad u S then 1 else 0) :=
      bernoulliMean_mono T hθ.le hθ1 hpoint
    _ = ∑ u ∈ A \ E0, bernoulliMean T θ
        (fun S => if bad u S then 1 else 0) := bernoulliMean_sum _ _ _ _
    _ ≤ ∑ _u ∈ A \ E0, influenceTailBudget L M Q J nRoots z θ K threshold := by
      apply sum_le_sum
      intro u hu
      exact free_restrictedInputInfluence_tail threshold hT hM hQ hJ hθ hθ1 hK ht hz hu
    _ = ((A \ E0).card : ℝ) * influenceTailBudget L M Q J nRoots z θ K threshold := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      (influenceTailBudget_nonneg _ _ _ _ _ _ hθ.le hK threshold ht)

end Green39Submission.ScoreInfluence

end

end

end
section
open Finset (card_le_card card_le_card_of_injOn card_pos card_sigma card_union_le filter_subset
  mem_Icc mem_filter mem_image mem_inter mem_powersetCard mem_product mem_sigma
  mem_sub mem_union sum_congr sum_filter sum_le_sum sum_nonneg sum_product)
section
section

namespace Green39Submission.OverlapGuards

open scoped BigOperators Pointwise

open SourceProbability

universe u v w

section SumEmbedding

theorem sum_le_sum_of_injection {ι : Type v} {κ : Type w}
    (I : Finset ι) (J : Finset κ) (f : ι → ℝ) (g : κ → ℝ) (φ : ι → κ)
    (hmap : ∀ i ∈ I, φ i ∈ J)
    (hinj : Set.InjOn φ (I : Set ι))
    (hterm : ∀ i ∈ I, f i ≤ g (φ i))
    (hzero : ∀ j ∈ J, 0 ≤ g j) :
    (∑ i ∈ I, f i) ≤ ∑ j ∈ J, g j := by
  classical
  calc
    _ ≤ ∑ i ∈ I, g (φ i) := sum_le_sum hterm
    _ = ∑ j ∈ I.image φ, g j := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact hmap i hi)
      (fun j hj _ => hzero j hj)

end SumEmbedding

section WitnessGeometry

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def parentRow (A T : Finset G) (x : G) : Finset G :=
  T.filter (fun t => x - t ∈ A)

theorem mem_parentRow (A T : Finset G) (x t : G) :
    t ∈ parentRow A T x ↔ t ∈ T ∧ x - t ∈ A := mem_filter

theorem parentRow_subset (A T : Finset G) (x : G) : parentRow A T x ⊆ T :=
  filter_subset _ _

def markerSet (x : G) (U : Finset G) : Finset G := U.image (fun u => x - u)

theorem mem_markerSet (x t : G) (U : Finset G) :
    t ∈ markerSet x U ↔ x - t ∈ U := by
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    simpa only [sub_sub_cancel] using hu
  · exact fun ht => Finset.mem_image.mpr ⟨x - t, ht, sub_sub_cancel x t⟩

theorem markerSet_markerSet (x : G) (U : Finset G) :
    markerSet x (markerSet x U) = U := by
  ext t
  simp only [mem_markerSet, sub_sub_cancel]

theorem markerSet_injective (x : G) : Function.Injective (markerSet x) := by
  intro U V h
  have h' := congrArg (markerSet x) h
  simpa only [markerSet_markerSet] using h'

theorem card_markerSet (x : G) (U : Finset G) :
    (markerSet x U).card = U.card := by
  exact CodegreeMultiplicity.card_preimageSupport x U

theorem forced_markers_disjoint (P V S U : Finset G) (x : G)
    (hPV : Disjoint P V) (hUV : U ⊆ V) :
    Disjoint (parentRow P S x) (markerSet x U) := by
  apply Finset.disjoint_left.mpr
  intro t htQ htM
  exact Finset.disjoint_left.mp hPV ((mem_parentRow P S x t).mp htQ).2
    (hUV ((mem_markerSet x t U).mp htM))

abbrev SourceWitness (G : Type u) := Σ _ : G, Finset G × Finset G

def sourceWitnesses (A T Z : Finset G) (c j : ℕ) : Finset (SourceWitness G) :=
  Z.sigma fun x =>
    (((parentRow A T x).powersetCard c).product (T.powersetCard j)).filter
      (fun qm => Disjoint qm.1 qm.2)

def sourceSupport (w : SourceWitness G) : Finset G := w.2.1 ∪ w.2.2

def inputSupport (w : SourceWitness G) : Finset G := markerSet w.1 w.2.2

theorem mem_sourceWitnesses (A T Z : Finset G) (c j : ℕ)
    (w : SourceWitness G) :
    w ∈ sourceWitnesses A T Z c j ↔ w.1 ∈ Z ∧
      (w.2.1 ⊆ parentRow A T w.1 ∧ w.2.1.card = c) ∧
      (w.2.2 ⊆ T ∧ w.2.2.card = j) ∧ Disjoint w.2.1 w.2.2 := by
  simp [sourceWitnesses, and_assoc]

theorem sourceSupport_subset (A T Z : Finset G) (c j : ℕ)
    (w : SourceWitness G) (hw : w ∈ sourceWitnesses A T Z c j) :
    sourceSupport w ⊆ T := by
  obtain ⟨_, hQ, hM, _⟩ := (mem_sourceWitnesses A T Z c j w).mp hw
  exact Finset.union_subset (hQ.1.trans (parentRow_subset A T w.1)) hM.1

theorem card_sourceSupport (A T Z : Finset G) (c j : ℕ)
    (w : SourceWitness G) (hw : w ∈ sourceWitnesses A T Z c j) :
    (sourceSupport w).card = c + j := by
  obtain ⟨_, hQ, hM, hdis⟩ := (mem_sourceWitnesses A T Z c j w).mp hw
  simp only [sourceSupport, Finset.card_union_of_disjoint hdis, hQ.2, hM.2]

theorem card_inputSupport (A T Z : Finset G) (c j : ℕ)
    (w : SourceWitness G) (hw : w ∈ sourceWitnesses A T Z c j) :
    (inputSupport w).card = j := by
  rw [inputSupport, card_markerSet]
  exact ((mem_sourceWitnesses A T Z c j w).mp hw).2.2.1.2

private theorem card_sigma_bound {α : Type*} {β : α → Type*} (s : Finset α)
    (f : (i : α) → Finset (β i)) {b : ℕ} (h : ∀ i ∈ s, (f i).card ≤ b) :
    (s.sigma f).card ≤ s.card * b := by
  rw [card_sigma]
  exact s.sum_le_card_nsmul _ b h

private theorem card_rank_sigma_bound {α β : Type*} [DecidableEq α]
    (T : Finset α) (j : ℕ) (f : Finset α → Finset β) {b : ℕ}
    (h : ∀ M, M ⊆ T → M.card = j → (f M).card ≤ b) :
    ((T.powersetCard j).sigma f).card ≤ T.card^j * b := by
  refine (card_sigma_bound _ _ (fun M hM => h M (mem_powersetCard.mp hM).1
    (mem_powersetCard.mp hM).2)).trans (Nat.mul_le_mul_right _ ?_)
  simpa using Nat.choose_le_pow T.card j

private abbrev WitnessLabels (I : Finset (G × Finset G)) (P V S Z : Finset G) (c j : ℕ) :=
  ∀ i ∈ I, i.1 ∈ Z ∧ representationCount P S i.1 = c ∧
    i.2 ⊆ V ∧ markerSet i.1 i.2 ⊆ S ∧ i.2.card = j

private abbrev RowCap (A T Z : Finset G) (R : ℕ) :=
  ∀ x ∈ Z, representationCount A T x ≤ R

theorem card_sourceWitnesses_le (A T Z : Finset G) (c j R : ℕ)
    (hR : RowCap A T Z R) :
    (sourceWitnesses A T Z c j).card ≤ Z.card * (R ^ c * T.card ^ j) := by
  apply card_sigma_bound
  intro x hx
  refine (Finset.card_filter_le ..).trans ?_
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  exact Nat.mul_le_mul
    ((Nat.choose_le_choose c (hR x hx)).trans (Nat.choose_le_pow R c)) (Nat.choose_le_pow T.card j)

def actualWitness (P S : Finset G) (i : G × Finset G) : SourceWitness G :=
  ⟨i.1, parentRow P S i.1, markerSet i.1 i.2⟩

theorem actualWitness_injective (P S : Finset G) :
    Function.Injective (actualWitness P S) := by
  rintro ⟨x, U⟩ ⟨y, V⟩ h
  have hxy : x = y := congrArg Sigma.fst h
  subst y
  have hM : markerSet x U = markerSet x V := by
    exact congrArg (fun w : SourceWitness G => w.2.2) h
  exact Prod.ext rfl (markerSet_injective x hM)

theorem inputSupport_actualWitness (P S : Finset G) (i : G × Finset G) :
    inputSupport (actualWitness P S i) = i.2 := by
  exact markerSet_markerSet i.1 i.2

theorem actualWitness_mem {A T Z P V S : Finset G} {c j : ℕ}
    (hPA : P ⊆ A) (hST : S ⊆ T) (hPV : Disjoint P V)
    (i : G × Finset G) (hx : i.1 ∈ Z)
    (hc : representationCount P S i.1 = c) (hUV : i.2 ⊆ V)
    (hMS : markerSet i.1 i.2 ⊆ S) (hj : i.2.card = j) :
    actualWitness P S i ∈ sourceWitnesses A T Z c j := by
  apply (mem_sourceWitnesses A T Z c j _).mpr
  refine ⟨hx, ⟨?_, hc⟩, ⟨hMS.trans hST, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨htS, htP⟩ := (mem_parentRow P S i.1 t).mp ht
    exact (mem_parentRow A T i.1 t).mpr ⟨hST htS, hPA htP⟩
  · change (markerSet i.1 i.2).card = j
    simpa only [card_markerSet] using hj
  · exact forced_markers_disjoint P V S i.2 i.1 hPV hUV

theorem sourceSupport_actualWitness_subset (P S : Finset G) (i : G × Finset G)
    (hMS : markerSet i.1 i.2 ⊆ S) :
    sourceSupport (actualWitness P S i) ⊆ S :=
  Finset.union_subset (parentRow_subset P S i.1) hMS

end WitnessGeometry

section MeanMajorizer

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

noncomputable def meanMajorizer (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) (S : Finset G) : ℝ :=
  containmentSum (sourceWitnesses A T Z c j) sourceSupport
    (fun _ => K / θ ^ (c + j) * ρ ^ j) S

theorem meanMajorizer_nonneg (A T Z : Finset G) (c j : ℕ)
    {θ K ρ : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (S : Finset G) :
    0 ≤ meanMajorizer A T Z c j θ K ρ S := by
  unfold meanMajorizer containmentSum
  apply sum_nonneg
  intro w _
  split_ifs
  · exact mul_nonneg (div_nonneg hK (pow_nonneg hθ _)) (pow_nonneg hρ _)
  · exact le_rfl

theorem bernoulliMean_meanMajorizer (A T Z : Finset G) (c j : ℕ)
    {θ : ℝ} (hθ : θ ≠ 0) (K ρ : ℝ) :
    bernoulliMean T θ (meanMajorizer A T Z c j θ K ρ) =
      (sourceWitnesses A T Z c j).card * (K * ρ ^ j) := by
  change bernoulliMean T θ (containmentSum (sourceWitnesses A T Z c j)
    sourceSupport (fun _ => K / θ ^ (c + j) * ρ ^ j)) = _
  rw [WeightedCleanup.bernoulliMean_containmentSum T θ _ _ _
    (sourceSupport_subset A T Z c j)]
  calc
    _ = ∑ _w ∈ sourceWitnesses A T Z c j, K * ρ ^ j := by
      apply sum_congr rfl
      intro w hw
      rw [card_sourceSupport A T Z c j w hw]
      field_simp
    _ = _ := by simp

theorem bernoulliMean_meanMajorizer_le (A T Z : Finset G) (c j R : ℕ)
    (hR : RowCap A T Z R)
    {θ K ρ : ℝ} (hθ : θ ≠ 0) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) :
    bernoulliMean T θ (meanMajorizer A T Z c j θ K ρ) ≤
      (Z.card : ℝ) * (R : ℝ) ^ c * K * ((T.card : ℝ) * ρ) ^ j := by
  rw [bernoulliMean_meanMajorizer A T Z c j hθ K ρ]
  calc
    _ ≤ (Z.card * (R ^ c * T.card ^ j) : ℕ) * (K * ρ ^ j) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_sourceWitnesses_le A T Z c j R hR)
        (mul_nonneg hK (pow_nonneg hρ _))
    _ = _ := by push_cast; rw [mul_pow]; ring

theorem actual_meanSum_le_majorizer (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (hPV : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) → ℝ)
    {θ K ρ : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hlabel : WitnessLabels I P V S Z c j)
    (hweight : ∀ i ∈ I, weight i ≤ K / θ ^ (c + j)) :
    (∑ i ∈ I, weight i * ρ ^ i.2.card) ≤ meanMajorizer A T Z c j θ K ρ S := by
  classical
  unfold meanMajorizer containmentSum
  apply sum_le_sum_of_injection I (sourceWitnesses A T Z c j) _ _ (actualWitness P S)
  · intro i hi
    obtain ⟨hx, hc, hV, hM, hj⟩ := hlabel i hi
    exact actualWitness_mem hPA hST hPV i hx hc hV hM hj
  · exact (actualWitness_injective P S).injOn
  · intro i hi
    obtain ⟨_, _, _, hM, hj⟩ := hlabel i hi
    rw [if_pos (sourceSupport_actualWitness_subset P S i hM), hj]
    exact mul_le_mul_of_nonneg_right (hweight i hi) (pow_nonneg hρ _)
  · intro w _
    split_ifs
    · exact mul_nonneg (div_nonneg hK (pow_nonneg hθ _)) (pow_nonneg hρ _)
    · exact le_rfl

theorem actual_bernoulliMean_le_majorizer (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (hPV : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) → ℝ)
    {θ K ρ : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hlabel : WitnessLabels I P V S Z c j)
    (hweight : ∀ i ∈ I, weight i ≤ K / θ ^ (c + j)) :
    bernoulliMean V ρ (containmentSum I Prod.snd weight) ≤
      meanMajorizer A T Z c j θ K ρ S := by
  rw [WeightedCleanup.bernoulliMean_containmentSum V ρ I Prod.snd weight
    (fun i hi => (hlabel i hi).2.2.1)]
  exact actual_meanSum_le_majorizer A T Z P V S c j hPA hST hPV I weight
    hθ hK hρ hlabel hweight

end MeanMajorizer

section OverlapMajorizer

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

noncomputable def overlapPairWeight (amp ρ : ℝ) (w v : SourceWitness G) : ℝ :=
  if Disjoint (inputSupport w) (inputSupport v) then 0 else
    amp ^ 2 * ρ ^ (inputSupport w ∪ inputSupport v).card

theorem overlapPairWeight_nonneg (amp : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w v : SourceWitness G) : 0 ≤ overlapPairWeight amp ρ w v := by
  unfold overlapPairWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg hρ _)

noncomputable def overlapMajorizer (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) (S : Finset G) : ℝ :=
  containmentSum ((sourceWitnesses A T Z c j).product (sourceWitnesses A T Z c j))
    (fun wv => sourceSupport wv.1 ∪ sourceSupport wv.2)
    (fun wv => overlapPairWeight (K / θ ^ (c + j)) ρ wv.1 wv.2) S

theorem overlapMajorizer_nonneg (A T Z : Finset G) (c j : ℕ)
    (θ K : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (S : Finset G) :
    0 ≤ overlapMajorizer A T Z c j θ K ρ S := by
  unfold overlapMajorizer containmentSum
  apply sum_nonneg
  intro wv _
  split_ifs
  · exact overlapPairWeight_nonneg _ hρ _ _
  · exact le_rfl

theorem bernoulliMean_overlapMajorizer (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) :
    bernoulliMean T θ (overlapMajorizer A T Z c j θ K ρ) =
      ∑ w ∈ sourceWitnesses A T Z c j, ∑ v ∈ sourceWitnesses A T Z c j,
        overlapPairWeight (K / θ ^ (c + j)) ρ w v *
          θ ^ (sourceSupport w ∪ sourceSupport v).card := by
  change bernoulliMean T θ (containmentSum _ _ _) = _
  rw [WeightedCleanup.bernoulliMean_containmentSum]
  · exact sum_product _ _ _
  · intro wv hwv
    obtain ⟨hw, hv⟩ := mem_product.mp hwv
    exact Finset.union_subset (sourceSupport_subset A T Z c j _ hw)
      (sourceSupport_subset A T Z c j _ hv)

theorem actual_weightedOverlap_le_majorizer (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (hPV : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) → ℝ)
    {θ K ρ : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hlabel : WitnessLabels I P V S Z c j)
    (hweight : ∀ i ∈ I, 0 ≤ weight i ∧ weight i ≤ K / θ ^ (c + j)) :
    WeightedCleanup.weightedOverlap I Prod.snd weight ρ ≤
      overlapMajorizer A T Z c j θ K ρ S := by
  classical
  have hAmp : 0 ≤ K / θ ^ (c + j) := div_nonneg hK (pow_nonneg hθ _)
  have hlift (i : G × Finset G) (hi : i ∈ I) :
      actualWitness P S i ∈ sourceWitnesses A T Z c j := by
    obtain ⟨hx, hc, hV, hM, hj⟩ := hlabel i hi
    exact actualWitness_mem hPA hST hPV i hx hc hV hM hj
  have hselected (i : G × Finset G) (hi : i ∈ I) :
      sourceSupport (actualWitness P S i) ⊆ S :=
    sourceSupport_actualWitness_subset P S i (hlabel i hi).2.2.2.1
  rw [WeightedCleanup.weightedOverlap_eq_sum]
  change (∑ i ∈ I, ∑ i' ∈ I, if Disjoint i.2 i'.2 then 0 else
    weight i * weight i' * ρ ^ (i.2 ∪ i'.2).card) ≤ _
  rw [← sum_product I I (fun ii => if Disjoint ii.1.2 ii.2.2 then 0 else
    weight ii.1 * weight ii.2 * ρ ^ (ii.1.2 ∪ ii.2.2).card)]
  unfold overlapMajorizer containmentSum
  apply sum_le_sum_of_injection (I.product I)
    ((sourceWitnesses A T Z c j).product (sourceWitnesses A T Z c j)) _ _
    (fun ii => (actualWitness P S ii.1, actualWitness P S ii.2))
  · intro ii hii
    obtain ⟨hi, hi'⟩ := mem_product.mp hii
    exact mem_product.mpr ⟨hlift ii.1 hi, hlift ii.2 hi'⟩
  · intro ii _ jj _ h
    exact Prod.ext
      (actualWitness_injective P S (congrArg Prod.fst h))
      (actualWitness_injective P S (congrArg Prod.snd h))
  · intro ii hii
    obtain ⟨hi, hi'⟩ := mem_product.mp hii
    rw [if_pos (Finset.union_subset (hselected ii.1 hi) (hselected ii.2 hi'))]
    simp only [overlapPairWeight, inputSupport_actualWitness]
    by_cases hdis : Disjoint ii.1.2 ii.2.2
    · simp only [hdis, ite_true, le_refl]
    · simp only [hdis, ite_false]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
      simpa only [pow_two] using mul_le_mul (hweight ii.1 hi).2
        (hweight ii.2 hi').2 (hweight ii.2 hi').1 hAmp
  · intro wv _
    split_ifs
    · exact overlapPairWeight_nonneg _ hρ _ _
    · exact le_rfl

end OverlapMajorizer

section SubsetCounting

variable {α : Type u} [DecidableEq α]

def intersectionFamily (T F : Finset α) (j u : ℕ) : Finset (Finset α) :=
  (T.powersetCard j).filter (fun N => (N ∩ F).card = u)

theorem mem_intersectionFamily (T F N : Finset α) (j u : ℕ) :
    N ∈ intersectionFamily T F j u ↔ N ⊆ T ∧ N.card = j ∧ (N ∩ F).card = u := by
  simp [intersectionFamily, and_assoc]

theorem card_residual (T F N : Finset α) (j u : ℕ)
    (hN : N ∈ intersectionFamily T F j u) : (N \ F).card = j - u := by
  obtain ⟨_, hj, hu⟩ := (mem_intersectionFamily T F N j u).mp hN
  have hc := Finset.card_sdiff_add_card_inter N F
  omega

theorem splitSupport_injective (F : Finset α) :
    Function.Injective (fun N : Finset α => (N ∩ F, N \ F)) := by
  intro N M h
  have h' := congrArg (fun q : Finset α × Finset α => q.2 ∪ q.1) h
  simpa only [Finset.sdiff_union_inter] using h'

theorem card_intersectionFamily_le (T F : Finset α) (j u : ℕ) :
    (intersectionFamily T F j u).card ≤ 2 ^ F.card * T.card ^ (j - u) := by
  calc
    _ ≤ (F.powerset.product (T.powersetCard (j - u))).card := by
      apply card_le_card_of_injOn (fun N => (N ∩ F, N \ F))
      · intro N hN
        obtain ⟨hNT, _, _⟩ := (mem_intersectionFamily T F N j u).mp hN
        exact mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hNT,
            card_residual T F N j u hN⟩⟩
      · exact (splitSupport_injective F).injOn
    _ = 2 ^ F.card * T.card.choose (j - u) := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

def meetingFamily (T E : Finset α) (n : ℕ) : Finset (Finset α) :=
  (T.powersetCard n).filter (fun N => (N ∩ E).Nonempty)

theorem meetingFamily_zero (T E : Finset α) : meetingFamily T E 0 = ∅ := by
  simp [meetingFamily]

theorem card_meetingFamily_le (T E : Finset α) (n : ℕ) (hn : 0 < n) (hET : E ⊆ T) :
    (meetingFamily T E n).card ≤ E.card * T.card ^ (n - 1) := by
  have hcover : meetingFamily T E n ⊆
      E.biUnion (fun t => (T.powersetCard n).filter (fun N => t ∈ N)) := by
    intro N hN
    obtain ⟨hNT, t, ht⟩ := mem_filter.mp hN
    obtain ⟨htN, htE⟩ := mem_inter.mp ht
    exact Finset.mem_biUnion.mpr ⟨t, htE, mem_filter.mpr ⟨hNT, htN⟩⟩
  calc
    _ ≤ (E.biUnion (fun t => (T.powersetCard n).filter (fun N => t ∈ N))).card :=
      card_le_card hcover
    _ ≤ ∑ t ∈ E, ((T.powersetCard n).filter (fun N => t ∈ N)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ E, T.card ^ (n - 1) := by
      apply sum_le_sum
      intro t ht
      have hc := Finset.card_filter_powersetCard_subset {t} T n
        (Finset.singleton_subset_iff.mpr (hET ht)) (by simpa using Nat.succ_le_of_lt hn)
      have hc' : ((T.powersetCard n).filter (fun N => t ∈ N)).card =
          (T.card - 1).choose (n - 1) := by simpa using hc
      rw [hc']
      exact (Nat.choose_le_choose (n - 1) (Nat.sub_le _ _)).trans
        (Nat.choose_le_pow _ _)
    _ = _ := by simp

theorem card_mul_card_meetingFamily_le (T E : Finset α) (n : ℕ) (hET : E ⊆ T) :
    T.card * (meetingFamily T E n).card ≤ E.card * T.card ^ n := by
  cases n with
  | zero => simp [meetingFamily_zero]
  | succ n =>
    calc
      _ ≤ T.card * (E.card * T.card ^ n) := Nat.mul_le_mul_left _
        (by simpa using card_meetingFamily_le T E (n + 1) (Nat.succ_pos n) hET)
      _ = _ := by rw [pow_succ]; ring

def residualMeetingFamily (T F E : Finset α) (j u : ℕ) : Finset (Finset α) :=
  (intersectionFamily T F j u).filter (fun N => ((N \ F) ∩ E).Nonempty)

theorem card_residualMeetingFamily_le (T F E : Finset α) (j u : ℕ) :
    (residualMeetingFamily T F E j u).card ≤
      2 ^ F.card * (meetingFamily T E (j - u)).card := by
  calc
    _ ≤ (F.powerset.product (meetingFamily T E (j - u))).card := by
      apply card_le_card_of_injOn (fun N => (N ∩ F, N \ F))
      · intro N hN
        obtain ⟨hN, hmeet⟩ := mem_filter.mp hN
        obtain ⟨hNT, _, _⟩ := (mem_intersectionFamily T F N j u).mp hN
        exact mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨Finset.sdiff_subset.trans hNT, card_residual T F N j u hN⟩, hmeet⟩⟩
      · exact (splitSupport_injective F).injOn
    _ = _ := by simp

end SubsetCounting

section MarkerCounting

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def shiftBack (d : G) (M : Finset G) : Finset G := M.image (fun t => t - d)

theorem card_shiftBack (d : G) (M : Finset G) :
    (shiftBack d M).card = M.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact sub_left_injective h

theorem mem_shiftBack (d t : G) (M : Finset G) :
    t ∈ shiftBack d M ↔ t + d ∈ M := by
  constructor
  · intro ht
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ht
    simpa using hm
  · intro ht
    exact mem_image.mpr ⟨t + d, ht, by abel⟩

def markerConfigurations (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Σ _d : G, Finset G) :=
  (T.powersetCard j).sigma fun M =>
    (M - T).sigma fun d => intersectionFamily T (shiftBack d M) j u

theorem card_markerConfigurations_le (T : Finset G) (j u : ℕ) (huj : u ≤ j) :
    (markerConfigurations T j u).card ≤
      j * 2 ^ j * T.card ^ (2 * j - u + 1) := by
  unfold markerConfigurations
  refine (card_rank_sigma_bound T j _ (b := j*T.card*(2^j*T.card^(j-u))) ?_).trans_eq ?_
  · intro M _ hM
    refine (card_sigma_bound _ _ (b := 2^j*T.card^(j-u)) (fun d _ => by
      simpa only [card_shiftBack, hM] using card_intersectionFamily_le T (shiftBack d M) j u)).trans ?_
    apply Nat.mul_le_mul_right
    simpa only [hM] using (Finset.card_sub_le (s:=M) (t:=T))
  · rw [show 2*j-u+1 = j+(j-u)+1 by omega, pow_succ, pow_add]
    ring

def localCollidingMarkers (T M : Finset G) (j u : ℕ) :
    Finset (Σ _d : G, Finset G) :=
  (M - T).sigma fun d =>
    (intersectionFamily T (shiftBack d M) j u).filter (fun N => (M ∩ N).Nonempty)

theorem localCollidingMarkers_subset (T M : Finset G) (j u : ℕ) :
    localCollidingMarkers T M j u ⊆
      ((M - M).sigma fun d => intersectionFamily T (shiftBack d M) j u) ∪
      ((M - T).sigma fun d => residualMeetingFamily T (shiftBack d M) M j u) := by
  intro dn hdn
  obtain ⟨hd, hN⟩ := mem_sigma.mp hdn
  obtain ⟨hN, hcoll⟩ := mem_filter.mp hN
  by_cases hMM : dn.1 ∈ M - M
  · exact Finset.mem_union_left _ (mem_sigma.mpr ⟨hMM, hN⟩)
  · apply Finset.mem_union_right
    apply mem_sigma.mpr
    refine ⟨hd, mem_filter.mpr ⟨hN, ?_⟩⟩
    obtain ⟨t, ht⟩ := hcoll
    obtain ⟨htM, htN⟩ := mem_inter.mp ht
    have htF : t ∉ shiftBack dn.1 M := by
      intro ht
      apply hMM
      exact mem_sub.mpr ⟨t + dn.1, (mem_shiftBack dn.1 t M).mp ht,
        t, htM, by abel⟩
    exact ⟨t, mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨htN, htF⟩, htM⟩⟩

theorem card_localCollidingMarkers_le (T M : Finset G) (j u : ℕ)
    (hMT : M ⊆ T) (hMj : M.card = j) :
    (localCollidingMarkers T M j u).card ≤
      2 * j ^ 2 * 2 ^ j * T.card ^ (j - u) := by
  let t := T.card^(j-u)
  let r := (meetingFamily T M (j-u)).card
  have hm (U : Finset G) : (M-U).card ≤ j*U.card := by
    simpa only [hMj] using (Finset.card_sub_le (s:=M) (t:=U))
  have first := card_sigma_bound (M-M) (fun d => intersectionFamily T (shiftBack d M) j u)
    (b:=2^j*t) (fun d _ => by simpa only [t,card_shiftBack,hMj] using
      card_intersectionFamily_le T (shiftBack d M) j u)
  have second := card_sigma_bound (M-T) (fun d => residualMeetingFamily T (shiftBack d M) M j u)
    (b:=2^j*r) (fun d _ => by simpa only [r,card_shiftBack,hMj] using
      card_residualMeetingFamily_le T (shiftBack d M) M j u)
  have hcount : T.card*r ≤ j*t := by
    simpa only [r,t,hMj] using card_mul_card_meetingFamily_le T M (j-u) hMT
  refine ((card_le_card (localCollidingMarkers_subset T M j u)).trans
    (card_union_le _ _)).trans ?_
  calc
    _ ≤ (j*j)*(2^j*t) + (j*T.card)*(2^j*r) := Nat.add_le_add
      (first.trans (Nat.mul_le_mul_right _ (by simpa only [hMj] using hm M)))
      (second.trans (Nat.mul_le_mul_right _ (hm T)))
    _ = (j*j)*(2^j*t) + (j*2^j)*(T.card*r) := by ring
    _ ≤ _ + (j*2^j)*(j*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _
    _ = _ := by dsimp [t]; ring

def collidingMarkerConfigurations (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Σ _d : G, Finset G) :=
  (T.powersetCard j).sigma fun M => localCollidingMarkers T M j u

theorem card_collidingMarkerConfigurations_le (T : Finset G) (j u : ℕ) (huj : u ≤ j) :
    (collidingMarkerConfigurations T j u).card ≤
      2 * j ^ 2 * 2 ^ j * T.card ^ (2 * j - u) := by
  unfold collidingMarkerConfigurations
  refine (card_rank_sigma_bound T j _ (fun M => card_localCollidingMarkers_le T M j u)).trans_eq ?_
  rw [show 2*j-u = j+(j-u) by omega, pow_add]
  ring

def sameTargetMarkerConfigurations (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Finset G) :=
  (T.powersetCard j).sigma fun M => intersectionFamily T M j u

theorem card_sameTargetMarkerConfigurations_le {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) (j u : ℕ) (huj : u ≤ j) :
    (sameTargetMarkerConfigurations T j u).card ≤
      2 ^ j * T.card ^ (2 * j - u) := by
  unfold sameTargetMarkerConfigurations
  refine (card_rank_sigma_bound T j _ (b:=2^j*T.card^(j-u)) ?_).trans_eq ?_
  · intro M _ hM
    simpa only [hM] using card_intersectionFamily_le T M j u
  · rw [show 2*j-u = j+(j-u) by omega, pow_add]
    ring

theorem markerSet_inter (x y : G) (M N : Finset G) :
    markerSet y (markerSet x M ∩ markerSet y N) = N ∩ shiftBack (x - y) M := by
  ext t
  have hxy : x - (y - t) = t + (x - y) := by abel
  have hyy : y - (y - t) = t := by abel
  simp only [mem_markerSet, mem_inter, hxy, hyy, mem_shiftBack, and_comm]

theorem card_physical_intersection (x y : G) (M N : Finset G) :
    (markerSet x M ∩ markerSet y N).card = (N ∩ shiftBack (x - y) M).card := by
  rw [← card_markerSet y (markerSet x M ∩ markerSet y N), markerSet_inter]

theorem difference_mem_of_intersection (T M N : Finset G) (d : G)
    (hNT : N ⊆ T) (hinter : (N ∩ shiftBack d M).Nonempty) : d ∈ M - T := by
  obtain ⟨t, ht⟩ := hinter
  obtain ⟨htN, htM⟩ := mem_inter.mp ht
  exact mem_sub.mpr ⟨t + d, (mem_shiftBack d t M).mp htM,
    t, hNT htN, by abel⟩

end MarkerCounting

section ForcingCounting

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def pairedTargets (Z : Finset G) (d : G) : Finset G :=
  Z.filter (fun x => x - d ∈ Z)

def forcingRows (A T : Finset G) (c : ℕ) (d x : G) : Finset (Finset G × Finset G) :=
  ((parentRow A T x).powersetCard c).product ((parentRow A T (x - d)).powersetCard c)

def forcingPairs (A T Z : Finset G) (c : ℕ) (d : G) : Finset (SourceWitness G) :=
  (pairedTargets Z d).sigma (forcingRows A T c d)

theorem card_forcingRows_le (A T : Finset G) (c R : ℕ) (d x : G)
    (hx : representationCount A T x ≤ R) (hy : representationCount A T (x - d) ≤ R) :
    (forcingRows A T c d x).card ≤ R ^ (2 * c) := by
  calc
    (forcingRows A T c d x).card = (representationCount A T x).choose c *
        (representationCount A T (x - d)).choose c := by simp [forcingRows, parentRow, representationCount]
    _ ≤ R ^ c * R ^ c := Nat.mul_le_mul
      ((Nat.choose_le_choose c hx).trans (Nat.choose_le_pow R c))
      ((Nat.choose_le_choose c hy).trans (Nat.choose_le_pow R c))
    _ = R ^ (2 * c) := by rw [← pow_add, two_mul]

theorem card_forcingPairs_subfamily_le (A T Z : Finset G) (c R : ℕ) (d : G)
    (hR : RowCap A T Z R)
    (I : Finset (SourceWitness G)) (hI : I ⊆ forcingPairs A T Z c d)
    (X : Finset G) (hX : X ⊆ pairedTargets Z d) (hIX : ∀ w ∈ I, w.1 ∈ X) :
    I.card ≤ X.card * R ^ (2 * c) := by
  refine (card_le_card (t:=X.sigma (forcingRows A T c d)) (fun w hw =>
    mem_sigma.mpr ⟨hIX w hw, (mem_sigma.mp (hI hw)).2⟩)).trans ?_
  apply card_sigma_bound
  intro x hx
  obtain ⟨hxZ, hyZ⟩ := mem_filter.mp (hX hx)
  exact card_forcingRows_le A T c R d x (hR _ hxZ) (hR _ hyZ)

theorem card_forcingPairs_le (A T Z : Finset G) (c R : ℕ) (d : G)
    (hR : RowCap A T Z R) :
    (forcingPairs A T Z c d).card ≤ Z.card * R ^ (2 * c) := by
  calc
    _ ≤ (pairedTargets Z d).card * R ^ (2 * c) :=
      card_forcingPairs_subfamily_le A T Z c R d hR _ (Finset.Subset.refl _)
        _ (Finset.Subset.refl _) (fun w hw => (mem_sigma.mp hw).1)
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

theorem sum_common_parentRows_le (A T Z : Finset G) (d : G) :
    (∑ x ∈ Z, (parentRow A T x ∩ parentRow A T (x - d)).card) ≤
      T.card * (A.filter (fun a => a - d ∈ A)).card := by
  calc
    _ = (Z.sigma fun x => parentRow A T x ∩ parentRow A T (x - d)).card :=
      (card_sigma _ _).symm
    _ ≤ (T.product (A.filter (fun a => a - d ∈ A))).card := by
      apply card_le_card_of_injOn (fun xt => (xt.2, xt.1 - xt.2))
      · intro xt hxt
        obtain ⟨_, ht⟩ := mem_sigma.mp hxt
        obtain ⟨htx, hty⟩ := mem_inter.mp ht
        obtain ⟨htT, hxA⟩ := (mem_parentRow A T xt.1 xt.2).mp htx
        have hyA := ((mem_parentRow A T (xt.1 - d) xt.2).mp hty).2
        have heq : xt.1 - xt.2 - d = (xt.1 - d) - xt.2 := by abel
        exact mem_product.mpr ⟨htT, mem_filter.mpr ⟨hxA, heq ▸ hyA⟩⟩
      · rintro ⟨x, t⟩ _ ⟨y, s⟩ _ h
        have hts : t = s := congrArg Prod.fst h
        have hxy : x - t = y - s := congrArg Prod.snd h
        subst s
        have hxy' : x = y := sub_left_injective hxy
        subst y
        rfl
    _ = _ := Finset.card_product _ _

theorem sum_common_parentRows_le_codegree (A T Z : Finset G) (J : ℕ)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (d : G) (hd : d ≠ 0) :
    (∑ x ∈ Z, (parentRow A T x ∩ parentRow A T (x - d)).card) ≤ T.card * J := by
  apply (sum_common_parentRows_le A T Z d).trans
  apply Nat.mul_le_mul_left
  simpa only [sub_eq_add_neg] using hcode (-d) (neg_ne_zero.mpr hd)

def forcedCollisionPairs (A T Z : Finset G) (c : ℕ) (d : G) : Finset (SourceWitness G) :=
  (forcingPairs A T Z c d).filter (fun w => (w.2.1 ∩ w.2.2).Nonempty)

theorem card_forcedCollisionPairs_le (A T Z : Finset G) (c R J : ℕ)
    (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (d : G) (hd : d ≠ 0) :
    (forcedCollisionPairs A T Z c d).card ≤ T.card * J * R ^ (2 * c) := by
  let X := (pairedTargets Z d).filter fun x => (parentRow A T x ∩ parentRow A T (x-d)).Nonempty
  have count : X.card ≤ T.card * J := by
    refine le_trans ?_ (sum_common_parentRows_le_codegree A T (pairedTargets Z d) J hcode d hd)
    rw [show X.card = ∑ x ∈ pairedTargets Z d,
      if (parentRow A T x ∩ parentRow A T (x-d)).Nonempty then 1 else 0 by
        simp [X]]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · exact card_pos.mpr h
    · exact Nat.zero_le _
  refine (card_forcingPairs_subfamily_le A T Z c R d hR _ (filter_subset ..)
    X (filter_subset ..) ?_).trans (Nat.mul_le_mul_right _ count)
  intro w hw
  obtain ⟨hw,t,ht⟩ := mem_filter.mp hw
  obtain ⟨hx,hpair⟩ := mem_sigma.mp hw
  obtain ⟨h₁,h₂⟩ := mem_product.mp hpair
  obtain ⟨ht₁,ht₂⟩ := mem_inter.mp ht
  exact mem_filter.mpr ⟨hx,t,mem_inter.mpr
    ⟨(mem_powersetCard.mp h₁).1 ht₁,(mem_powersetCard.mp h₂).1 ht₂⟩⟩

theorem card_target_source_meeting_le (A T X M : Finset G) (d : G) :
    (X.filter (fun x => (parentRow A T (x - d) ∩ M).Nonempty)).card ≤ A.card * M.card := by
  calc
    _ ≤ (A + M).card := by
      apply card_le_card_of_injOn (fun x => x - d)
      · intro x hx
        obtain ⟨_, t, ht⟩ := mem_filter.mp hx
        obtain ⟨htR, htM⟩ := mem_inter.mp ht
        have htA := ((mem_parentRow A T (x - d) t).mp htR).2
        exact Finset.mem_add.mpr ⟨(x - d) - t, htA, t, htM, by abel⟩
      · intro x _ y _ h
        exact sub_left_injective h
    _ ≤ _ := Finset.card_add_le

def crossForcingMarkerPairs (A T Z M N : Finset G) (c : ℕ) (d : G) :
    Finset (SourceWitness G) :=
  (forcingPairs A T Z c d).filter
    (fun w => (w.2.1 ∩ N).Nonempty ∨ (w.2.2 ∩ M).Nonempty)

theorem card_crossForcingMarkerPairs_le (A T Z M N : Finset G) (c R : ℕ)
    (hR : RowCap A T Z R) (d : G) :
    (crossForcingMarkerPairs A T Z M N c d).card ≤
      (M.card + N.card) * A.card * R ^ (2 * c) := by
  let I := forcingPairs A T Z c d
  have count (Q : SourceWitness G → Finset G) (U : Finset G) (e : G)
      (hs : ∀ w ∈ I, Q w ⊆ parentRow A T (w.1-e)) :
      (I.filter fun w => (Q w ∩ U).Nonempty).card ≤ A.card*U.card*R^(2*c) := by
    let X := (pairedTargets Z d).filter fun x => (parentRow A T (x-e) ∩ U).Nonempty
    refine (card_forcingPairs_subfamily_le A T Z c R d hR _ (filter_subset ..)
      X (filter_subset ..) ?_).trans (Nat.mul_le_mul_right _
        (card_target_source_meeting_le A T (pairedTargets Z d) U e))
    intro w hw
    obtain ⟨hi,t,ht⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_sigma.mp hi).1,t,mem_inter.mpr
      ⟨hs w hi (mem_inter.mp ht).1,(mem_inter.mp ht).2⟩⟩
  unfold crossForcingMarkerPairs
  rw [Finset.filter_or]
  refine ((card_union_le _ _).trans (Nat.add_le_add
    (count (fun w => w.2.1) N 0 ?_) (count (fun w => w.2.2) M d ?_))).trans_eq (by ring)
  · intro w hw
    simpa only [sub_zero] using (mem_powersetCard.mp
      (mem_product.mp (mem_sigma.mp hw).2).1).1
  · intro w hw
    exact (mem_powersetCard.mp (mem_product.mp (mem_sigma.mp hw).2).2).1

end ForcingCounting

section PairCounting

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

abbrev MarkerConfiguration (G : Type u) := Σ _M : Finset G, Σ _d : G, Finset G

def pairEncoding (wv : SourceWitness G × SourceWitness G) :
    Σ _mc : MarkerConfiguration G, SourceWitness G :=
  ⟨⟨wv.1.2.2, wv.1.1 - wv.2.1, wv.2.2.2⟩, ⟨wv.1.1, wv.1.2.1, wv.2.2.1⟩⟩

def pairDecoding (e : Σ _mc : MarkerConfiguration G, SourceWitness G) :
    SourceWitness G × SourceWitness G :=
  (⟨e.2.1, e.2.2.1, e.1.1⟩, ⟨e.2.1 - e.1.2.1, e.2.2.2, e.1.2.2⟩)

theorem pairDecoding_encoding {G : Type*} [AddCommGroup G] [DecidableEq G] (wv : SourceWitness G × SourceWitness G) :
    pairDecoding (pairEncoding wv) = wv := by
  rcases wv with ⟨⟨x, Q, M⟩, ⟨y, Q', N⟩⟩
  have hxy : x - (x - y) = y := by abel
  simp only [pairDecoding, pairEncoding, hxy]

theorem pairEncoding_injective {G : Type*} [AddCommGroup G] [DecidableEq G] : Function.Injective (pairEncoding (G := G)) :=
  (show Function.LeftInverse pairDecoding pairEncoding from pairDecoding_encoding).injective

def overlapPairs (A T Z : Finset G) (c j u : ℕ) :
    Finset (SourceWitness G × SourceWitness G) :=
  ((sourceWitnesses A T Z c j).product (sourceWitnesses A T Z c j)).filter
    (fun wv => (inputSupport wv.1 ∩ inputSupport wv.2).card = u)

theorem pairEncoding_mem (A T Z : Finset G) (c j u : ℕ) (hu : 0 < u)
    (wv : SourceWitness G × SourceWitness G) (hwv : wv ∈ overlapPairs A T Z c j u) :
    pairEncoding wv ∈ (markerConfigurations T j u).sigma
      (fun mc => forcingPairs A T Z c mc.2.1) := by
  rcases wv with ⟨⟨x, Q, M⟩, ⟨y, Q', N⟩⟩
  obtain ⟨hwv, hinter⟩ := mem_filter.mp hwv
  obtain ⟨hw, hv⟩ := mem_product.mp hwv
  obtain ⟨hx, hQ, hM, _⟩ := (mem_sourceWitnesses A T Z c j _).mp hw
  obtain ⟨hy, hQ', hN, _⟩ := (mem_sourceWitnesses A T Z c j _).mp hv
  have hinter' : (N ∩ shiftBack (x - y) M).card = u := by
    rw [← card_physical_intersection x y M N]
    exact hinter
  have hd : x - y ∈ M - T := difference_mem_of_intersection T M N (x - y) hN.1
    (card_pos.mp (hinter' ▸ hu))
  have hxy : x - (x - y) = y := by abel
  apply mem_sigma.mpr
  constructor
  · exact mem_sigma.mpr ⟨mem_powersetCard.mpr hM,
      mem_sigma.mpr ⟨hd, (mem_intersectionFamily T (shiftBack (x - y) M) N j u).mpr
        ⟨hN.1, hN.2, hinter'⟩⟩⟩
  · change (⟨x, Q, Q'⟩ : SourceWitness G) ∈ forcingPairs A T Z c (x - y)
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨hx, ?_⟩, mem_product.mpr
      ⟨mem_powersetCard.mpr hQ, ?_⟩⟩
    · simpa only [hxy] using hy
    · apply mem_powersetCard.mpr
      simpa only [hxy] using hQ'

theorem card_pairFamily_le {G : Type*} [AddCommGroup G] [DecidableEq G] (I : Finset (SourceWitness G × SourceWitness G))
    (MC : Finset (MarkerConfiguration G)) (F : MarkerConfiguration G → Finset (SourceWitness G))
    (B : ℕ) (hmap : ∀ wv ∈ I, pairEncoding wv ∈ MC.sigma F)
    (hF : ∀ mc ∈ MC, (F mc).card ≤ B) : I.card ≤ MC.card * B := by
  exact (card_le_card_of_injOn pairEncoding hmap pairEncoding_injective.injOn).trans
    (card_sigma_bound MC F hF)

theorem card_overlapPairs_le (A T Z : Finset G) (c j u R : ℕ) (hu : 0 < u) (huj : u ≤ j)
    (hR : RowCap A T Z R) :
    (overlapPairs A T Z c j u).card ≤
      (j * 2 ^ j * T.card ^ (2 * j - u + 1)) * (Z.card * R ^ (2 * c)) := by
  apply (card_pairFamily_le (overlapPairs A T Z c j u) (markerConfigurations T j u)
    (fun mc => forcingPairs A T Z c mc.2.1) (Z.card * R ^ (2 * c))
    (pairEncoding_mem A T Z c j u hu)
    (fun mc _ => card_forcingPairs_le A T Z c R mc.2.1 hR)).trans
  exact Nat.mul_le_mul_right _ (card_markerConfigurations_le T j u huj)

theorem mem_collidingMarkerConfigurations (T : Finset G) (j u : ℕ)
    (mc : MarkerConfiguration G) :
    mc ∈ collidingMarkerConfigurations T j u ↔
      mc ∈ markerConfigurations T j u ∧ (mc.1 ∩ mc.2.2).Nonempty := by
  simp only [collidingMarkerConfigurations, localCollidingMarkers, markerConfigurations,
    mem_sigma, mem_filter, and_assoc]

theorem shiftBack_zero (M : Finset G) : shiftBack 0 M = M := by
  simp [shiftBack]

theorem card_zeroDifferenceMarkers_le (T : Finset G) (j u : ℕ) (huj : u ≤ j) :
    ((markerConfigurations T j u).filter (fun mc => mc.2.1 = 0)).card ≤
      2 ^ j * T.card ^ (2 * j - u) := by
  apply le_trans ?_ (card_sameTargetMarkerConfigurations_le T j u huj)
  apply card_le_card_of_injOn
    (fun mc : MarkerConfiguration G => (⟨mc.1, mc.2.2⟩ : Σ _M : Finset G, Finset G))
  · intro mc hmc
    obtain ⟨hmc, hd⟩ := mem_filter.mp hmc
    obtain ⟨hM, hdN⟩ := mem_sigma.mp hmc
    obtain ⟨_, hN⟩ := mem_sigma.mp hdN
    apply mem_sigma.mpr
    exact ⟨hM, by simpa only [hd, shiftBack_zero] using hN⟩
  · rintro ⟨M, d, N⟩ hmc ⟨M', d', N'⟩ hmc' h
    have hd : d = 0 := (mem_filter.mp hmc).2
    have hd' : d' = 0 := (mem_filter.mp hmc').2
    have hM : M = M' := congrArg Sigma.fst h
    have hN : N = N' := congrArg (fun q : Σ _M : Finset G, Finset G => q.2) h
    subst d
    subst d'
    subst M'
    subst N'
    rfl

end PairCounting

section ExpectedOverlap

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def ordinaryPairBound (z m c j u R : ℕ) : ℕ :=
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * (z * R ^ (2 * c))

def collisionPairBound (a z m c j u R J : ℕ) : ℕ :=
  (2 ^ j * m ^ (2 * j - u)) * (z * R ^ (2 * c)) +
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * (m * J * R ^ (2 * c)) +
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * ((2 * j) * a * R ^ (2 * c)) +
  (2 * j ^ 2 * 2 ^ j * m ^ (2 * j - u)) * (z * R ^ (2 * c))

def sourceCollisionOverlaps (A T Z : Finset G) (c j u : ℕ) :
    Finset (SourceWitness G × SourceWitness G) :=
  (overlapPairs A T Z c j u).filter
    (fun wv => ¬ Disjoint (sourceSupport wv.1) (sourceSupport wv.2))

theorem card_sourceCollisionOverlaps_le (A T Z : Finset G) (c j u R J : ℕ)
    (hu : 0 < u) (huj : u ≤ j) (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J) :
    (sourceCollisionOverlaps A T Z c j u).card ≤
      collisionPairBound A.card Z.card T.card c j u R J := by
  classical
  let C := markerConfigurations T j u
  let F (m : MarkerConfiguration G) := forcingPairs A T Z c m.2.1
  let zero := C.filter fun m => m.2.1 = 0
  let forced (m : MarkerConfiguration G) := if m.2.1 = 0 then ∅ else forcedCollisionPairs A T Z c m.2.1
  let cross (m : MarkerConfiguration G) := crossForcingMarkerPairs A T Z m.1 m.2.2 c m.2.1
  let markers := collidingMarkerConfigurations T j u
  let codes := zero.sigma F ∪ C.sigma forced ∪ C.sigma cross ∪ markers.sigma F
  have lift (p : SourceWitness G × SourceWitness G) (hp : p ∈ sourceCollisionOverlaps A T Z c j u) :
      pairEncoding p ∈ codes := by
    obtain ⟨hp,hcoll⟩ := mem_filter.mp hp
    obtain ⟨hm,hf⟩ := mem_sigma.mp (pairEncoding_mem A T Z c j u hu p hp)
    let m := (pairEncoding p).1
    let f := (pairEncoding p).2
    change m ∈ C at hm
    change f ∈ F m at hf
    change (⟨m,f⟩ : Σ _ : MarkerConfiguration G, SourceWitness G) ∈ codes
    simp only [codes, mem_union, mem_sigma]
    by_cases hz : m.2.1 = 0
    · exact Or.inl (Or.inl (Or.inl ⟨mem_filter.mpr ⟨hm,hz⟩,hf⟩))
    obtain ⟨s,hs,ht⟩ := Finset.not_disjoint_iff.mp hcoll
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · refine Or.inl (Or.inl (Or.inr ⟨hm,?_⟩))
      dsimp only [forced]
      rw [if_neg hz]
      exact mem_filter.mpr ⟨hf,s,mem_inter.mpr ⟨hs,ht⟩⟩
    · exact Or.inl (Or.inr ⟨hm,mem_filter.mpr ⟨hf,Or.inl ⟨s,mem_inter.mpr ⟨hs,ht⟩⟩⟩⟩)
    · exact Or.inl (Or.inr ⟨hm,mem_filter.mpr ⟨hf,Or.inr ⟨s,mem_inter.mpr ⟨ht,hs⟩⟩⟩⟩)
    · exact Or.inr ⟨(mem_collidingMarkerConfigurations ..).mpr ⟨hm,s,mem_inter.mpr ⟨hs,ht⟩⟩,hf⟩
  have fibers (C' : Finset (MarkerConfiguration G)) (F' : MarkerConfiguration G → Finset (SourceWitness G))
      {a b : ℕ} (ha : C'.card ≤ a) (hb : ∀ m ∈ C', (F' m).card ≤ b) :
      (C'.sigma F').card ≤ a*b := (card_sigma_bound _ _ hb).trans (Nat.mul_le_mul_right _ ha)
  have hF (m : MarkerConfiguration G) : (F m).card ≤ Z.card*R^(2*c) :=
    card_forcingPairs_le A T Z c R m.2.1 hR
  have hC := card_markerConfigurations_le T j u huj
  have hz := fibers zero F (card_zeroDifferenceMarkers_le T j u huj) (fun m _ => hF m)
  have hm := fibers markers F (card_collidingMarkerConfigurations_le T j u huj) (fun m _ => hF m)
  have hf := fibers C forced hC (b:=T.card*J*R^(2*c)) <| by
    intro m _
    dsimp only [forced]
    split_ifs with h
    · simp
    · exact card_forcedCollisionPairs_le A T Z c R J hR hcode _ h
  have hx := fibers C cross hC (b:=(2*j)*A.card*R^(2*c)) <| by
    intro m h
    obtain ⟨hM,hdN⟩ := mem_sigma.mp h
    obtain ⟨_,hN⟩ := mem_sigma.mp hdN
    simpa only [cross,(mem_powersetCard.mp hM).2,((mem_intersectionFamily ..).mp hN).2.1,← two_mul]
      using card_crossForcingMarkerPairs_le A T Z m.1 m.2.2 c R hR m.2.1
  refine (card_le_card_of_injOn pairEncoding lift pairEncoding_injective.injOn).trans ?_
  unfold codes collisionPairBound
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hz hf)) hx)) hm)

theorem card_physical_union (A T Z : Finset G) (c j u : ℕ)
    (wv : SourceWitness G × SourceWitness G) (hwv : wv ∈ overlapPairs A T Z c j u) :
    (inputSupport wv.1 ∪ inputSupport wv.2).card = 2 * j - u := by
  obtain ⟨hwv, hinter⟩ := mem_filter.mp hwv
  obtain ⟨hw, hv⟩ := mem_product.mp hwv
  have hwj := card_inputSupport A T Z c j wv.1 hw
  have hvj := card_inputSupport A T Z c j wv.2 hv
  have hc := Finset.card_union_add_card_inter (inputSupport wv.1) (inputSupport wv.2)
  omega

theorem sum_pairs_by_positive_overlap (A T Z : Finset G) (c j : ℕ)
    (f : (SourceWitness G × SourceWitness G) → ℝ) :
    (∑ wv ∈ (sourceWitnesses A T Z c j).product (sourceWitnesses A T Z c j),
      if Disjoint (inputSupport wv.1) (inputSupport wv.2) then 0 else f wv) =
      ∑ u ∈ Finset.Icc 1 j, ∑ wv ∈ overlapPairs A T Z c j u, f wv := by
  classical
  unfold overlapPairs
  rw [Finset.sum_fiberwise_eq_sum_filter, sum_filter]
  apply sum_congr rfl
  intro wv hwv
  obtain ⟨hw, _⟩ := mem_product.mp hwv
  have hle : (inputSupport wv.1 ∩ inputSupport wv.2).card ≤ j := by
    calc
      _ ≤ (inputSupport wv.1).card := card_le_card Finset.inter_subset_left
      _ = j := card_inputSupport A T Z c j _ hw
  by_cases hdis : Disjoint (inputSupport wv.1) (inputSupport wv.2)
  · have hzero := Finset.disjoint_iff_inter_eq_empty.mp hdis
    simp [hdis, hzero]
  · obtain ⟨t, ht, ht'⟩ := Finset.not_disjoint_iff.mp hdis
    have hpos := card_pos.mpr ⟨t, mem_inter.mpr ⟨ht, ht'⟩⟩
    have hmem : (inputSupport wv.1 ∩ inputSupport wv.2).card ∈ Finset.Icc 1 j :=
      mem_Icc.mpr ⟨hpos, hle⟩
    simp only [hdis, hmem, ite_false, ite_true]

noncomputable def pairSourceTerm (θ K ρ : ℝ) (c j : ℕ)
    (wv : SourceWitness G × SourceWitness G) : ℝ :=
  ((K / θ ^ (c + j)) ^ 2 * ρ ^ (inputSupport wv.1 ∪ inputSupport wv.2).card) *
    θ ^ (sourceSupport wv.1 ∪ sourceSupport wv.2).card

theorem bernoulliMean_overlapMajorizer_eq_spectrum (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) :
    bernoulliMean T θ (overlapMajorizer A T Z c j θ K ρ) =
      ∑ u ∈ Finset.Icc 1 j, ∑ wv ∈ overlapPairs A T Z c j u, pairSourceTerm θ K ρ c j wv := by
  rw [← sum_pairs_by_positive_overlap, bernoulliMean_overlapMajorizer,
    Finset.product_eq_sprod, sum_product]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  by_cases hdis : Disjoint (inputSupport w) (inputSupport v) <;>
    simp [overlapPairWeight, pairSourceTerm, hdis]

theorem pairSourceTerm_le (A T Z : Finset G) (c j u : ℕ)
    {θ ρ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hρ : 0 ≤ ρ) (K : ℝ)
    (wv : SourceWitness G × SourceWitness G) (hwv : wv ∈ overlapPairs A T Z c j u) :
    pairSourceTerm θ K ρ c j wv ≤ (K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u) := by
  unfold pairSourceTerm
  rw [card_physical_union A T Z c j u wv hwv]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg hρ _))
    (pow_le_one₀ hθ hθ1)

theorem pairSourceTerm_of_disjoint (A T Z : Finset G) (c j u : ℕ)
    {θ : ℝ} (hθ : θ ≠ 0) (K ρ : ℝ)
    (wv : SourceWitness G × SourceWitness G) (hwv : wv ∈ overlapPairs A T Z c j u)
    (hdis : Disjoint (sourceSupport wv.1) (sourceSupport wv.2)) :
    pairSourceTerm θ K ρ c j wv = K ^ 2 * ρ ^ (2 * j - u) := by
  obtain ⟨hw, hv⟩ := mem_product.mp (mem_filter.mp hwv).1
  unfold pairSourceTerm
  rw [card_physical_union A T Z c j u wv hwv, Finset.card_union_of_disjoint hdis,
    card_sourceSupport A T Z c j wv.1 hw, card_sourceSupport A T Z c j wv.2 hv, pow_add]
  field_simp
  simp only [pow_add, pow_two]
  ring

private theorem sum_le_card_add_card_filter {ι : Type v} (I : Finset ι)
    (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (hclean : ∀ i ∈ I, ¬ P i → f i ≤ a) (hbad : ∀ i ∈ I, P i → f i ≤ b) :
    (∑ i ∈ I, f i) ≤ (I.card : ℝ) * a + ((I.filter P).card : ℝ) * b := by
  calc
    _ ≤ ∑ i ∈ I, (a + (if P i then b else 0)) := by
      apply sum_le_sum
      intro i hi
      by_cases hP : P i
      · rw [if_pos hP]
        exact (hbad i hi hP).trans (le_add_of_nonneg_left ha)
      · rw [if_neg hP, add_zero]
        exact hclean i hi hP
    _ = _ := by rw [Finset.sum_add_distrib, ← sum_filter]; simp

theorem sum_pairSourceTerm_le (A T Z : Finset G) (c j u R J : ℕ)
    (hu : 0 < u) (huj : u ≤ j) (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    {θ ρ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 ≤ ρ) (K : ℝ) :
    (∑ wv ∈ overlapPairs A T Z c j u, pairSourceTerm θ K ρ c j wv) ≤
      ((ordinaryPairBound Z.card T.card c j u R : ℝ) * K ^ 2 +
        (collisionPairBound A.card Z.card T.card c j u R J : ℝ) *
          (K / θ ^ (c + j)) ^ 2) * ρ ^ (2 * j - u) := by
  classical
  have hclean : 0 ≤ K ^ 2 * ρ ^ (2 * j - u) := mul_nonneg (sq_nonneg _) (pow_nonneg hρ _)
  have hbad : 0 ≤ (K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg hρ _)
  have hsum := sum_le_card_add_card_filter (overlapPairs A T Z c j u)
    (fun wv => ¬ Disjoint (sourceSupport wv.1) (sourceSupport wv.2))
    (pairSourceTerm θ K ρ c j) (K ^ 2 * ρ ^ (2 * j - u))
    ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) hclean
    (fun wv hwv hdis => (pairSourceTerm_of_disjoint A T Z c j u hθ.ne' K ρ wv hwv
      (not_not.mp hdis)).le)
    (fun wv hwv _ => pairSourceTerm_le A T Z c j u hθ.le hθ1 hρ K wv hwv)
  calc
    _ ≤ (overlapPairs A T Z c j u).card * (K ^ 2 * ρ ^ (2 * j - u)) +
        (sourceCollisionOverlaps A T Z c j u).card *
          ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) := hsum
    _ ≤ (ordinaryPairBound Z.card T.card c j u R : ℝ) * (K ^ 2 * ρ ^ (2 * j - u)) +
        (collisionPairBound A.card Z.card T.card c j u R J : ℝ) *
          ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ hclean
        exact_mod_cast card_overlapPairs_le A T Z c j u R hu huj hR
      · apply mul_le_mul_of_nonneg_right _ hbad
        exact_mod_cast card_sourceCollisionOverlaps_le A T Z c j u R J hu huj hR hcode
    _ = _ := by ring

theorem bernoulliMean_overlapMajorizer_le_sum (A T Z : Finset G) (c j R J : ℕ)
    (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    {θ ρ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 ≤ ρ) (K : ℝ) :
    bernoulliMean T θ (overlapMajorizer A T Z c j θ K ρ) ≤
      ∑ u ∈ Finset.Icc 1 j,
        ((ordinaryPairBound Z.card T.card c j u R : ℝ) * K ^ 2 +
          (collisionPairBound A.card Z.card T.card c j u R J : ℝ) *
            (K / θ ^ (c + j)) ^ 2) * ρ ^ (2 * j - u) := by
  rw [bernoulliMean_overlapMajorizer_eq_spectrum]
  apply sum_le_sum
  intro u hu
  exact sum_pairSourceTerm_le A T Z c j u R J (mem_Icc.mp hu).1
    (mem_Icc.mp hu).2 hR hcode hθ hθ1 hρ K

noncomputable def overlapExpectationBound (a z m c j R J : ℕ) (θ K ρ : ℝ) : ℝ :=
  K ^ 2 * (R : ℝ) ^ (2 * c) * (2 : ℝ) ^ j *
    (∑ u ∈ Finset.Icc 1 j, ((m : ℝ) * ρ) ^ (2 * j - u)) *
    ((j : ℝ) * z * m + (θ ^ (c + j))⁻¹ ^ 2 *
      ((j : ℝ) * (m : ℝ) ^ 2 * J + 2 * (j : ℝ) ^ 2 * a * m +
        (2 * (j : ℝ) ^ 2 + 1) * z))

theorem overlap_count_bound_algebra (a z m c j u R J : ℕ) (θ K ρ : ℝ) :
    ((ordinaryPairBound z m c j u R : ℝ) * K ^ 2 +
      (collisionPairBound a z m c j u R J : ℝ) * (K / θ ^ (c + j)) ^ 2) *
        ρ ^ (2 * j - u) =
      K ^ 2 * (R : ℝ) ^ (2 * c) * (2 : ℝ) ^ j * ((m : ℝ) * ρ) ^ (2 * j - u) *
        ((j : ℝ) * z * m + (θ ^ (c + j))⁻¹ ^ 2 *
          ((j : ℝ) * (m : ℝ) ^ 2 * J + 2 * (j : ℝ) ^ 2 * a * m +
            (2 * (j : ℝ) ^ 2 + 1) * z)) := by
  simp only [ordinaryPairBound, collisionPairBound, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_pow, div_eq_mul_inv]
  ring

theorem bernoulliMean_overlapMajorizer_le (A T Z : Finset G) (c j R J : ℕ)
    (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    {θ ρ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 ≤ ρ) (K : ℝ) :
    bernoulliMean T θ (overlapMajorizer A T Z c j θ K ρ) ≤
      overlapExpectationBound A.card Z.card T.card c j R J θ K ρ := by
  apply (bernoulliMean_overlapMajorizer_le_sum A T Z c j R J hR hcode hθ hθ1 hρ K).trans_eq
  simp_rw [overlap_count_bound_algebra]
  unfold overlapExpectationBound
  rw [Finset.mul_sum, Finset.sum_mul]

end ExpectedOverlap

section DensityMonotonicity

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem meanMajorizer_mono_density (A T Z : Finset G) (c j : ℕ)
    {θ K ρ ρ' : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ')
    (S : Finset G) :
    meanMajorizer A T Z c j θ K ρ S ≤ meanMajorizer A T Z c j θ K ρ' S := by
  unfold meanMajorizer containmentSum
  apply sum_le_sum
  intro w _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρ' j)
      (div_nonneg hK (pow_nonneg hθ _))
  · exact le_rfl

theorem overlapMajorizer_mono_density (A T Z : Finset G) (c j : ℕ)
    (θ K : ℝ) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') (S : Finset G) :
    overlapMajorizer A T Z c j θ K ρ S ≤ overlapMajorizer A T Z c j θ K ρ' S := by
  unfold overlapMajorizer containmentSum
  apply sum_le_sum
  intro wv _
  split_ifs
  · dsimp only [overlapPairWeight]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρ' _) (sq_nonneg _)
  · exact le_rfl

theorem actual_weightedOverlap_le_guard (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (hPV : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) → ℝ)
    {θ K ρ ρmax D : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρmax)
    (hlabel : WitnessLabels I P V S Z c j)
    (hweight : ∀ i ∈ I, 0 ≤ weight i ∧ weight i ≤ K / θ ^ (c + j))
    (hguard : overlapMajorizer A T Z c j θ K ρmax S ≤ D) :
    WeightedCleanup.weightedOverlap I Prod.snd weight ρ ≤ D :=
  (actual_weightedOverlap_le_majorizer A T Z P V S c j hPA hST hPV I weight
    hθ hK hρ hlabel hweight).trans
      ((overlapMajorizer_mono_density A T Z c j θ K hρ hρmax S).trans hguard)

theorem actual_bernoulliMean_le_guard (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (hPV : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) → ℝ)
    {θ K ρ ρmax M : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρmax)
    (hlabel : WitnessLabels I P V S Z c j)
    (hweight : ∀ i ∈ I, weight i ≤ K / θ ^ (c + j))
    (hguard : meanMajorizer A T Z c j θ K ρmax S ≤ M) :
    bernoulliMean V ρ (containmentSum I Prod.snd weight) ≤ M :=
  (actual_bernoulliMean_le_majorizer A T Z P V S c j hPA hST hPV I weight
    hθ hK hρ hlabel hweight).trans
      ((meanMajorizer_mono_density A T Z c j hθ hK hρ hρmax S).trans hguard)

end DensityMonotonicity

section CommonSourceEvent

open scoped Classical

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem meanMajorizer_failure_le (A T Z : Finset G) (c j R : ℕ)
    (hR : RowCap A T Z R)
    {θ K ρ M : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hM : 0 < M) :
    bernoulliMean T θ (fun S => if M < meanMajorizer A T Z c j θ K ρ S then 1 else 0) ≤
      ((Z.card : ℝ) * (R : ℝ) ^ c * K * ((T.card : ℝ) * ρ) ^ j) / M := by
  apply (le_div_iff₀ hM).mpr
  have hm := RichStar.source_markov T hθ.le hθ1 (meanMajorizer A T Z c j θ K ρ) M
    (fun S _ => meanMajorizer_nonneg A T Z c j hθ.le hK hρ S)
  simpa only [mul_comm] using hm.trans
    (bernoulliMean_meanMajorizer_le A T Z c j R hR hθ.ne' hK hρ)

theorem overlapMajorizer_failure_le (A T Z : Finset G) (c j R J : ℕ)
    (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    {θ ρ D : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 ≤ ρ) (hD : 0 < D) (K : ℝ) :
    bernoulliMean T θ (fun S => if D < overlapMajorizer A T Z c j θ K ρ S then 1 else 0) ≤
      overlapExpectationBound A.card Z.card T.card c j R J θ K ρ / D := by
  apply (le_div_iff₀ hD).mpr
  have hm := RichStar.source_markov T hθ.le hθ1 (overlapMajorizer A T Z c j θ K ρ) D
    (fun S _ => overlapMajorizer_nonneg A T Z c j θ K hρ S)
  simpa only [mul_comm] using hm.trans
    (bernoulliMean_overlapMajorizer_le A T Z c j R J hR hcode hθ hθ1 hρ K)

def guardFailure (A T Z : Finset G) (blocks : Finset (ℕ × ℕ))
    (θ K ρ M D : ℝ) (S : Finset G) : Prop :=
  ∃ b ∈ blocks, M < meanMajorizer A T Z b.1 b.2 θ K ρ S ∨
    D < overlapMajorizer A T Z b.1 b.2 θ K ρ S

theorem guardFailure_probability_le (A T Z : Finset G) (blocks : Finset (ℕ × ℕ))
    (R J : ℕ) (hR : RowCap A T Z R)
    (hcode : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    {θ K ρ M D : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hM : 0 < M) (hD : 0 < D) :
    bernoulliMean T θ (fun S => if guardFailure A T Z blocks θ K ρ M D S then 1 else 0) ≤
      ∑ b ∈ blocks,
        (((Z.card : ℝ) * (R : ℝ) ^ b.1 * K * ((T.card : ℝ) * ρ) ^ b.2) / M +
          overlapExpectationBound A.card Z.card T.card b.1 b.2 R J θ K ρ / D) := by
  classical
  let f (b : ℕ × ℕ) (S : Finset G) : ℝ :=
    (if M < meanMajorizer A T Z b.1 b.2 θ K ρ S then 1 else 0) +
      (if D < overlapMajorizer A T Z b.1 b.2 θ K ρ S then 1 else 0)
  have hf (b : ℕ × ℕ) (S : Finset G) : 0 ≤ f b S := by
    dsimp [f]
    split_ifs <;> norm_num
  have hpoint (S : Finset G) (_hS : S ⊆ T) :
      (if guardFailure A T Z blocks θ K ρ M D S then 1 else 0) ≤ ∑ b ∈ blocks, f b S := by
    by_cases hfail : guardFailure A T Z blocks θ K ρ M D S
    · rw [if_pos hfail]
      obtain ⟨b, hb, hbad⟩ := hfail
      have hone : 1 ≤ f b S := by
        rcases hbad with hbad | hbad
        · simp only [f, if_pos hbad]
          split_ifs <;> norm_num
        · simp only [f, if_pos hbad]
          split_ifs <;> norm_num
      exact hone.trans (Finset.single_le_sum (fun a _ => hf a S) hb)
    · rw [if_neg hfail]
      exact sum_nonneg (fun b _ => hf b S)
  calc
    _ ≤ bernoulliMean T θ (fun S => ∑ b ∈ blocks, f b S) :=
      bernoulliMean_mono T hθ.le hθ1 hpoint
    _ = ∑ b ∈ blocks, bernoulliMean T θ (f b) := bernoulliMean_sum T θ blocks f
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      change bernoulliMean T θ (fun S =>
        (if M < meanMajorizer A T Z b.1 b.2 θ K ρ S then 1 else 0) +
          (if D < overlapMajorizer A T Z b.1 b.2 θ K ρ S then 1 else 0)) ≤ _
      rw [bernoulliMean_add]
      exact add_le_add (meanMajorizer_failure_le A T Z b.1 b.2 R hR hθ hθ1 hK hρ hM)
        (overlapMajorizer_failure_le A T Z b.1 b.2 R J hR hcode hθ hθ1 hρ hD K)

end CommonSourceEvent

end Green39Submission.OverlapGuards

end

end

end
section
open Finset (card_univ mem_filter mem_sdiff mem_union mem_union_left mem_union_right mem_univ
  range sum_filter sum_le_sum)
section
section

namespace Green39Submission.ForcedParity

open scoped BigOperators Pointwise Classical

open DescriptorPrior SourceCanonicalMask

section FinitePairing

variable {α : Type*}

theorem even_card_of_fixedPointFree_involution (F : Finset α) (f : α → α)
    (hmem : ∀ a ∈ F, f a ∈ F)
    (hinv : ∀ a ∈ F, f (f a) = a)
    (hfree : ∀ a ∈ F, f a ≠ a) : Even F.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa using Finset.sum_involution (s := F) (f := fun _ => (1 : ZMod 2))
    (fun a _ => f a) (fun _ _ => by decide) (fun a ha _ => hfree a ha) hmem hinv

end FinitePairing

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem alias_eq_mate_difference {G : Type*} [AddCommGroup G] (x t q : G) : t + q - x = q - (x - t) := by
  abel

theorem mate_forced_of_not_external
    (d : SourceDescriptor G) {x t q : G}
    (hx : x ∉ externalTargets d)
    (ht : t ∈ forcedSources d x) (hq : q ∈ d.2.2.2)
    (hD : t + q - x ∈ d.1) :
    q ∈ forcedSources d x := by
  apply (mem_forcedSources d x q).mpr
  refine ⟨hq, ?_⟩
  by_contra hnot
  apply hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, t, ht, q, hq, ?_, hnot⟩
  rwa [← alias_eq_mate_difference]

theorem exists_forced_mate
    (d : SourceDescriptor G)
    (hF : sourceForcedSet d ⊆ sourceForbidden d) {x t : G}
    (hx : x ∉ externalTargets d)
    (ht : t ∈ forcedSources d x) :
    ∃ q ∈ forcedSources d x, t + q - x ∈ d.1 := by
  have hxt := hF ((mem_forcedSources d x t).mp ht).2
  obtain ⟨q, hq, e, he, heq⟩ := Finset.mem_sub.mp hxt
  have hcenter : q - (x - t) ∈ d.1 := by
    have hidentity : q - (x - t) = e := by rw [← heq]; abel
    rwa [hidentity]
  have halias : t + q - x ∈ d.1 := by
    rwa [alias_eq_mate_difference]
  exact ⟨q, mate_forced_of_not_external d hx ht hq halias, halias⟩

theorem no_forced_loop
    (d : SourceDescriptor G) {x t : G}
    (hx : x ∉ badTargets d)
    (ht : t ∈ forcedSources d x) : t + t - x ∉ d.1 := by
  intro hloop
  apply hx
  exact mem_union_left _
    (mem_filter.mpr ⟨mem_univ _, t, ht, hloop⟩)

theorem forced_mate_unique
    (d : SourceDescriptor G) {x t q r : G}
    (hx : x ∉ badTargets d)
    (ht : t ∈ forcedSources d x)
    (hq : q ∈ forcedSources d x)
    (hr : r ∈ forcedSources d x)
    (htq : t + q - x ∈ d.1) (htr : t + r - x ∈ d.1) : q = r := by
  by_contra hqr
  have htne_q : t ≠ q := by
    intro h
    apply no_forced_loop d hx ht
    simpa only [← h] using htq
  have htne_r : t ≠ r := by
    intro h
    apply no_forced_loop d hx ht
    simpa only [← h] using htr
  apply hx
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, t, ht, q, hq, r, hr, htne_q, htne_r, hqr, htq, htr⟩)

theorem existsUnique_forced_mate
    (d : SourceDescriptor G)
    (hF : sourceForcedSet d ⊆ sourceForbidden d) {x t : G}
    (hx : x ∉ badTargets d ∪ externalTargets d)
    (ht : t ∈ forcedSources d x) :
    ∃! q, q ∈ forcedSources d x ∧ t + q - x ∈ d.1 := by
  have hbad : x ∉ badTargets d :=
    fun h => hx (mem_union_left _ h)
  have hext : x ∉ externalTargets d :=
    fun h => hx (mem_union_right _ h)
  obtain ⟨q, hq, hD⟩ := exists_forced_mate d hF hext ht
  refine ⟨q, ⟨hq, hD⟩, ?_⟩
  intro r hr
  exact forced_mate_unique d hbad ht hr.1 hq hr.2 hD

theorem forced_source_pairing
    (d : SourceDescriptor G)
    (hF : sourceForcedSet d ⊆ sourceForbidden d) (x : G)
    (hx : x ∉ badTargets d ∪ externalTargets d) :
    ∃ mate : forcedSources d x → forcedSources d x,
      Function.Involutive mate ∧ ∀ t, mate t ≠ t := by
  classical
  have hex (t : forcedSources d x) :
      ∃! q : forcedSources d x, (t : G) + (q : G) - x ∈ d.1 := by
    obtain ⟨q, hq, hu⟩ := existsUnique_forced_mate d hF hx t.property
    refine ⟨⟨q, hq.1⟩, hq.2, ?_⟩
    intro r hr
    apply Subtype.ext
    exact hu r.val ⟨r.property, hr⟩
  let mate : forcedSources d x → forcedSources d x :=
    fun t => Classical.choose (hex t).exists
  have hmate (t : forcedSources d x) :
      (t : G) + (mate t : G) - x ∈ d.1 := Classical.choose_spec (hex t).exists
  refine ⟨mate, ?_, ?_⟩
  · intro t
    exact (hex (mate t)).unique (hmate (mate t)) (by simpa only [add_comm] using hmate t)
  · intro t hfix
    have h := hmate t
    rw [hfix] at h
    exact no_forced_loop d (fun hbad => hx (mem_union_left _ hbad)) t.property h

theorem even_sourceForcedCount
    (d : SourceDescriptor G)
    (hF : sourceForcedSet d ⊆ sourceForbidden d) (x : G)
    (hx : x ∉ badTargets d ∪ externalTargets d) :
    Even (sourceForcedCount d x) := by
  obtain ⟨mate, hinv, hfree⟩ := forced_source_pairing d hF x hx
  have heven := even_card_of_fixedPointFree_involution
    (Finset.univ : Finset (forcedSources d x)) mate
    (fun _ _ => mem_univ _) (fun t _ => hinv t) (fun t _ => hfree t)
  rw [← card_forcedSources d x]
  simpa only [card_univ, Fintype.card_coe] using heven

theorem forced_subset_forbidden_protectedInputs {G : Type*} [AddCommGroup G] [DecidableEq G] (A E0 S D : Finset G) :
    sourceForcedSet (D, E0, protectedInputs A E0 S D, S) ⊆
      sourceForbidden (D, E0, protectedInputs A E0 S D, S) := by
  change sourceForcedSet (D, E0, protectedInputs A E0 S D, S) ⊆ S - D
  rw [sourceForcedSet_protectedInputs]
  exact Finset.inter_subset_right

theorem even_sourceForcedCount_protectedInputs (A E0 S D : Finset G) (x : G)
    (hx : x ∉
      badTargets (D, E0, protectedInputs A E0 S D, S) ∪
      externalTargets (D, E0, protectedInputs A E0 S D, S)) :
    Even (sourceForcedCount (D, E0, protectedInputs A E0 S D, S) x) :=
  even_sourceForcedCount _ (forced_subset_forbidden_protectedInputs A E0 S D) x hx

theorem badTargets_subset_parent
    (d : SourceDescriptor G) {A T : Finset G}
    (hFA : sourceForcedSet d ⊆ A) (hST : d.2.2.2 ⊆ T) :
    badTargets d ⊆
      RichStarGeometry.loopTargets A T d.1 ∪ RichStarGeometry.wedgeTargets A T d.1 := by
  intro x hx
  rcases mem_union.mp hx with hloop | hwedge
  · obtain ⟨t, ht, hD⟩ := (mem_filter.mp hloop).2
    obtain ⟨htS, hxt⟩ := (mem_forcedSources d x t).mp ht
    exact mem_union_left _
      (mem_filter.mpr ⟨mem_univ _, t, hST htS, hFA hxt, hD⟩)
  · obtain ⟨t, ht, q, hq, r, hr, _htq, _htr, hqr, hDq, hDr⟩ :=
      (mem_filter.mp hwedge).2
    obtain ⟨htS, hxt⟩ := (mem_forcedSources d x t).mp ht
    obtain ⟨hqS, hxq⟩ := (mem_forcedSources d x q).mp hq
    obtain ⟨hrS, hxr⟩ := (mem_forcedSources d x r).mp hr
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _, t, hST htS, hFA hxt, q, hST hqS, hFA hxq,
      r, hST hrS, hFA hxr, hqr, ?_, ?_⟩
    · simpa only [RichStarGeometry.InternalAlias, add_comm] using hDq
    · simpa only [RichStarGeometry.InternalAlias, add_comm] using hDr

theorem card_badTargets_le
    (d : SourceDescriptor G) {A T : Finset G} {K J : ℕ}
    (hFA : sourceForcedSet d ⊆ A) (hST : d.2.2.2 ⊆ T)
    (hK : ∀ t ∈ T, representationCount A d.1 t ≤ K)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J) :
    (badTargets d).card ≤ (T.card * K) * (1 + d.1.card * J) := by
  apply (Finset.card_le_card (badTargets_subset_parent d hFA hST)).trans
  apply RichStarGeometry.card_badAliasTargets_le hK
  intro e₁ _he₁ e₂ _he₂ hne
  exact CodegreeMultiplicity.filtered_common_target_card_le_codegree hJ T hne

theorem card_badTargets_protectedInputs_le
    (A E0 S T D : Finset G) {K J : ℕ} (hST : S ⊆ T)
    (hK : ∀ t ∈ T, representationCount (A \ E0) D t ≤ K)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J) :
    (badTargets (D, E0, protectedInputs A E0 S D, S)).card ≤
      (T.card * K) * (1 + D.card * J) := by
  apply card_badTargets_le _ (A := A \ E0) (T := T) ?_ hST hK
    (CodegreeMultiplicity.nonzeroCodegreeBound_mono_input Finset.sdiff_subset hJ)
  rw [sourceForcedSet_protectedInputs]
  exact Finset.inter_subset_left

theorem sourceForcedCount_ne_zero_iff_mem_sumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (d : SourceDescriptor G) (x : G) :
    sourceForcedCount d x ≠ 0 ↔ x ∈ sourceForcedSet d + d.2.2.2 := by
  exact (not_congr representationCount_eq_zero_iff).trans not_not

theorem forced_targets_eq_sumset
    (d : SourceDescriptor G) :
    Finset.univ.filter (fun x => sourceForcedCount d x ≠ 0) =
      sourceForcedSet d + d.2.2.2 := by
  ext x
  simp only [mem_filter, mem_univ, true_and,
    sourceForcedCount_ne_zero_iff_mem_sumset]

theorem card_forced_targets_le
    (d : SourceDescriptor G) :
    (Finset.univ.filter (fun x => sourceForcedCount d x ≠ 0)).card ≤
      (sourceForcedSet d).card * d.2.2.2.card := by
  rw [forced_targets_eq_sumset]
  exact Finset.card_add_le

end Green39Submission.ForcedParity

end

section

noncomputable section

namespace Green39Submission

namespace ConditionalMean

open scoped BigOperators

open DescriptorPrior SourceCanonicalMask ProtectedScores HypergeometricCalibration

universe u

section Descriptor

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

def externalFactor (d : SourceDescriptor G)
    (L : ℕ) (θ : ℝ) (x : G) : ℝ :=
  if sourceForcedCount d x ≤ L then (θ⁻¹) ^ (sourceForcedCount d x) else 0

def externalWeightOutside (d : SourceDescriptor G)
    (Y : Finset G) (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ x ∈ externalTargets d \ Y, externalFactor d L θ x

theorem externalFactor_nonneg {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SourceDescriptor G)
    (L : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (x : G) : 0 ≤ externalFactor d L θ x := by
  unfold externalFactor
  split_ifs <;> positivity

def zeroTargets (d : SourceDescriptor G) (Y : Finset G) :
    Finset G := by
  classical
  exact Finset.univ.filter (fun x => x ∉ Y ∪ badTargets d ∧ sourceForcedCount d x = 0)

def forcedTargets (d : SourceDescriptor G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => sourceForcedCount d x ≠ 0)

def rowValue (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SourceDescriptor G) (Y : Finset G) (x : G)
    (B : Finset G) : ℝ := by
  classical
  let c := sourceForcedCount d x
  exact if x ∈ Y ∪ badTargets d then -bound else
    if c ≤ L then ∑ j ∈ range (L - c + 1),
      (if x ∈ externalTargets d then min (ProtectedScores.shiftedCoeff a θ c j) 0
        else ProtectedScores.shiftedCoeff a θ c j) *
          ((rowInputs d x ∩ B).card.choose j : ℝ)
    else 0

def absoluteRow (a : ℕ → ℝ) (L : ℕ) (θ : ℝ)
    (d : SourceDescriptor G) (x : G) (B : Finset G) : ℝ :=
  if sourceForcedCount d x ≤ L then
    ∑ j ∈ range (L - sourceForcedCount d x + 1),
      |ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) j| *
        ((rowInputs d x ∩ B).card.choose j : ℝ)
  else 0

theorem maskedPolynomial_eq_sum_rowValue (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SourceDescriptor G) (Y B : Finset G) :
    maskedPolynomial a L θ bound d Y B = ∑ x : G, rowValue a L θ bound d Y x B := by
  classical
  rw [maskedPolynomial_eq_sum_rows]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ Y ∪ badTargets d
  · simp [rowValue, constantAt, signedWeight, hx]
  · simpa only [rowValue, constantAt, signedWeight, hx, if_false, Prod.fst, Prod.snd] using
      (constant_add_sum_nonemptyRankSubsets (rowInputs d x ∩ B) (sourceForcedCount d x) L
        (fun j => if x ∈ externalTargets d then
          min (ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) j) 0
          else ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) j))

theorem rowValue_mean_masked (a : ℕ → ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : SourceDescriptor G) (Y : Finset G) (x : G)
    (hprior : (sourcePrior k d).Nonempty) (hx : x ∈ Y ∪ badTargets d) :
    uniformMean (sourcePrior k d) (rowValue a L θ bound d Y x) = -bound := by
  have hf : rowValue a L θ bound d Y x = fun _ => -bound := by
    funext B
    simp [rowValue, hx]
  rw [hf, uniformMean_const _ hprior]

theorem rowValue_mean_ordinary (a : ℕ → ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : SourceDescriptor G) (Y : Finset G) (x : G)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    (hx : x ∉ Y ∪ badTargets d) (hext : x ∉ externalTargets d) :
    uniformMean (sourcePrior k d) (rowValue a L θ bound d Y x) =
      priorInterpolationMean a L θ (sourceForcedCount d x)
        (sourceFreeUniverse d).card (k - d.2.2.1.card) (rowInputs d x).card := by
  unfold rowValue
  simpa only [sourcePrior,hx, hext, if_false, ProtectedScores.shiftedInterpolation] using
    uniformMean_shiftedInterpolation (sourceFreeUniverse d) (rowInputs d x) _ L
      (sourceForcedCount d x) a θ (rowInputs_subset_free d x) hn

theorem absoluteRow_mean (a : ℕ → ℝ) (k L : ℕ) (θ : ℝ)
    (d : SourceDescriptor G) (x : G)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card) :
    uniformMean (sourcePrior k d) (absoluteRow a L θ d x) =
      absolutePriorMean a L θ (sourceForcedCount d x)
        (sourceFreeUniverse d).card (k - d.2.2.1.card) (rowInputs d x).card := by
  unfold absoluteRow
  by_cases hc : sourceForcedCount d x ≤ L
  · simpa only [sourcePrior, absolutePriorMean, hc, if_true,
      Finset.inter_comm] using
      (uniformMean_factorial_polynomial (sourceFreeUniverse d) (rowInputs d x)
        (k - d.2.2.1.card) (L - sourceForcedCount d x + 1)
        (fun j => |ProtectedScores.shiftedCoeff a θ (sourceForcedCount d x) j|)
        (rowInputs_subset_free d x) hn)
  · simp [absolutePriorMean, hc, uniformMean_zero]

theorem neg_absoluteRow_le_rowValue (a : ℕ → ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SourceDescriptor G) (Y : Finset G) (x : G)
    (hx : x ∉ Y ∪ badTargets d) (B : Finset G) :
    -absoluteRow a L θ d x B ≤ rowValue a L θ bound d Y x B := by
  classical
  unfold absoluteRow rowValue
  simp only [hx, if_false]
  by_cases hc : sourceForcedCount d x ≤ L
  · simp only [hc, if_true]
    rw [← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_min (neg_abs_le _) (neg_nonpos.mpr (abs_nonneg _))
    · exact neg_abs_le _
  · simp [hc]

theorem rowValue_mean_ge_external_loss (a : ℕ → ℝ) (k L : ℕ) {θ K : ℝ}
    (bound : ℝ) (d : SourceDescriptor G)
    (Y : Finset G) (x : G) (ha : ∀ j : ℕ, |a j| ≤ 1)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K)
    (htK : scaledParameter (sourceFreeUniverse d).card (k - d.2.2.1.card)
      (rowInputs d x).card θ ≤ K) (hx : x ∉ Y ∪ badTargets d) :
    -absoluteRowConstant L K * externalFactor d L θ x ≤
      uniformMean (sourcePrior k d) (rowValue a L θ bound d Y x) := by
  have h := uniformMean_mono (sourcePrior k d) _ _
    (fun B _ => neg_absoluteRow_le_rowValue a L θ bound d Y x hx B)
  rw [show uniformMean (sourcePrior k d) (fun B => -absoluteRow a L θ d x B) =
      -uniformMean (sourcePrior k d) (absoluteRow a L θ d x) by
        simp only [uniformMean, Finset.sum_neg_distrib, neg_div], absoluteRow_mean a k L θ d x hn] at h
  rw [neg_mul]
  exact (neg_le_neg (absolutePriorMean_le a L (sourceForcedCount d x) _ _ _ ha hn hθ hθ1 hK htK)).trans h

theorem sum_indicator {G : Type*} [DecidableEq G] [Fintype G] (S : Finset G) (b : ℝ) :
    (∑ x : G, if x ∈ S then b else 0) = b * (S.card : ℝ) := by
  classical
  have hf : (Finset.univ : Finset G).filter (fun x => x ∈ S) = S := by
    ext x
    simp
  rw [← sum_filter, hf]
  simp [nsmul_eq_mul, mul_comm]

theorem sum_external_indicator
    (d : SourceDescriptor G) (Y : Finset G)
    (L : ℕ) (θ : ℝ) :
    (∑ x : G, if x ∈ externalTargets d \ Y then externalFactor d L θ x else 0) =
      externalWeightOutside d Y L θ := by
  classical
  have hf : (Finset.univ : Finset G).filter
      (fun x => x ∈ externalTargets d \ Y) = externalTargets d \ Y := by
    ext x
    simp
  rw [← sum_filter, hf]
  rfl

theorem card_zeroTargets_complement
    (d : SourceDescriptor G) (Y : Finset G) :
    Fintype.card G ≤ (zeroTargets d Y).card + (Y ∪ badTargets d).card +
      (forcedTargets d).card := by
  classical
  have cover : Finset.univ ⊆ (zeroTargets d Y ∪ (Y ∪ badTargets d)) ∪ forcedTargets d := by
    intro x _
    simp only [zeroTargets, forcedTargets, mem_union, mem_filter, mem_univ,
      true_and] 
    tauto
  simpa only [card_univ] using (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem maskedPolynomial_mean_lower (a : ℕ → ℝ) (k L : ℕ) {θ K : ℝ}
    (bound μ : ℝ) (d : SourceDescriptor G) (Y : Finset G)
    (ha : ∀ j : ℕ, |a j| ≤ 1)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K)
    (htK : ∀ x : G, scaledParameter (sourceFreeUniverse d).card (k - d.2.2.1.card)
      (rowInputs d x).card θ ≤ K)
    (hOrdinary : ∀ x : G, x ∉ Y ∪ badTargets d → x ∉ externalTargets d →
      0 ≤ priorInterpolationMean a L θ (sourceForcedCount d x)
        (sourceFreeUniverse d).card (k - d.2.2.1.card) (rowInputs d x).card)
    (hZero : ∀ x : G, sourceForcedCount d x = 0 →
      μ ≤ priorInterpolationMean a L θ (sourceForcedCount d x)
        (sourceFreeUniverse d).card (k - d.2.2.1.card) (rowInputs d x).card) :
    μ * ((zeroTargets d Y).card : ℝ) - bound * ((Y ∪ badTargets d).card : ℝ) -
        absoluteRowConstant L K * externalWeightOutside d Y L θ ≤
      uniformMean (sourcePrior k d) (maskedPolynomial a L θ bound d Y) := by
  classical
  have hprior : (sourcePrior k d).Nonempty := exactSlice_nonempty.mpr hn
  have hC : 0 ≤ absoluteRowConstant L K := absoluteRowConstant_nonneg L (by linarith)
  have hrow (x : G) :
      (if x ∈ zeroTargets d Y then μ else 0) -
          (if x ∈ Y ∪ badTargets d then bound else 0) -
          absoluteRowConstant L K *
            (if x ∈ externalTargets d \ Y then externalFactor d L θ x else 0) ≤
        uniformMean (sourcePrior k d) (rowValue a L θ bound d Y x) := by
    by_cases hm : x ∈ Y ∪ badTargets d
    · have hz : x ∉ zeroTargets d Y := by
        intro hx
        exact (mem_filter.mp hx).2.1 hm
      rw [if_neg hz, if_pos hm, rowValue_mean_masked a k L θ bound d Y x hprior hm]
      have he : 0 ≤ if x ∈ externalTargets d \ Y then externalFactor d L θ x else 0 := by
        split_ifs
        · exact externalFactor_nonneg d L hθ.le x
        · exact le_rfl
      nlinarith [mul_nonneg hC he]
    · by_cases hext : x ∈ externalTargets d
      · have hcpos : 0 < sourceForcedCount d x := external_has_forced_count d x hext
        have hz : x ∉ zeroTargets d Y := by simp [zeroTargets, Nat.ne_of_gt hcpos]
        have hxY : x ∉ Y := fun hx => hm (mem_union_left _ hx)
        have he : x ∈ externalTargets d \ Y := mem_sdiff.mpr ⟨hext, hxY⟩
        rw [if_neg hz, if_neg hm, if_pos he]
        simpa only [sub_zero, zero_sub, neg_mul] using
          rowValue_mean_ge_external_loss a k L bound d Y x ha hn hθ hθ1 hK (htK x) hm
      · have he : x ∉ externalTargets d \ Y := fun hx => hext (mem_sdiff.mp hx).1
        rw [if_neg hm, if_neg he, mul_zero, sub_zero, sub_zero,
          rowValue_mean_ordinary a k L θ bound d Y x hn hm hext]
        by_cases hc : sourceForcedCount d x = 0
        · have hz : x ∈ zeroTargets d Y :=
            mem_filter.mpr ⟨mem_univ _, hm, hc⟩
          rw [if_pos hz]
          exact hZero x hc
        · have hz : x ∉ zeroTargets d Y := by simp [zeroTargets, hc]
          rw [if_neg hz]
          exact hOrdinary x hm hext
  have hsum := sum_le_sum (s:=Finset.univ) (fun x _ => hrow x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator, sum_external_indicator,
    ← uniformMean_sum] at hsum
  change _ ≤ uniformMean _ (fun B => maskedPolynomial a L θ bound d Y B)
  simpa only [maskedPolynomial_eq_sum_rowValue] using hsum

theorem maskedPolynomial_mean_quarter_of_rows (a : ℕ → ℝ) (k L : ℕ)
    {θ K base : ℝ} (bound : ℝ)
    (d : SourceDescriptor G) (Y : Finset G)
    (ha : ∀ j : ℕ, |a j| ≤ 1) (hbase : 0 ≤ base)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K)
    (htK : ∀ x : G, scaledParameter (sourceFreeUniverse d).card (k - d.2.2.1.card)
      (rowInputs d x).card θ ≤ K)
    (hOrdinary : ∀ x : G, x ∉ Y ∪ badTargets d → x ∉ externalTargets d →
      0 ≤ priorInterpolationMean a L θ (sourceForcedCount d x)
        (sourceFreeUniverse d).card (k - d.2.2.1.card) (rowInputs d x).card)
    (hZero : ∀ x : G, sourceForcedCount d x = 0 →
      base / 2 ≤ priorInterpolationMean a L θ (sourceForcedCount d x)
        (sourceFreeUniverse d).card (k - d.2.2.1.card) (rowInputs d x).card)
    (hExcluded : ((Y ∪ badTargets d).card : ℝ) + ((forcedTargets d).card : ℝ) ≤
      (Fintype.card G : ℝ) / 4)
    (hCost : bound * ((Y ∪ badTargets d).card : ℝ) +
      absoluteRowConstant L K * externalWeightOutside d Y L θ ≤
        base * (Fintype.card G : ℝ) / 8) :
    base * (Fintype.card G : ℝ) / 4 ≤
      uniformMean (sourcePrior k d) (maskedPolynomial a L θ bound d Y) := by
  have hcard : (Fintype.card G : ℝ) ≤ ((zeroTargets d Y).card : ℝ) +
      ((Y ∪ badTargets d).card : ℝ) + ((forcedTargets d).card : ℝ) := by
    exact_mod_cast card_zeroTargets_complement d Y
  have hzero : (3 / 4 : ℝ) * (Fintype.card G : ℝ) ≤ ((zeroTargets d Y).card : ℝ) := by
    linarith
  have hpositive := mul_le_mul_of_nonneg_left hzero (div_nonneg hbase (by norm_num : (0 : ℝ) ≤ 2))
  have hmean := maskedPolynomial_mean_lower a k L bound (base / 2) d Y ha hn
    hθ hθ1 hK htK hOrdinary hZero
  nlinarith

end Descriptor

end ConditionalMean

end Green39Submission

end

end

end

end
section
open Finset (mem_filter mem_inter mem_powersetCard mem_range mem_sdiff mul_sum range
  single_le_sum sum_congr sum_const sum_filter sum_le_sum sum_nonneg)
section
section

noncomputable section

namespace Green39Submission

namespace ScalarThinning

open scoped BigOperators Topology

open Filter ProtectedScores SourceProbability

universe u

def cancelledNewton (a : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), a j * θ ^ (n - j) * (n.choose j : ℝ)

def meanPolynomial (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ range (L + 1),
    cancelledNewton a θ n * (1 - θ) ^ (r - n) * (r.choose n : ℝ)

def factoredCoeff (a : ℕ → ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  cancelledNewton a θ n * (1 - θ) ^ (L - n)

theorem cancelledNewton_zero (a : ℕ → ℝ) (n : ℕ) :
    cancelledNewton a 0 n = a n := by
  unfold cancelledNewton
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ range n, a j * (0 : ℝ) ^ (n - j) * (n.choose j : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hnj : n - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.mp hj))
    simp [zero_pow hnj]
  simp [hz]

theorem factoredCoeff_zero (a : ℕ → ℝ) (L n : ℕ) :
    factoredCoeff a L 0 n = a n := by
  simp [factoredCoeff, cancelledNewton_zero]

theorem meanPolynomial_zero (a : ℕ → ℝ) (L r : ℕ) :
    meanPolynomial a L 0 r = newtonValue a L r := by
  simp [meanPolynomial, newtonValue, cancelledNewton_zero]

theorem continuous_cancelledNewton (a : ℕ → ℝ) (n : ℕ) :
    Continuous (fun θ => cancelledNewton a θ n) := by
  unfold cancelledNewton
  fun_prop

theorem continuous_factoredCoeff (a : ℕ → ℝ) (L n : ℕ) :
    Continuous (fun θ => factoredCoeff a L θ n) := by
  exact (continuous_cancelledNewton a n).mul
    ((continuous_const.sub continuous_id).pow _)

theorem continuous_meanPolynomial (a : ℕ → ℝ) (L r : ℕ) :
    Continuous (fun θ => meanPolynomial a L θ r) := by
  unfold meanPolynomial
  apply continuous_finsetSum
  intro n _
  exact ((continuous_cancelledNewton a n).mul
    ((continuous_const.sub continuous_id).pow _)).mul continuous_const

theorem pow_mul_inverseNewton (a : ℕ → ℝ) (L n : ℕ) {θ : ℝ}
    (hθ : θ ≠ 0) (hnL : n ≤ L) :
    θ ^ n * inverseNewton a L θ n = cancelledNewton a θ n := by
  rw [inverseNewton, newtonValue_truncate _ hnL]
  unfold newtonValue cancelledNewton
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  calc
    θ ^ n * (a j * (θ⁻¹) ^ j * (n.choose j : ℝ)) =
        a j * (θ ^ n * (θ⁻¹) ^ j) * (n.choose j : ℝ) := by ring
    _ = _ := by rw [pow_mul_inv_pow_of_le θ hθ hjn]

theorem bernoulliMean_card {α : Type u} [DecidableEq α]
    (T : Finset α) (θ : ℝ) (f : ℕ → ℝ) :
    bernoulliMean T θ (fun S => f S.card) =
      ∑ n ∈ range (T.card + 1),
        (T.card.choose n : ℝ) * (θ ^ n * (1 - θ) ^ (T.card - n) * f n) := by
  classical
  unfold bernoulliMean
  calc
    (∑ S ∈ T.powerset, bernoulliWeight T S θ * f S.card) =
        ∑ S ∈ T.powerset,
          θ ^ S.card * (1 - θ) ^ (T.card - S.card) * f S.card := by
      apply sum_congr rfl
      intro S hS
      rw [bernoulliWeight, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
    _ = _ := by
      rw [Finset.sum_powerset]
      apply sum_congr rfl
      intro n _
      simpa only [nsmul_eq_mul] using
        (Finset.sum_powersetCard n T
          (fun j => θ ^ j * (1 - θ) ^ (T.card - j) * f j))

theorem bernoulliMean_clipped_eq_meanPolynomial {α : Type u} [DecidableEq α]
    (T : Finset α) (a : ℕ → ℝ) (L : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    bernoulliMean T θ (fun S => clippedInverseNewton a L θ S.card) =
      meanPolynomial a L θ T.card := by
  classical
  rw [bernoulliMean_card, meanPolynomial]
  let term n := cancelledNewton a θ n * (1-θ)^(T.card-n) * (T.card.choose n : ℝ)
  calc
    _ = ∑ n ∈ (range (T.card+1)).filter (fun n => n ≤ L), term n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n ≤ L
      · simp only [term,clippedInverseNewton,hn,if_true,← pow_mul_inverseNewton a L n hθ hn]
        ring
      · simp [clippedInverseNewton, hn]
    _ = ∑ n ∈ (range (L+1)).filter (fun n => n ≤ T.card), term n := by
      congr 1
      ext n
      simp only [mem_filter,mem_range]
      omega
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : n ≤ T.card
      · simp [term,h]
      · simp [term,h,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem meanPolynomial_factor (a : ℕ → ℝ) (L r : ℕ) (θ : ℝ) (hLr : L ≤ r) :
    meanPolynomial a L θ r =
      (1 - θ) ^ (r - L) * newtonValue (factoredCoeff a L θ) L r := by
  unfold meanPolynomial newtonValue factoredCoeff
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnL : n ≤ L := Nat.le_of_lt_succ (mem_range.mp hn)
  have hsplit : r - n = (r - L) + (L - n) := by omega
  rw [hsplit, pow_add]
  ring

theorem lower_choose_mul_le {j L r : ℕ} (hjL : j < L) (hLr : L ≤ r) :
    ((r - L + 1 : ℕ) : ℝ) * (r.choose j : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) * (L.choose (j + 1) : ℝ) * (r.choose L : ℝ) := by
  have hdiff : r - L + 1 ≤ r - j := by omega
  have hstep : (r.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (r.choose j : ℝ) * ((r - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq r j
  calc
    ((r - L + 1 : ℕ) : ℝ) * (r.choose j : ℝ) ≤
        ((r - j : ℕ) : ℝ) * (r.choose j : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff) (Nat.cast_nonneg _)
    _ = ((j + 1 : ℕ) : ℝ) * (r.choose (j + 1) : ℝ) := by nlinarith [hstep]
    _ ≤ ((j + 1 : ℕ) : ℝ) *
        ((L.choose (j + 1) : ℝ) * (r.choose L : ℝ)) :=
      mul_le_mul_of_nonneg_left (choose_le_choose_mul (by omega) hLr) (Nat.cast_nonneg _)
    _ = _ := by ring

def lowerMass (a : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ range L,
    (|a j| + 1) * ((j + 1 : ℕ) : ℝ) * (L.choose (j + 1) : ℝ)

theorem newtonValue_nonpos_of_uniform_bounds
    (a b : ℕ → ℝ) (L r : ℕ) {c : ℝ} (_hc : 0 < c) (hLr : L ≤ r)
    (hTop : b L ≤ -c)
    (hLower : ∀ j ∈ range L, |b j| ≤ |a j| + 1)
    (hMass : lowerMass a L ≤ ((r - L + 1 : ℕ) : ℝ) * c) :
    newtonValue b L r ≤ 0 := by
  let q : ℝ := (r-L+1 : ℕ)
  have hq : 0 < q := by dsimp [q]; positivity
  have term (j : ℕ) (hj : j ∈ range L) :
      q * (b j * (r.choose j : ℝ)) ≤
        ((|a j|+1) * (j+1 : ℕ) * (L.choose (j+1) : ℝ)) * (r.choose L : ℝ) := by
    calc
      _ = b j * (q * (r.choose j : ℝ)) := by ring
      _ ≤ (|a j|+1) * (((j+1:ℕ):ℝ) * (L.choose (j+1):ℝ) * (r.choose L:ℝ)) :=
        mul_le_mul ((le_abs_self _).trans (hLower j hj))
          (lower_choose_mul_le (mem_range.mp hj) hLr) (by positivity) (by positivity)
      _ = _ := by ring
  have mass : lowerMass a L + q*b L ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hTop hq.le]
  apply nonpos_of_mul_nonpos_right (a:=q) _ hq
  rw [newtonValue, Finset.sum_range_succ, mul_add, mul_sum]
  calc
    _ ≤ _ := add_le_add (sum_le_sum term) (le_refl (q*(b L*(r.choose L : ℝ))))
    _ = (lowerMass a L + q * b L) * (r.choose L : ℝ) := by
      rw [lowerMass, add_mul, Finset.sum_mul]
      ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg mass (Nat.cast_nonneg _)

theorem eventually_nonpos_large_counts (a : ℕ → ℝ) (L : ℕ) (hTop : a L < 0) :
    ∃ R : ℕ, L ≤ R ∧
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ r : ℕ, R ≤ r →
        newtonValue (factoredCoeff a L θ) L r ≤ 0 := by
  let c : ℝ := -(a L) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hgap : a L < -c := by dsimp [c]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (lowerMass a L / c)
  have hNmass : lowerMass a L ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp hN
  have htopLimit : Tendsto (fun θ => factoredCoeff a L θ L)
      (𝓝 (0 : ℝ)) (𝓝 (a L)) := by
    simpa only [factoredCoeff_zero] using
      ((continuous_factoredCoeff a L L).continuousAt (x := (0 : ℝ))).tendsto
  have htopEvent : ∀ᶠ θ in 𝓝 (0 : ℝ), factoredCoeff a L θ L ≤ -c :=
    (htopLimit.eventually (eventually_lt_nhds hgap)).mono (fun _ h => h.le)
  have hlowerEvent : ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∀ j ∈ range L, |factoredCoeff a L θ j| ≤ |a j| + 1 := by
    apply (Filter.eventually_all_finset (range L)).2
    intro j _
    have hlimit : Tendsto (fun θ => |factoredCoeff a L θ j|)
        (𝓝 (0 : ℝ)) (𝓝 |a j|) := by
      simpa only [factoredCoeff_zero] using
        (((continuous_factoredCoeff a L j).abs).continuousAt (x := (0 : ℝ))).tendsto
    exact (hlimit.eventually
      (eventually_lt_nhds (show |a j| < |a j| + 1 by linarith))).mono (fun _ h => h.le)
  refine ⟨L + N + 1, by omega, ?_⟩
  filter_upwards [htopEvent, hlowerEvent] with θ htop hlower
  intro r hr
  apply newtonValue_nonpos_of_uniform_bounds a (factoredCoeff a L θ) L r hc
    (by omega) htop hlower
  have hNr : (N : ℝ) ≤ ((r - L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ r - L + 1 by omega)
  exact hNmass.trans (mul_le_mul_of_nonneg_right hNr hc.le)

theorem eventually_meanPolynomial_le (a : ℕ → ℝ) (L : ℕ)
    (hZero : a 0 = 1) (hTop : a L < 0)
    (hSign : ∀ r : ℕ, 1 ≤ r → newtonValue a L r ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), θ ≤ 1 → ∀ r : ℕ,
      meanPolynomial a L θ r ≤ (if r = 0 then 1 else 0) + ε := by
  obtain ⟨R, hLR, hlarge⟩ := eventually_nonpos_large_counts a L hTop
  have hsmall : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ r ∈ range R,
      meanPolynomial a L θ r < (if r = 0 then 1 else 0) + ε := by
    apply (Filter.eventually_all_finset (range R)).2
    intro r _
    have hbase : newtonValue a L r ≤ (if r = 0 then 1 else 0) := by
      by_cases hr : r = 0
      · subst r
        simp [ProtectedScores.newtonValue_zero, hZero]
      · simpa only [if_neg hr] using hSign r (Nat.one_le_iff_ne_zero.mpr hr)
    have hstrict : newtonValue a L r < (if r = 0 then 1 else 0) + ε := by linarith
    have hlimit : Tendsto (fun θ => meanPolynomial a L θ r)
        (𝓝 (0 : ℝ)) (𝓝 (newtonValue a L r)) := by
      simpa only [meanPolynomial_zero] using
        ((continuous_meanPolynomial a L r).continuousAt (x := (0 : ℝ))).tendsto
    exact hlimit.eventually (eventually_lt_nhds hstrict)
  filter_upwards [hlarge, hsmall] with θ htail hfinite
  intro hθ1 r
  by_cases hr : r < R
  · exact (hfinite r (mem_range.mpr hr)).le
  · have hRr : R ≤ r := Nat.le_of_not_gt hr
    rw [meanPolynomial_factor a L r θ (hLR.trans hRr)]
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.mpr hθ1) (r - L)) (htail r hRr)
    exact hnonpos.trans (by split_ifs <;> linarith)

end ScalarThinning

end Green39Submission

end

end

section

namespace Green39Submission.ScoreExtraction

open scoped BigOperators Pointwise Classical

open SourceProbability ProtectedScores

universe u

section SourceTail

variable {α : Type u} [DecidableEq α]

theorem mean_centered_square (T : Finset α) (θ : ℝ) (f : Finset α → ℝ) :
    bernoulliMean T θ (fun S => (f S - bernoulliMean T θ f) ^ 2) =
      bernoulliVariance T θ f := by
  rw [RichStar.mean_centered_square, bernoulliVariance]
  ring

theorem source_deviation_square (T : Finset α) {θ a : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) (f : Finset α → ℝ) :
    a ^ 2 * bernoulliMean T θ
        (fun S => if a < |f S - bernoulliMean T θ f| then 1 else 0) ≤
      bernoulliVariance T θ f := by
  have hpoint : ∀ S, S ⊆ T →
      a ^ 2 * (if a < |f S - bernoulliMean T θ f| then 1 else 0) ≤
        (f S - bernoulliMean T θ f) ^ 2 := by
    intro S _
    by_cases h : a < |f S - bernoulliMean T θ f|
    · rw [if_pos h, mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ ha h.le 2
    · rw [if_neg h, mul_zero]
      exact sq_nonneg _
  have hm := bernoulliMean_mono T hθ hθ1 hpoint
  simpa only [bernoulliMean_const_mul, mean_centered_square] using hm

theorem source_deviation_tail (T : Finset α) {θ a : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 < a) (f : Finset α → ℝ) :
    bernoulliMean T θ
        (fun S => if a < |f S - bernoulliMean T θ f| then 1 else 0) ≤
      bernoulliVariance T θ f / a ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  simpa only [mul_comm] using source_deviation_square T hθ hθ1 ha.le f

theorem source_upper_tail_of_mean_le (T : Finset α) {θ a m : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 < a) (f : Finset α → ℝ)
    (hmean : bernoulliMean T θ f ≤ m) :
    bernoulliMean T θ (fun S => if m + a < f S then 1 else 0) ≤
      bernoulliVariance T θ f / a ^ 2 := by
  refine (bernoulliMean_mono T hθ hθ1 ?_).trans
    (source_deviation_tail T hθ hθ1 ha f)
  intro S _
  by_cases h : m + a < f S
  · have hdev : a < |f S - bernoulliMean T θ f| := by
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    simp only [if_pos h, if_pos hdev, le_refl]
  · simp only [if_neg h]
    split_ifs <;> norm_num

end SourceTail

end Green39Submission.ScoreExtraction

end

section

namespace Green39Submission.ScoreExtraction

open scoped BigOperators Pointwise Classical

open SourceProbability ProtectedScores

universe u v

section ParentScoreMean

variable {α : Type u} [DecidableEq α]

theorem mean_filter_card (T : Finset α) (p : α → Prop) [DecidablePred p]
    (θ : ℝ) (f : ℕ → ℝ) :
    bernoulliMean T θ (fun S => f (S.filter p).card) =
      bernoulliMean (T.filter p) θ (fun S => f S.card) := by
  let W := T.filter p
  have hWT : W ⊆ T := Finset.filter_subset _ _
  have hfilter (S : Finset α) (hS : S ⊆ T) : S.filter p = S \ (T \ W) := by
    ext t
    have hST : t ∈ S → t ∈ T := fun h => hS h
    simp only [W, mem_filter, mem_sdiff]
    tauto
  calc
    _ = bernoulliMean T θ (fun S => f (S \ (T \ W)).card) := by
      apply bernoulliMean_congr
      intro S hS
      rw [hfilter S hS]
    _ = bernoulliMean (T \ (T \ W)) θ (fun S => f S.card) :=
      bernoulliMean_remove T (T \ W) θ (fun S => f S.card)
    _ = _ := by rw [Finset.sdiff_sdiff_eq_self hWT]

end ParentScoreMean

section FullScoreMean

variable {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem fullScore_mean_le_of_scalar_bound (a : ℕ → ℝ) (L : ℕ) {θ ε : ℝ}
    (hθ : θ ≠ 0)
    (hscalar : ∀ r : ℕ, ScalarThinning.meanPolynomial a L θ r ≤
      (if r = 0 then 1 else 0) + ε) (A T : Finset G) :
    bernoulliMean T θ (fullScore a L θ A) ≤
      (holeSet A T).card + ε * (Fintype.card G : ℝ) := by
  classical
  have hrow (x : G) :
      bernoulliMean T θ (fun S => clippedInverseNewton a L θ (representationCount A S x)) ≤
        (if representationCount A T x = 0 then 1 else 0) + ε := by
    change bernoulliMean T θ
      (fun S => clippedInverseNewton a L θ (S.filter (fun t => x - t ∈ A)).card) ≤ _
    rw [mean_filter_card T (fun t => x - t ∈ A) θ (clippedInverseNewton a L θ),
      ScalarThinning.bernoulliMean_clipped_eq_meanPolynomial _ a L hθ]
    exact hscalar (representationCount A T x)
  have hholes : (∑ x : G, if representationCount A T x = 0 then (1 : ℝ) else 0) =
      ((holeSet A T).card : ℝ) := by
    rw [← sum_filter, ← holeSet_eq_filter_zero]
    simp
  calc
    bernoulliMean T θ (fullScore a L θ A) =
        ∑ x : G, bernoulliMean T θ
          (fun S => clippedInverseNewton a L θ (representationCount A S x)) :=
      bernoulliMean_sum T θ Finset.univ _
    _ ≤ ∑ x : G, ((if representationCount A T x = 0 then 1 else 0) + ε) :=
      sum_le_sum (fun x _ => hrow x)
    _ = _ := by
      rw [Finset.sum_add_distrib, hholes]
      simp only [sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem fullScore_upper_tail_le (a : ℕ → ℝ) (L : ℕ) {θ ε margin : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hmargin : 0 < margin)
    (hscalar : ∀ r : ℕ, ScalarThinning.meanPolynomial a L θ r ≤
      (if r = 0 then 1 else 0) + ε) (A T : Finset G) :
    bernoulliMean T θ (fun S => if
        (holeSet A T).card + ε * (Fintype.card G : ℝ) + margin < fullScore a L θ A S
        then 1 else 0) ≤
      ((T.card : ℝ) * θ * (1 - θ) *
        ((A.card : ℝ) * (2 * inverseNewtonBound a L θ)) ^ 2) / margin ^ 2 := by
  exact (source_upper_tail_of_mean_le T hθ.le hθ1 hmargin (fullScore a L θ A)
    (fullScore_mean_le_of_scalar_bound a L (ne_of_gt hθ) hscalar A T)).trans
    (div_le_div_of_nonneg_right (fullScore_variance_le a L hθ.le hθ1 A T)
      (sq_nonneg _))

end FullScoreMean

section ExternalCharge

variable {α : Type u} [DecidableEq α]

noncomputable def twoSourceCharge (t q : α) (F : Finset α) (L : ℕ)
    (θ : ℝ) (S : Finset α) : ℝ :=
  ∑ j ∈ range L, ∑ Q ∈ F.powersetCard j,
    if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0

theorem twoSourceCharge_nonneg (t q : α) (F : Finset α) (L : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (S : Finset α) :
    0 ≤ twoSourceCharge t q F L θ S := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro Q _
  split_ifs
  · exact pow_nonneg (inv_nonneg.mpr hθ) _
  · exact le_rfl

theorem mean_twoSourceCharge (T F : Finset α) (t q : α)
    (ht : t ∈ T) (hq : q ∈ T) (hF : F ⊆ T)
    (htq : t ≠ q) (htF : t ∉ F) (hqF : q ∉ F)
    (L : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    bernoulliMean T θ (twoSourceCharge t q F L θ) =
      θ * ∑ j ∈ range L, (F.card.choose j : ℝ) := by
  unfold twoSourceCharge
  rw [bernoulliMean_sum]
  calc
    (∑ j ∈ range L, bernoulliMean T θ
        (fun S => ∑ Q ∈ F.powersetCard j,
          if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0)) =
        ∑ j ∈ range L, ∑ Q ∈ F.powersetCard j, θ := by
      apply sum_congr rfl
      intro j _
      rw [bernoulliMean_sum]
      apply sum_congr rfl
      intro Q hQ
      obtain ⟨hQF, hQcard⟩ := mem_powersetCard.mp hQ
      have hqQ : q ∉ Q := fun h => hqF (hQF h)
      have htQ : t ∉ insert q Q := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨htq, fun h => htF (hQF h)⟩
      have hsub : insert t (insert q Q) ⊆ T :=
        Finset.insert_subset_iff.mpr ⟨ht,
          Finset.insert_subset_iff.mpr ⟨hq, hQF.trans hF⟩⟩
      calc
        bernoulliMean T θ
            (fun S => if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0) =
            (θ⁻¹) ^ (j + 1) * bernoulliMean T θ
              (fun S => if insert t (insert q Q) ⊆ S then 1 else 0) := by
          rw [← bernoulliMean_const_mul]
          apply bernoulliMean_congr
          intro S _
          split_ifs <;> simp
        _ = (θ⁻¹) ^ (j + 1) * θ ^ (j + 2) := by
          rw [bernoulliMean_selected hsub, Finset.card_insert_of_notMem htQ,
            Finset.card_insert_of_notMem hqQ, hQcard]
        _ = θ := by
          rw [show j + 2 = (j + 1) + 1 by omega, pow_succ θ (j + 1),
            ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ, one_pow, one_mul]
    _ = θ * ∑ j ∈ range L, (F.card.choose j : ℝ) := by
      simp only [sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

theorem inv_pow_le_twoSourceCharge (t q : α) (F S : Finset α)
    (L c : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hc : 1 ≤ c) (hcL : c ≤ L)
    (ht : t ∈ S) (hq : q ∈ S) (hroom : c - 1 ≤ (F ∩ S).card) :
    (θ⁻¹) ^ c ≤ twoSourceCharge t q F L θ S := by
  obtain ⟨Q, hQ⟩ : ((F ∩ S).powersetCard (c - 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hroom
  obtain ⟨hQFS, hQcard⟩ := mem_powersetCard.mp hQ
  have hQF : Q ∈ F.powersetCard (c - 1) :=
    mem_powersetCard.mpr ⟨hQFS.trans Finset.inter_subset_left, hQcard⟩
  have hsupport : insert t (insert q Q) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ht, Finset.insert_subset_iff.mpr
      ⟨hq, hQFS.trans Finset.inter_subset_right⟩⟩
  have hinner : (θ⁻¹) ^ c ≤
      ∑ Q' ∈ F.powersetCard (c - 1),
        if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ ((c - 1) + 1) else 0 := by
    have hn (Q' : Finset α) (_ : Q' ∈ F.powersetCard (c - 1)) :
        0 ≤ (if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ ((c - 1) + 1) else 0) := by
      split_ifs
      · exact pow_nonneg (inv_nonneg.mpr hθ) _
      · exact le_rfl
    simpa only [if_pos hsupport, Nat.sub_add_cancel hc] using
      (single_le_sum hn hQF)
  unfold twoSourceCharge
  have hjmem : c - 1 ∈ range L := mem_range.mpr (by omega)
  refine hinner.trans (single_le_sum
    (f := fun j => ∑ Q' ∈ F.powersetCard j,
      if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ (j + 1) else 0) ?_ hjmem)
  intro j _
  apply sum_nonneg
  intro Q' _
  split_ifs
  · exact pow_nonneg (inv_nonneg.mpr hθ) _
  · exact le_rfl

end ExternalCharge

section ActualExternalWitnesses

variable {G : Type v} [AddCommGroup G] [DecidableEq G]

def aliasIncidences (A T D : Finset G) : Finset (G × G) :=
  (A.product T).filter (fun i => i.2 - i.1 ∈ D)

def externalWitnesses (A T D : Finset G) : Finset (G × G × G) :=
  (T.product (aliasIncidences A T D)).filter (fun i => i.2.1 + i.1 - i.2.2 ∉ A)

theorem mem_externalWitnesses (A T D : Finset G) (i : G × G × G) :
    i ∈ externalWitnesses A T D ↔ i.1 ∈ T ∧ i.2.1 ∈ A ∧ i.2.2 ∈ T ∧
      i.2.2 - i.2.1 ∈ D ∧ i.2.1 + i.1 - i.2.2 ∉ A := by
  simp only [externalWitnesses, aliasIncidences, Finset.product_eq_sprod, mem_filter,
    Finset.mem_product]
  tauto

theorem card_aliasIncidences (A T D : Finset G) :
    (aliasIncidences A T D).card = ∑ u ∈ A, (RichStarGeometry.ordinarySources T D u).card := by
  simp only [aliasIncidences, RichStarGeometry.ordinarySources,
    Finset.card_eq_sum_ones, sum_filter, Finset.product_eq_sprod, Finset.sum_product]

theorem card_externalWitnesses_le (A T D : Finset G) (K : ℕ)
    (hK : ∀ q ∈ T, representationCount A D q ≤ K) :
    (externalWitnesses A T D).card ≤ K * T.card ^ 2 := by
  calc
    (externalWitnesses A T D).card ≤ (T.product (aliasIncidences A T D)).card :=
      Finset.card_filter_le _ _
    _ = T.card * ∑ u ∈ A, (RichStarGeometry.ordinarySources T D u).card := by
      rw [Finset.product_eq_sprod, Finset.card_product, card_aliasIncidences]
    _ ≤ T.card * (T.card * K) :=
      Nat.mul_le_mul_left _ (RichStarGeometry.sum_card_ordinarySources_le hK)
    _ = K * T.card ^ 2 := by ring

def witnessRow (A T : Finset G) (i : G × G × G) : Finset G :=
  T.filter (fun r => i.2.1 + i.1 - r ∈ A)

def witnessFree (A T : Finset G) (i : G × G × G) : Finset G :=
  witnessRow A T i \ {i.1}

theorem witness_geometry (A T D : Finset G) (i : G × G × G)
    (hi : i ∈ externalWitnesses A T D) :
    i.1 ∈ T ∧ i.2.2 ∈ T ∧ witnessFree A T i ⊆ T ∧
      i.1 ≠ i.2.2 ∧ i.1 ∉ witnessFree A T i ∧ i.2.2 ∉ witnessFree A T i := by
  obtain ⟨ht, hu, hq, hD, hqA⟩ := (mem_externalWitnesses A T D i).mp hi
  have htq : i.1 ≠ i.2.2 := by
    intro h
    apply hqA
    simpa only [h, add_sub_cancel_right] using hu
  refine ⟨ht, hq, Finset.sdiff_subset.trans (Finset.filter_subset _ _), htq, ?_, ?_⟩
  · simp [witnessFree]
  · intro h
    exact hqA (mem_filter.mp (mem_sdiff.mp h).1).2

def externalWitnessesOutside (A T D X : Finset G) : Finset (G × G × G) :=
  (externalWitnesses A T D).filter (fun i => i.2.1 + i.1 ∉ X)

noncomputable def totalExternalChargeOutside (A T D X : Finset G) (L : ℕ)
    (θ : ℝ) (S : Finset G) : ℝ :=
  ∑ i ∈ externalWitnessesOutside A T D X,
    twoSourceCharge i.1 i.2.2 (witnessFree A T i) L θ S

theorem totalExternalChargeOutside_nonneg (A T D X : Finset G) (L : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (S : Finset G) :
    0 ≤ totalExternalChargeOutside A T D X L θ S := by
  exact sum_nonneg (fun i _ => twoSourceCharge_nonneg _ _ _ _ hθ S)

theorem card_witnessFree_le_at (A T D : Finset G) (i : G × G × G)
    (hi : i ∈ externalWitnesses A T D) (M : ℕ)
    (hM : representationCount A T (i.2.1 + i.1) ≤ M) :
    (witnessFree A T i).card ≤ M - 1 := by
  have hti : i.1 ∈ witnessRow A T i := by
    obtain ⟨ht, hu, hq, hD, hqA⟩ := (mem_externalWitnesses A T D i).mp hi
    exact mem_filter.mpr ⟨ht, by simpa only [add_sub_cancel_right] using hu⟩
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr hti)
  change (witnessRow A T i).card ≤ M at hM
  change (witnessRow A T i \ {i.1}).card ≤ M - 1
  simp only [Finset.card_singleton] at hcard
  omega

theorem mean_totalExternalChargeOutside_le (A T D X : Finset G) (L K M : ℕ)
    {θ : ℝ} (hθ : 0 < θ)
    (hK : ∀ q ∈ T, representationCount A D q ≤ K)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M) :
    bernoulliMean T θ (totalExternalChargeOutside A T D X L θ) ≤
      (K : ℝ) * (T.card : ℝ) ^ 2 * θ *
        ∑ j ∈ range L, ((M - 1).choose j : ℝ) := by
  unfold totalExternalChargeOutside
  rw [bernoulliMean_sum]
  have hfactor : 0 ≤ θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ) :=
    mul_nonneg hθ.le (sum_nonneg (fun j _ => Nat.cast_nonneg _))
  calc
    (∑ i ∈ externalWitnessesOutside A T D X,
        bernoulliMean T θ (twoSourceCharge i.1 i.2.2 (witnessFree A T i) L θ))
        ≤ ∑ _i ∈ externalWitnessesOutside A T D X,
          θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hx⟩ := mem_filter.mp hi
      obtain ⟨ht, hq, hF, htq, htF, hqF⟩ := witness_geometry A T D i hi
      rw [mean_twoSourceCharge T (witnessFree A T i) i.1 i.2.2 ht hq hF htq htF hqF
        L (ne_of_gt hθ)]
      apply mul_le_mul_of_nonneg_left _ hθ.le
      apply sum_le_sum
      intro j _
      exact_mod_cast Nat.choose_le_choose j (card_witnessFree_le_at A T D i hi M
        (hM _ hx))
    _ = ((externalWitnessesOutside A T D X).card : ℝ) *
        (θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ((K * T.card ^ 2 : ℕ) : ℝ) *
        (θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hfactor
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_externalWitnesses_le A T D K hK)
    _ = _ := by push_cast; ring

end ActualExternalWitnesses

section DescriptorExternalCharge

variable {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]

open DescriptorPrior SourceCanonicalMask

theorem exists_externalWitness_protected (A E0 T S D : Finset G) (hS : S ⊆ T)
    (x : G) (hx : x ∈ externalTargets (D, E0, protectedInputs A E0 S D, S)) :
    ∃ i ∈ externalWitnesses (A \ E0) T D,
      i.2.1 + i.1 = x ∧ i.1 ∈ S ∧ i.2.2 ∈ S ∧
      sourceForcedCount (D, E0, protectedInputs A E0 S D, S) x - 1 ≤
        (witnessFree (A \ E0) T i ∩ S).card := by
  classical
  let d := (D, E0, protectedInputs A E0 S D, S)
  obtain ⟨t, ht, q, hq, hD, hnot⟩ := (mem_filter.mp hx).2
  have htS : t ∈ S := ((mem_forcedSources d x t).mp ht).1
  have htu : x - t ∈ A \ E0 := by
    have h := ((mem_forcedSources d x t).mp ht).2
    rw [sourceForcedSet_protectedInputs] at h
    exact (mem_inter.mp h).1
  have hqA : x - q ∉ A \ E0 := by
    intro hqA
    apply hnot
    rw [sourceForcedSet_protectedInputs]
    refine mem_inter.mpr ⟨hqA, ?_⟩
    exact Finset.mem_sub.mpr ⟨t, htS, q - (x - t), hD, by abel⟩
  let i : G × G × G := (t, x - t, q)
  have hi : i ∈ externalWitnesses (A \ E0) T D := by
    apply (mem_externalWitnesses _ _ _ _).mpr
    refine ⟨hS htS, htu, hS hq, hD, ?_⟩
    simpa only [i, sub_add_cancel] using hqA
  refine ⟨i, hi, by simp [i], htS, hq, ?_⟩
  have hsub : forcedSources d x \ {t} ⊆ witnessFree (A \ E0) T i ∩ S := by
    intro r hr
    obtain ⟨hrF, hrt⟩ := mem_sdiff.mp hr
    obtain ⟨hrS, hrA⟩ := (mem_forcedSources d x r).mp hrF
    rw [sourceForcedSet_protectedInputs] at hrA
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_, hrt⟩, hrS⟩
    apply mem_filter.mpr
    exact ⟨hS hrS, by simpa only [i, sub_add_cancel] using (mem_inter.mp hrA).1⟩
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr ht)
  rw [Finset.card_singleton, card_forcedSources] at hcard
  change (forcedSources d x \ {t}).card + 1 = sourceForcedCount d x at hcard
  have hle := Finset.card_le_card hsub
  change sourceForcedCount d x - 1 ≤ _
  omega

theorem actual_external_sum_le_totalExternalChargeOutside
    (A E0 T S D X : Finset G) (hS : S ⊆ T) (L : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ x ∈ externalTargets (D, E0, protectedInputs A E0 S D, S) \ X,
      if sourceForcedCount (D, E0, protectedInputs A E0 S D, S) x ≤ L then
        (θ⁻¹) ^ sourceForcedCount (D, E0, protectedInputs A E0 S D, S) x else 0) ≤
      totalExternalChargeOutside (A \ E0) T D X L θ S := by
  classical
  let d := (D, E0, protectedInputs A E0 S D, S)
  let I := externalWitnessesOutside (A \ E0) T D X
  let w : G × G × G → ℝ := fun i =>
    twoSourceCharge i.1 i.2.2 (witnessFree (A \ E0) T i) L θ S
  have hw (i : G × G × G) : 0 ≤ w i := twoSourceCharge_nonneg _ _ _ _ hθ S
  change (∑ x ∈ externalTargets d \ X,
    if sourceForcedCount d x ≤ L then (θ⁻¹) ^ sourceForcedCount d x else 0) ≤ ∑ i ∈ I, w i
  calc
    _ ≤ ∑ x ∈ externalTargets d \ X, ∑ i ∈ I with i.2.1 + i.1 = x, w i := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hxExt, hxX⟩ := mem_sdiff.mp hx
      by_cases hcL : sourceForcedCount d x ≤ L
      · rw [if_pos hcL]
        obtain ⟨i, hi, hix, ht, hq, hroom⟩ :=
          exists_externalWitness_protected A E0 T S D hS x hxExt
        have hiI : i ∈ I := mem_filter.mpr ⟨hi, by simpa only [hix] using hxX⟩
        have hpay : (θ⁻¹) ^ sourceForcedCount d x ≤ w i :=
          inv_pow_le_twoSourceCharge _ _ _ _ _ _ hθ
            (external_has_forced_count d x hxExt) hcL ht hq hroom
        exact hpay.trans (single_le_sum (fun i _ => hw i)
          (mem_filter.mpr ⟨hiI, hix⟩))
      · rw [if_neg hcL]
        exact sum_nonneg (fun i _ => hw i)
    _ ≤ _ := Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (fun _ _ => sum_nonneg (fun i _ => hw i))

end DescriptorExternalCharge

end Green39Submission.ScoreExtraction

end

end

end
section
namespace G39Certificate
open Filter Topology Green39BudgetPowers G39Sparse Green39Submission
open RootedDerivativeBounds ScoreInfluence
noncomputable section

theorem threshold_pos {k : ℕ} (d : ℕ) {L : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) :
    0 < rootThreshold d L k := by
  have hm := zero_lt_one.trans_le (M_one hL hk)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold rootThreshold rootConstant
  positivity

theorem derivative_upper {d L k h r : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) (hh : h ≤ L) (hr : r ≤ h) :
    rootedDerivativeBound (d*k) (ordinaryCap k) (codeCap k) (M L k) h (theta L k) r ≤
      (d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L := by
  let m := M L k
  let x := (k:ℝ)^(3/4:ℝ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := zero_lt_one.trans_le hk'
  have hx : 1 ≤ x := Real.one_le_rpow hk' (by norm_num)
  have hq : (ordinaryCap k:ℝ) ≤ x := Nat.floor_le (by positivity)
  have hj : (codeCap k:ℝ) ≤ x := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hk' (by norm_num : (1/16:ℝ) ≤ 3/4))
  have hm : (1:ℝ) ≤ m := M_one hL hk
  have hc (s i : ℕ) (hi : i ≤ L) : ((m-s).choose i : ℝ) ≤ (m:ℝ)^L := by
    exact_mod_cast (Nat.choose_le_pow (m-s) i).trans ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
      (Nat.pow_le_pow_right (by exact_mod_cast hm) hi))
  unfold rootedDerivativeBound rootedExtensionBound
  by_cases hr0 : r=0
  · subst r
    simp only [pow_zero, inv_one, one_mul, if_true, Nat.cast_mul]
    gcongr
    · exact_mod_cast (show d ≤ d+L+1 by omega)
    · exact hc _ _ (by omega)
  simp only [if_neg hr0, if_pos hr, Nat.cast_add, Nat.cast_mul]
  have hthin : ((theta L k)^r)⁻¹ ≤ (k:ℝ)^(1/4:ℝ) := by
    rw [theta, ← Real.rpow_mul_natCast hk0.le, ← Real.rpow_neg hk0.le]
    apply Real.rpow_le_rpow_of_exponent_le hk'
    have := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ L by exact_mod_cast hr.trans hh) (gates hL).sparse_thinning_pos.le
    linarith [sparse_product hL]
  have hrest : ((if r < h then (if r = 1 then ordinaryCap k else codeCap k) *
      (m - (r+1)).choose (h-(r+1)) else 0 : ℕ):ℝ) ≤ x*(m:ℝ)^L := by
    by_cases hrh : r < h
    · rw [if_pos hrh,Nat.cast_mul]
      apply mul_le_mul _ (hc _ _ (by omega)) (Nat.cast_nonneg _) (zero_le_one.trans hx)
      split_ifs <;> assumption
    · rw [if_neg hrh,Nat.cast_zero]
      exact mul_nonneg (zero_le_one.trans hx) (by positivity)
  have hrx : (r:ℝ) ≤ L*x := by
    exact (show (r:ℝ) ≤ L by exact_mod_cast hr.trans hh).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hx)
  have hprod : (k:ℝ)^(1/4:ℝ) * x = k := by
    dsimp [x]
    rw [← Real.rpow_add hk0]
    norm_num
  calc
    _ ≤ (k:ℝ)^(1/4:ℝ) * (L*x*(m:ℝ)^L + x*(m:ℝ)^L) := by
      apply mul_le_mul hthin (add_le_add (mul_le_mul hrx (hc _ _ (by omega))
        (Nat.cast_nonneg _) (by positivity)) hrest) (by positivity) (by positivity)
    _ = ((L:ℝ)+1)*((k:ℝ)^(1/4:ℝ)*x)*(m:ℝ)^L := by ring
    _ ≤ _ := by rw [hprod]; push_cast; gcongr; linarith

theorem influence_bound (d : ℕ) {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) :
    influenceTailBudget L (M L k) (ordinaryCap k) (codeCap k) (d*k) (moment L)
      (theta L k) 2 (fun _ => rootThreshold d L k) ≤ (L:ℝ) * ((M L k:ℝ)⁻¹)^(moment L) := by
  have hm := zero_lt_one.trans_le (M_one hL hk)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht := threshold_pos d hL hk
  unfold influenceTailBudget
  calc
    _ ≤ ∑ _j ∈ Finset.range L, ((M L k:ℝ)⁻¹)^(moment L) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j+1 ≤ L := Finset.mem_range.mp hj
      have nonneg (r : ℕ) := RichStar.rootedDerivativeBound_nonneg (d*k) (ordinaryCap k) (codeCap k) (M L k)
        (j+1) r (Real.rpow_nonneg (Nat.cast_nonneg k) (-epsilonSparse L))
      apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun r _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (nonneg r))) ht.le)
      apply (div_le_iff₀ ht).2
      calc
        _ ≤ ∑ _r ∈ Finset.range (j+1+1), (2:ℝ)^(L*moment L) *
            (2*((d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hch : (((j+1)*moment L).choose r : ℝ) ≤ (2:ℝ)^(L*moment L) := by
            exact_mod_cast (Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj'))
          have hdr := derivative_upper (d:=d) (k:=k) hL hk hj' (show r ≤ j+1 from Nat.le_of_lt_succ (Finset.mem_range.mp hr))
          have hn := RichStar.rootedDerivativeBound_nonneg (d*k) (ordinaryCap k) (codeCap k) (M L k)
            (j+1) r (Real.rpow_nonneg (Nat.cast_nonneg k) (-epsilonSparse L))
          exact mul_le_mul hch (mul_le_mul_of_nonneg_left hdr (by norm_num)) (by positivity) (by positivity)
        _ ≤ ((L+1:ℕ):ℝ) * ((2:ℝ)^(L*moment L) * (2*((d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L))) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          gcongr
        _ = _ := by unfold rootThreshold rootConstant; rw [pow_succ]; field_simp
    _ = _ := by simp

theorem eventually_influence (d : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*influenceTailBudget L (M L k) (ordinaryCap k) (codeCap k)
      (d*k) (moment L) (theta L k) 2 (fun _ => rootThreshold d L k) ≤ 1/10 := by
  have hα := (gates hL).alpha_pos
  have hz : 1 < alpha L * moment L := by
    have h := Nat.le_ceil (2 / alpha L)
    have hh := (div_le_iff₀ hα).mp h
    unfold moment; push_cast; linarith
  have he := ((one_order.mul (power_order (-alpha L * moment L))).scale L).small
    (b := 0) (by linarith) (c := 1/10) (by norm_num)
  filter_upwards [he,eventually_ge_atTop 1] with k h hk
  have hp := Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ)<k) (alpha L)
  have hinv := (inv_le_inv₀ (hp.trans_le (M_bounds hL hk).1) hp).2 (M_bounds hL hk).1
  rw [Real.rpow_zero,mul_one,Real.rpow_mul_natCast (Nat.cast_nonneg k),Real.rpow_neg (Nat.cast_nonneg k)] at h
  calc
    _ ≤ (k:ℝ) * (L * ((M L k : ℝ)⁻¹) ^ moment L) := mul_le_mul_of_nonneg_left (influence_bound d hL hk) (Nat.cast_nonneg _)
    _ ≤ (k:ℝ) * (L * (((k:ℝ)^alpha L)⁻¹) ^ moment L) := by gcongr
    _ ≤ _ := by linarith

end
end G39Certificate

end

section
open Finset (mem_filter mem_range sum_congr)
section
section

namespace Green39Submission.SourceGuardAdapters

open scoped BigOperators Pointwise

open DescriptorPrior SourceCanonicalMask SourceProbability OverlapGuards

universe u v

section ZeroWeights

variable {α : Type u} {ι : Type v}

theorem sum_filter_eq_sum_of_zero_outside (I : Finset ι) (p : ι → Prop)
    [DecidablePred p] (f : ι → ℝ)
    (hzero : ∀ i ∈ I, ¬ p i → f i = 0) :
    (∑ i ∈ I.filter p, f i) = ∑ i ∈ I, f i := by
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases hp : p i
  · simp only [if_pos hp]
  · simp only [if_neg hp, hzero i hi hp]

theorem containmentSum_filter_eq (I : Finset ι) (support : ι → Finset α)
    (weight : ι → ℝ) (p : ι → Prop) [DecidablePred p]
    (hzero : ∀ i ∈ I, ¬ p i → weight i = 0) (B : Finset α) :
    containmentSum (I.filter p) support weight B = containmentSum I support weight B := by
  classical
  unfold containmentSum
  apply sum_filter_eq_sum_of_zero_outside
  intro i hi hp
  rw [hzero i hi hp]
  simp

theorem weightedOverlap_filter_eq [DecidableEq α]
    (I : Finset ι) (support : ι → Finset α) (weight : ι → ℝ)
    (p : ι → Prop) [DecidablePred p]
    (hzero : ∀ i ∈ I, ¬ p i → weight i = 0) (ρ : ℝ) :
    WeightedCleanup.weightedOverlap (I.filter p) support weight ρ =
      WeightedCleanup.weightedOverlap I support weight ρ := by
  classical
  rw [WeightedCleanup.weightedOverlap_eq_sum, WeightedCleanup.weightedOverlap_eq_sum]
  calc
    _ = ∑ i ∈ I.filter p, ∑ j ∈ I,
        if Disjoint (support i) (support j) then 0 else
          weight i * weight j * ρ ^ (support i ∪ support j).card := by
      apply sum_congr rfl
      intro i hi
      apply sum_filter_eq_sum_of_zero_outside
      intro j hj hp
      rw [hzero j hj hp]
      simp
    _ = _ := by
      apply sum_filter_eq_sum_of_zero_outside
      intro i hi hp
      rw [hzero i hi hp]
      simp

end ZeroWeights

section ActualLabels

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem forcedSet_disjoint_freeUniverse
    (d : SourceDescriptor G) :
    Disjoint (sourceForcedSet d) (sourceFreeUniverse d) :=
  Finset.disjoint_of_subset_left Finset.sdiff_subset
    (protected_disjoint_freeUniverse Finset.univ d.2.2.1 (sourceForbidden d))

theorem positiveWeight_eq_zero_of_mem_mask (a : ℕ → ℝ) (θ : ℝ)
    (d : SourceDescriptor G) (X : Finset G)
    (i : G × Finset G) (hi : i.1 ∈ X) : positiveWeight a θ d X i = 0 := by
  simp [positiveWeight, signedWeight, Finset.mem_union_left _ hi]

theorem negativeWeight_eq_zero_of_mem_mask (a : ℕ → ℝ) (θ : ℝ)
    (d : SourceDescriptor G) (X : Finset G)
    (i : G × Finset G) (hi : i.1 ∈ X) : negativeWeight a θ d X i = 0 := by
  simp [negativeWeight, signedWeight, Finset.mem_union_left _ hi]

theorem containmentSum_eq_sum_blocks (L : ℕ)
    (d : SourceDescriptor G)
    (weight : G × Finset G → ℝ) (B : Finset G) :
    containmentSum (nonconstantLabels d L) Prod.snd weight B =
      ∑ b ∈ positiveBlocks L,
        containmentSum (positiveBlockLabels d L b.1 b.2) Prod.snd weight B := by
  classical
  let f : G × Finset G → ℕ × ℕ := fun i => (sourceForcedCount d i.1, i.2.card)
  have hmap : ∀ i ∈ nonconstantLabels d L, f i ∈ positiveBlocks L := by
    intro i hi
    obtain ⟨hU, hrow, hpos, hbound⟩ := (mem_nonconstantLabels d L i).mp hi
    apply (mem_positiveBlocks L (f i)).mpr
    dsimp [f]
    exact ⟨mem_range.mpr (by omega), mem_range.mpr (by omega), hpos, hbound⟩
  have hf (b : ℕ × ℕ) :
      (nonconstantLabels d L).filter (fun i => f i = b) =
        positiveBlockLabels d L b.1 b.2 := by
    ext i
    simp [f, positiveBlockLabels, Prod.ext_iff]
  unfold containmentSum
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro b hb
  rw [hf]

theorem offMask_block_labels (L c j : ℕ)
    (d : SourceDescriptor G) (X : Finset G)
    (i : G × Finset G)
    (hi : i ∈ (positiveBlockLabels d L c j).filter (fun i => i.1 ∉ X)) :
    i.1 ∈ (Finset.univ \ X) ∧ representationCount (sourceForcedSet d) d.2.2.2 i.1 = c ∧
      i.2 ⊆ sourceFreeUniverse d ∧ markerSet i.1 i.2 ⊆ d.2.2.2 ∧ i.2.card = j := by
  obtain ⟨hiblock, hiX⟩ := mem_filter.mp hi
  obtain ⟨hilabel, hc, hj⟩ := mem_filter.mp hiblock
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiX⟩, hc,
    label_support_subset d L i hilabel, label_markers_subset d L i hilabel, hj⟩

theorem blockPriorMean_le_guard (A T X : Finset G) (k L c j : ℕ)
    (d : SourceDescriptor G)
    (weight : G × Finset G → ℝ)
    (hPA : sourceForcedSet d ⊆ A) (hST : d.2.2.2 ⊆ T)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    {θ K ρmax M : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hρmax : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ) ≤ ρmax)
    (hzero : ∀ i, i.1 ∈ X → weight i = 0)
    (hweight : ∀ i ∈ positiveBlockLabels d L c j,
      0 ≤ weight i ∧ weight i ≤ K / θ ^ (c + j))
    (hguard : meanMajorizer A T (Finset.univ \ X) c j θ K ρmax d.2.2.2 ≤ M) :
    uniformMean (sourcePrior k d)
      (containmentSum (positiveBlockLabels d L c j) Prod.snd weight) ≤ M := by
  classical
  let I := (positiveBlockLabels d L c j).filter (fun i => i.1 ∉ X)
  have hremove : containmentSum I Prod.snd weight =
      containmentSum (positiveBlockLabels d L c j) Prod.snd weight := by
    funext B
    apply containmentSum_filter_eq
    intro i hi hmask
    exact hzero i (Classical.not_not.mp hmask)
  have hlabels := offMask_block_labels L c j d X
  have hbern := actual_bernoulliMean_le_guard A T (Finset.univ \ X)
    (sourceForcedSet d) (sourceFreeUniverse d) d.2.2.2 c j hPA hST
    (forcedSet_disjoint_freeUniverse d) I weight hθ hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hρmax
    hlabels (fun i hi => (hweight i (mem_filter.mp hi).1).2) hguard
  rw [← hremove]
  exact (WeightedCleanup.exactSlice_mean_le_bernoulli
    (sourceFreeUniverse d) (k - d.2.2.1.card) hn I Prod.snd weight
    (fun i hi => (hlabels i hi).2.2.1)
    (fun i hi => (hweight i (mem_filter.mp hi).1).1)).trans hbern

theorem blockOverlap_le_guard (A T X : Finset G) (k L c j : ℕ)
    (d : SourceDescriptor G)
    (weight : G × Finset G → ℝ)
    (hPA : sourceForcedSet d ⊆ A) (hST : d.2.2.2 ⊆ T)
    {θ K ρmax D : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hρmax : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ) ≤ ρmax)
    (hzero : ∀ i, i.1 ∈ X → weight i = 0)
    (hweight : ∀ i ∈ positiveBlockLabels d L c j,
      0 ≤ weight i ∧ weight i ≤ K / θ ^ (c + j))
    (hguard : overlapMajorizer A T (Finset.univ \ X) c j θ K ρmax d.2.2.2 ≤ D) :
    WeightedCleanup.weightedOverlap (positiveBlockLabels d L c j) Prod.snd weight
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ)) ≤ D := by
  classical
  let I := (positiveBlockLabels d L c j).filter (fun i => i.1 ∉ X)
  have hremove : WeightedCleanup.weightedOverlap I Prod.snd weight
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ)) =
      WeightedCleanup.weightedOverlap (positiveBlockLabels d L c j) Prod.snd weight
        (((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ)) := by
    apply weightedOverlap_filter_eq
    intro i hi hmask
    exact hzero i (Classical.not_not.mp hmask)
  rw [← hremove]
  exact actual_weightedOverlap_le_guard A T (Finset.univ \ X)
    (sourceForcedSet d) (sourceFreeUniverse d) d.2.2.2 c j hPA hST
    (forcedSet_disjoint_freeUniverse d) I weight hθ hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hρmax
    (offMask_block_labels L c j d X)
    (fun i hi => hweight i (mem_filter.mp hi).1) hguard

theorem priorMean_le_block_count_mul (k L : ℕ)
    (d : SourceDescriptor G)
    (weight : G × Finset G → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hblock : ∀ b ∈ positiveBlocks L,
      uniformMean (sourcePrior k d)
        (containmentSum (positiveBlockLabels d L b.1 b.2) Prod.snd weight) ≤ M) :
    uniformMean (sourcePrior k d) (containmentSum (nonconstantLabels d L) Prod.snd weight) ≤
      (((L + 1) ^ 2 : ℕ) : ℝ) * M := by
  change uniformMean (sourcePrior k d)
    (fun B => containmentSum (nonconstantLabels d L) Prod.snd weight B) ≤ _
  simp_rw [containmentSum_eq_sum_blocks]
  rw [uniformMean_sum]
  calc
    _ ≤ ∑ _b ∈ positiveBlocks L, M := Finset.sum_le_sum hblock
    _ = ((positiveBlocks L).card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast positiveBlocks_card_le L) hM

theorem observableGuards_of_majorizer_bounds
    (a : ℕ → ℝ) (A T X : Finset G) (k L : ℕ)
    (d : SourceDescriptor G)
    (hPA : sourceForcedSet d ⊆ A) (hST : d.2.2.2 ⊆ T)
    (hn : k - d.2.2.1.card ≤ (sourceFreeUniverse d).card)
    {θ K ρmax M D : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hρmax : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sourceFreeUniverse d).card : ℝ) ≤ ρmax)
    (hcoeff : ∀ c j : ℕ, c + j ≤ L →
      |ProtectedScores.shiftedCoeff a θ c j| ≤ K / θ ^ (c + j))
    (hguards : ∀ b ∈ positiveBlocks L,
      meanMajorizer A T (Finset.univ \ X) b.1 b.2 θ K ρmax d.2.2.2 ≤ M ∧
      overlapMajorizer A T (Finset.univ \ X) b.1 b.2 θ K ρmax d.2.2.2 ≤ D) :
    observableGuards a k L θ ((((L + 1) ^ 2 : ℕ) : ℝ) * M) D d X := by
  classical
  have hpweight (c j : ℕ) (hcj : c + j ≤ L)
      (i : G × Finset G) (hi : i ∈ positiveBlockLabels d L c j) :
      0 ≤ positiveWeight a θ d X i ∧ positiveWeight a θ d X i ≤ K / θ ^ (c + j) := by
    obtain ⟨hilabel, hc, hj⟩ := mem_filter.mp hi
    refine ⟨positiveWeight_nonneg a θ d X i, ?_⟩
    apply (positiveWeight_le_abs_shiftedCoeff a θ d X i).trans
    rw [hc, hj]
    exact hcoeff c j hcj
  have hnweight (c j : ℕ) (hcj : c + j ≤ L)
      (i : G × Finset G) (hi : i ∈ positiveBlockLabels d L c j) :
      0 ≤ negativeWeight a θ d X i ∧ negativeWeight a θ d X i ≤ K / θ ^ (c + j) := by
    obtain ⟨hilabel, hc, hj⟩ := mem_filter.mp hi
    refine ⟨negativeWeight_nonneg a θ d X i, ?_⟩
    apply (negativeWeight_le_abs_shiftedCoeff a θ d X i).trans
    rw [hc, hj]
    exact hcoeff c j hcj
  refine ⟨?_, ?_, ?_⟩
  · apply priorMean_le_block_count_mul k L d (positiveWeight a θ d X) hM
    intro b hb
    exact blockPriorMean_le_guard A T X k L b.1 b.2 d (positiveWeight a θ d X)
      hPA hST hn hθ hK hρmax (positiveWeight_eq_zero_of_mem_mask a θ d X)
      (hpweight b.1 b.2 ((mem_positiveBlocks L b).mp hb).2.2.2) (hguards b hb).1
  · apply priorMean_le_block_count_mul k L d (negativeWeight a θ d X) hM
    intro b hb
    exact blockPriorMean_le_guard A T X k L b.1 b.2 d (negativeWeight a θ d X)
      hPA hST hn hθ hK hρmax (negativeWeight_eq_zero_of_mem_mask a θ d X)
      (hnweight b.1 b.2 ((mem_positiveBlocks L b).mp hb).2.2.2) (hguards b hb).1
  · intro c hc j hj hjpos hcj
    have hb : (c, j) ∈ positiveBlocks L :=
      (mem_positiveBlocks L (c, j)).mpr ⟨hc, hj, hjpos, hcj⟩
    exact blockOverlap_le_guard A T X k L c j d (positiveWeight a θ d X)
      hPA hST hθ hK hρmax (positiveWeight_eq_zero_of_mem_mask a θ d X)
      (hpweight c j hcj) (hguards (c, j) hb).2

end ActualLabels

end Green39Submission.SourceGuardAdapters

end

end

end
section
namespace G39Certificate
open Green39BudgetPowers G39Sparse Green39Submission Green39Submission.OverlapGuards
open SourceCanonicalMask Filter
noncomputable section

def densityCap (d : ℕ) : ℝ := 2*d+1
def collision (d L : ℕ) : ℝ := L*(d:ℝ)^2 + 2*(L:ℝ)^2*d + 4*(2*(L:ℝ)^2+1)
def perMean (d L : ℕ) := amplitude L * densityCap d ^ L
def meanConstant (d L : ℕ) := (blocks L : ℝ) * perMean d L
def overlapConstant (d L : ℕ) := (amplitude L)^2 * (2:ℝ)^L *
  ((L+1:ℕ) * densityCap d ^ (2*L)) * (4*(L:ℝ)*d + collision d L)

theorem perMean_pos (d L : ℕ) : 0 < perMean d L := by unfold perMean amplitude densityCap; positivity
theorem overlap_pos (d L : ℕ) : 0 < overlapConstant d L := by
  unfold overlapConstant collision densityCap amplitude
  positivity

theorem collision_gate {L : ℕ} (hL : 2 ≤ L) :
    ∀ᶠ k : ℕ in atTop, ((theta L k)⁻¹)^(2*L) * ((codeCap k : ℝ)+1) ≤ k := by
  have h := ((inv_theta_order L).pow (2*L)).mul
    ((floor_order (1/16)).add ((const_order 1).raise (by norm_num : (0:ℝ) ≤ 1/16)))
  simpa only [Real.rpow_one,one_mul,codeCap] using
    h.small (b := 1) (by push_cast; linarith [sparse_product hL]) (c := 1) zero_lt_one

theorem block_estimates (d L k p a z m J c j : ℕ) (θ : ℝ)
    (hk : 0 < k) (ha : a ≤ k) (hz : z ≤ p) (hp : p ≤ 4*k^2) (hm : m ≤ d*k)
    (hM : (1:ℝ) ≤ M L k) (hcj : c+j ≤ L) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hgate : (θ⁻¹)^(2*L)*((J:ℝ)+1) ≤ k) :
    (z:ℝ) * (M L k:ℝ)^c * amplitude L * ((m:ℝ)*(2/k))^j ≤
        perMean d L * p * (M L k : ℝ)^L ∧
    overlapExpectationBound a z m c j (M L k) J θ (amplitude L) (2/k) ≤
        overlapConstant d L * (k:ℝ)^3 * (M L k : ℝ)^(2*L) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (m:ℝ) ≤ d*(k:ℝ) := by exact_mod_cast hm
  have hz' : (z:ℝ) ≤ 4*(k:ℝ)^2 := by exact_mod_cast hz.trans hp
  have ha' : (a:ℝ) ≤ k := by exact_mod_cast ha
  have hj' : (j:ℝ) ≤ L := by exact_mod_cast (show j ≤ L by omega)
  have hD : (1:ℝ) ≤ densityCap d := by unfold densityCap; linarith [Nat.cast_nonneg d (α:=ℝ)]
  have hρ : (m:ℝ)*(2/k) ≤ densityCap d := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hk').2
    unfold densityCap
    nlinarith
  have hdens {i n : ℕ} (hin : i ≤ n) :
      ((m:ℝ)*(2/k))^i ≤ densityCap d ^ n :=
    (pow_le_pow_left₀ (by positivity) hρ i).trans (pow_le_pow_right₀ hD hin)
  constructor
  · calc
      _ ≤ (p:ℝ) * (M L k:ℝ)^L * amplitude L * densityCap d ^ L := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast hz) (pow_le_pow_right₀ hM (by omega)) (by positivity)
            (Nat.cast_nonneg p)) (by positivity)) (hdens (by omega)) (by positivity) (by positivity)
      _ = _ := by unfold perMean; ring
  have hs : (∑ u ∈ Finset.Icc 1 j, ((m:ℝ)*(2/k))^(2*j-u)) ≤
      ((L+1:ℕ):ℝ)*densityCap d^(2*L) := by
    calc
      _ ≤ ∑ _u ∈ Finset.Icc 1 j, densityCap d^(2*L) :=
        Finset.sum_le_sum fun u _ => hdens (by omega)
      _ ≤ _ := by
        simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ L+1 by omega)) (by positivity)
  have hcol : (j:ℝ)*(m:ℝ)^2*J + 2*(j:ℝ)^2*a*m + (2*(j:ℝ)^2+1)*z ≤
      collision d L*(k:ℝ)^2*((J:ℝ)+1) := by
    calc
      _ ≤ (L:ℝ)*(d*(k:ℝ))^2*J + 2*(L:ℝ)^2*k*(d*(k:ℝ)) +
          (2*(L:ℝ)^2+1)*(4*(k:ℝ)^2) := by gcongr
      _ ≤ _ := by rw [← sub_nonneg]; unfold collision; ring_nf; positivity
  have hinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).mpr hθ1
  have hci : (θ^(c+j))⁻¹^2*((J:ℝ)+1) ≤ k := by
    rw [← inv_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) (by positivity)).trans hgate
  have hbr : (j:ℝ)*z*m + (θ^(c+j))⁻¹^2 *
      ((j:ℝ)*(m:ℝ)^2*J + 2*(j:ℝ)^2*a*m + (2*(j:ℝ)^2+1)*z) ≤
      (4*(L:ℝ)*d + collision d L)*(k:ℝ)^3 := by
    calc
      _ ≤ (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) +
          (θ^(c+j))⁻¹^2*(collision d L*(k:ℝ)^2*((J:ℝ)+1)) := by gcongr
      _ = (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) +
          collision d L*(k:ℝ)^2*((θ^(c+j))⁻¹^2*((J:ℝ)+1)) := by ring
      _ ≤ (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) + collision d L*(k:ℝ)^2*k := by
        have hcc : 0 ≤ collision d L := by unfold collision; positivity
        gcongr
      _ = _ := by ring
  unfold overlapExpectationBound
  calc
    _ ≤ (amplitude L)^2 * (M L k:ℝ)^(2*L) * (2:ℝ)^L *
        (((L+1:ℕ):ℝ)*densityCap d^(2*L)) * ((4*(L:ℝ)*d + collision d L)*(k:ℝ)^3) := by
      have hnn : 0 ≤ ∑ u ∈ Finset.Icc 1 j, ((m:ℝ)*(2/k))^(2*j-u) := Finset.sum_nonneg fun _ _ => by positivity
      gcongr
      all_goals first | omega | norm_num
    _ = _ := by unfold overlapConstant; ring

end
end G39Certificate

end

section
namespace G39Certificate
open Green39BudgetPowers G39Sparse Green39Submission
open DescriptorPrior HypergeometricCalibration ProtectedScores SourceCanonicalMask ConditionalMean
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem margin_pos (d : ℕ) : 0 < margin d := Scalar.budgetMargin_pos (Scalar.budgetDegree_gap d)

theorem rowConstant_pos (d : ℕ) : 0 < rowConstant d := by
  unfold rowConstant absoluteRowConstant
  positivity

theorem masked_prior {d k J : ℕ} {θ : ℝ} (A E S D T X : Finset G)
    (hST : S ⊆ T) (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hclean : ∀ x, representationCount (A \ E) D x ≤ 5)
    (cal : BudgetPriorConditions d k θ (D,E,protectedInputs A E S D,S))
    (hExt : externalWeightOutside (D,E,protectedInputs A E S D,S) X (degree d) θ ≤
      margin d * Fintype.card G / (16 * rowConstant d))
    (hcount : (X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ) +
      5 * (S.card : ℝ)^2 ≤ (Fintype.card G : ℝ)/4)
    (hmask : inverseNewtonBound (coeff d) (degree d) θ *
      ((X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ)) ≤
      margin d * Fintype.card G / 16) :
    margin d * Fintype.card G / 4 ≤ uniformMean (sourcePrior k (D,E,protectedInputs A E S D,S))
      (maskedPolynomial (coeff d) (degree d) θ (inverseNewtonBound (coeff d) (degree d) θ)
        (D,E,protectedInputs A E S D,S) X) := by
  classical
  let t := (D,E,protectedInputs A E S D,S)
  have habs := Scalar.abs_newtonCoeff_le_one (d := d+1) (degree_gates d).2.1.pos
  have hbad := ForcedParity.card_badTargets_protectedInputs_le A E S T D hST (fun x _ => hclean x) hJ
  have hm : ((X ∪ badTargets t).card : ℝ) ≤
      (X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ) := by
    exact_mod_cast (Finset.card_union_le X (badTargets t)).trans (Nat.add_le_add_left hbad X.card)
  have hf : (sourceForcedSet t).card ≤ 5 * S.card := by
    rw [show sourceForcedSet t = (A \ E) ∩ (S - D) from sourceForcedSet_protectedInputs ..]
    calc
      _ ≤ _ := card_aliasInputs_le_sum (A \ E) S D
      _ ≤ ∑ _x ∈ S, 5 := Finset.sum_le_sum fun x _ => hclean x
      _ = _ := by simp [Nat.mul_comm]
  have hf' : ((forcedTargets t).card : ℝ) ≤ 5 * (S.card : ℝ)^2 := by
    rw [pow_two, ← mul_assoc]
    exact_mod_cast (ForcedParity.card_forced_targets_le t).trans (Nat.mul_le_mul_right S.card hf)
  have hid (x : G) (c : ℕ) : interpolationRowMean d k c θ t x =
      priorInterpolationMean (coeff d) (degree d) θ c (sourceFreeUniverse t).card
        (k-t.2.2.1.card) (rowInputs t x).card :=
    uniformMean_shiftedInterpolation _ _ _ _ _ _ _ (rowInputs_subset_free ..) cal.slice.n_le_v
  apply maskedPolynomial_mean_quarter_of_rows (coeff d) k (degree d) _ t X habs (margin_pos d).le
    cal.slice.n_le_v cal.slice.theta_pos cal.slice.theta_le
    (by exact_mod_cast Nat.le_add_left 1 d : (1:ℝ) ≤ (d+1 : ℕ)) cal.parameter
  · intro x hx he
    rw [← hid]
    have hp := ForcedParity.even_sourceForcedCount_protectedInputs A E S D x
      (fun h => (Finset.mem_union.mp h).elim (fun hb => hx (Finset.mem_union_right X hb)) he)
    exact le_trans (by split_ifs <;> first | exact div_nonneg (margin_pos d).le (by norm_num) | rfl)
      (cal.even_row x hp)
  · intro x hx
    rw [← hid, hx]
    exact cal.zero_row x
  · exact (add_le_add hm hf').trans hcount
  · have he := (le_div_iff₀ (mul_pos (by norm_num) (rowConstant_pos d))).mp hExt
    have hb := (mul_le_mul_of_nonneg_left hm (inverseNewtonBound_nonneg (coeff d) (degree d) θ)).trans hmask
    change _ + rowConstant d * externalWeightOutside t X (degree d) θ ≤ _
    linarith

end
end G39Certificate

end

section
section

namespace Green39Submission.SourceSize

open scoped BigOperators Classical

open SourceProbability ProtectedScores

universe u

variable {α : Type u} [DecidableEq α]

theorem variance_source_card_le (T : Finset α) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    bernoulliVariance T θ (fun S => (S.card : ℝ)) ≤
      (T.card : ℝ) * θ * (1 - θ) := by
  have h := bernoulliVariance_le_card_mul T hθ hθ1
    (fun S => (S.card : ℝ)) (K := 1) (by
      intro t _ht S _hS htS
      rw [Finset.card_insert_of_notMem htS, Nat.cast_add, Nat.cast_one]
      norm_num)
  simpa using h

theorem variance_source_card_le_mean (T : Finset α) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    bernoulliVariance T θ (fun S => (S.card : ℝ)) ≤ (T.card : ℝ) * θ := by
  calc
    _ ≤ (T.card : ℝ) * θ * (1 - θ) := variance_source_card_le T hθ hθ1
    _ ≤ (T.card : ℝ) * θ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) hθ)
    _ = _ := mul_one _

theorem source_card_upper_tail_of_mean_le (T : Finset α) {θ a m : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 < a)
    (hm : (T.card : ℝ) * θ ≤ m) :
    bernoulliMean T θ (fun S => if m + a < (S.card : ℝ) then 1 else 0) ≤
      m / a ^ 2 := by
  have h := ScoreExtraction.source_upper_tail_of_mean_le T hθ hθ1 ha
    (fun S => (S.card : ℝ)) (by simpa only [RichStar.mean_source_card] using hm)
  exact h.trans (div_le_div_of_nonneg_right
    ((variance_source_card_le_mean T hθ hθ1).trans hm) (sq_nonneg a))

theorem mass_div_threeQuarter_square {m : ℝ} (hm : 0 < m) :
    m / (m ^ (3 / 4 : ℝ)) ^ 2 = m ^ (-1 / 2 : ℝ) := by
  have hsquare : (m ^ (3 / 4 : ℝ)) ^ 2 = m ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  calc
    _ = m ^ (1 : ℝ) / m ^ (3 / 2 : ℝ) := by rw [hsquare, Real.rpow_one]
    _ = m ^ (1 - 3 / 2 : ℝ) := (Real.rpow_sub hm _ _).symm
    _ = _ := by norm_num

theorem source_card_narrow_upper_tail (T : Finset α) {θ m : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : 0 < m)
    (hmean : (T.card : ℝ) * θ ≤ m) :
    bernoulliMean T θ
      (fun S => if m + m ^ (3 / 4 : ℝ) < (S.card : ℝ) then 1 else 0) ≤
        m ^ (-1 / 2 : ℝ) := by
  have h := source_card_upper_tail_of_mean_le T hθ hθ1
    (Real.rpow_pos_of_pos hm (3 / 4 : ℝ)) hmean
  rwa [mass_div_threeQuarter_square hm] at h

theorem source_card_narrow_upper_tail_of_card_le
    (T : Finset α) {N : ℕ} {θ : ℝ}
    (hTN : T.card ≤ N) (hN : 0 < N) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    bernoulliMean T θ (fun S =>
      if (N : ℝ) * θ + ((N : ℝ) * θ) ^ (3 / 4 : ℝ) < (S.card : ℝ)
      then 1 else 0) ≤ ((N : ℝ) * θ) ^ (-1 / 2 : ℝ) := by
  apply source_card_narrow_upper_tail T hθ.le hθ1
    (mul_pos (Nat.cast_pos.mpr hN) hθ)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTN) hθ.le

end Green39Submission.SourceSize

end

end

section
open Finset (mem_sdiff range)
section
section

namespace Green39Submission.SparseSourceExtraction

open scoped BigOperators Pointwise Classical

open SourceProbability ProtectedScores ScoreExtraction ScoreInfluence

open DescriptorPrior SourceCanonicalMask OverlapGuards

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def failureBudget (a : ℕ → ℝ) (A T X : Finset G)
    (blocks : Finset (ℕ × ℕ)) (L M Q J KAlias nRoots z : ℕ)
    (θ scoreMargin extCap KInf KGuard ρ meanCap overlapCap : ℝ)
    (threshold : ℕ → ℝ) : ℝ :=
  ((T.card : ℝ) * θ * (1 - θ) *
      ((A.card : ℝ) * (2 * inverseNewtonBound a L θ)) ^ 2) / scoreMargin ^ 2 +
    ((nRoots : ℝ) * θ) ^ (-1 / 2 : ℝ) +
    ((KAlias : ℝ) * (T.card : ℝ) ^ 2 * θ *
      ∑ j ∈ range L, ((M - 1).choose j : ℝ)) / extCap +
    (A.card : ℝ) * influenceTailBudget L M Q J nRoots z θ KInf threshold +
    (∑ b ∈ blocks,
      ((((Finset.univ \ X).card : ℝ) * (M : ℝ) ^ b.1 * KGuard *
        ((T.card : ℝ) * ρ) ^ b.2) / meanCap +
        overlapExpectationBound A.card (Finset.univ \ X).card T.card
          b.1 b.2 M J θ KGuard ρ / overlapCap))

theorem exists_source_with_budgets
    (a : ℕ → ℝ) (A E0 T D X : Finset G) (blocks : Finset (ℕ × ℕ))
    (L M Q J KAlias nRoots z : ℕ)
    {θ scalarError scoreMargin extCap KInf KGuard ρ meanCap overlapCap : ℝ}
    (threshold : ℕ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hmargin : 0 < scoreMargin) (hext : 0 < extCap)
    (hKInf : 0 ≤ KInf) (hKGuard : 0 ≤ KGuard) (hρ : 0 ≤ ρ)
    (hmeanCap : 0 < meanCap) (hoverlapCap : 0 < overlapCap)
    (hscalar : ∀ r : ℕ, ScalarThinning.meanPolynomial a L θ r ≤
      (if r = 0 then 1 else 0) + scalarError)
    (hE0 : E0 ⊆ A) (hT : T.card ≤ nRoots) (hnRoots : 0 < nRoots)
    (hM : ∀ x : G, x ∉ X → representationCount A T x ≤ M)
    (hQ : ∀ v : G, v ∉ D → (T.filter (fun s => s - v ∈ A)).card ≤ Q)
    (hJ : CodegreeMultiplicity.NonzeroCodegreeBound A J)
    (hAlias : ∀ q ∈ T, representationCount (A \ E0) D q ≤ KAlias)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 ≤ z)
    (hsmall : failureBudget a A T X blocks L M Q J KAlias nRoots z
      θ scoreMargin extCap KInf KGuard ρ meanCap overlapCap threshold < 1) :
    ∃ S ⊆ T,
      fullScore a L θ A S ≤
        (holeSet A T).card + scalarError * (Fintype.card G : ℝ) + scoreMargin ∧
      fullScore a L θ (A \ E0) S ≤
        (holeSet A T).card + scalarError * (Fintype.card G : ℝ) + scoreMargin +
          (E0.card : ℝ) * (S.card : ℝ) * (2 * inverseNewtonBound a L θ) ∧
      (S.card : ℝ) ≤ (nRoots : ℝ) * θ + ((nRoots : ℝ) * θ) ^ (3 / 4 : ℝ) ∧
      (∑ x ∈ externalTargets (D, E0, protectedInputs A E0 S D, S) \ X,
        if sourceForcedCount (D, E0, protectedInputs A E0 S D, S) x ≤ L then
          (θ⁻¹) ^ sourceForcedCount (D, E0, protectedInputs A E0 S D, S) x else 0)
          ≤ extCap ∧
      (∀ u ∈ A \ protectedInputs A E0 S D,
        MaskedScoreDeletion.restrictedInputInfluence L θ KInf (A \ E0) S X u ≤
          ∑ j ∈ range L, threshold (j + 1)) ∧
      (∀ b ∈ blocks,
        meanMajorizer A T (Finset.univ \ X) b.1 b.2 θ KGuard ρ S ≤ meanCap ∧
        overlapMajorizer A T (Finset.univ \ X) b.1 b.2 θ KGuard ρ S ≤ overlapCap) := by
  classical
  let scoreCap := (holeSet A T).card + scalarError * (Fintype.card G : ℝ) + scoreMargin
  let sizeCap := (nRoots : ℝ) * θ + ((nRoots : ℝ) * θ) ^ (3 / 4 : ℝ)
  let infCap := ∑ j ∈ range L, threshold (j + 1)
  let charge := totalExternalChargeOutside (A \ E0) T D X L θ
  let bad : ℕ → Finset G → Prop := fun i S => match i with
    | 0 => scoreCap < fullScore a L θ A S
    | 1 => sizeCap < (S.card : ℝ)
    | 2 => extCap < charge S
    | 3 => ∃ u ∈ A \ E0, u ∉ protectedInputs A E0 S D ∧
        infCap < MaskedScoreDeletion.restrictedInputInfluence L θ KInf A S X u
    | _ => guardFailure A T (Finset.univ \ X) blocks θ KGuard ρ meanCap overlapCap S
  have hscore := fullScore_upper_tail_le a L hθ hθ1 hmargin hscalar A T
  have hsize := SourceSize.source_card_narrow_upper_tail_of_card_le T hT hnRoots hθ hθ1
  have hMclean : ∀ x : G, x ∉ X → representationCount (A \ E0) T x ≤ M := by
    intro x hx
    exact (representationCount_mono Finset.sdiff_subset (Finset.Subset.refl T) x).trans
      (hM x hx)
  have hcharge : bernoulliMean T θ (fun S => if extCap < charge S then 1 else 0) ≤
      ((KAlias : ℝ) * (T.card : ℝ) ^ 2 * θ *
        ∑ j ∈ range L, ((M - 1).choose j : ℝ)) / extCap := by
    apply (le_div_iff₀ hext).mpr
    have hm := RichStar.source_markov T hθ.le hθ1 charge extCap
      (fun S _ => totalExternalChargeOutside_nonneg _ _ _ _ _ hθ.le S)
    simpa only [mul_comm] using hm.trans
      (mean_totalExternalChargeOutside_le (A \ E0) T D X L KAlias M hθ hAlias hMclean)
  have hinf := all_free_restrictedInputInfluence_tail threshold hT hM hQ hJ
    hθ hθ1 hKInf ht hz (E0 := E0)
  have hfg := guardFailure_probability_le A T (Finset.univ \ X) blocks M J
    (fun x hx => hM x (mem_sdiff.mp hx).2) hJ hθ hθ1 hKGuard hρ hmeanCap hoverlapCap
  have hsum : (∑ i ∈ range 5,
      bernoulliMean T θ (fun S => if bad i S then 1 else 0)) ≤
      failureBudget a A T X blocks L M Q J KAlias nRoots z
        θ scoreMargin extCap KInf KGuard ρ meanCap overlapCap threshold := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bad, scoreCap, sizeCap, charge, infCap, failureBudget] using
      add_le_add (add_le_add (add_le_add (add_le_add hscore hsize) hcharge) hinf) hfg
  obtain ⟨S, hST, hgood⟩ := RichStar.exists_source_sample_of_bad_sum_lt_one
    T hθ.le hθ1 (range 5) (fun i S => ¬ bad i S)
    (by
      refine lt_of_le_of_lt (le_trans ?_ hsum) hsmall
      apply Finset.sum_le_sum
      intro i _
      apply bernoulliMean_mono T hθ.le hθ1
      intro S _
      by_cases h : bad i S <;> simp [h])
  have hscoreS : fullScore a L θ A S ≤ scoreCap := by
    exact le_of_not_gt (hgood 0 (by simp))
  have hclean : fullScore a L θ (A \ E0) S ≤ scoreCap +
      (E0.card : ℝ) * (S.card : ℝ) * (2 * inverseNewtonBound a L θ) := by
    have hd := (le_abs_self (fullScore a L θ (A \ E0) S - fullScore a L θ A S)).trans
      (abs_fullScore_delete_sub_le a L θ A E0 S hE0)
    linarith
  have hsizeS : (S.card : ℝ) ≤ sizeCap := le_of_not_gt (hgood 1 (by simp))
  have hchargeS : charge S ≤ extCap := le_of_not_gt (hgood 2 (by simp))
  have hinfS : ¬ ∃ u ∈ A \ E0, u ∉ protectedInputs A E0 S D ∧
      infCap < MaskedScoreDeletion.restrictedInputInfluence L θ KInf A S X u :=
    hgood 3 (by simp)
  have hfgS : ¬ guardFailure A T (Finset.univ \ X) blocks θ KGuard ρ meanCap overlapCap S :=
    hgood 4 (by simp)
  refine ⟨S, hST, hscoreS, hclean, hsizeS,
    (actual_external_sum_le_totalExternalChargeOutside A E0 T S D X hST L hθ.le).trans
      hchargeS, ?_, ?_⟩
  · intro u hu
    obtain ⟨huA, huP⟩ := mem_sdiff.mp hu
    have huE0 : u ∉ E0 := fun h => huP (Finset.mem_union_left _ h)
    have huInf : MaskedScoreDeletion.restrictedInputInfluence L θ KInf A S X u ≤ infCap := by
      apply le_of_not_gt
      intro hbad
      exact hinfS ⟨u, mem_sdiff.mpr ⟨huA, huE0⟩, huP, hbad⟩
    exact (restrictedInputInfluence_mono_input A (A \ E0) S X u L
      hθ.le hKInf Finset.sdiff_subset).trans huInf
  · intro b hb
    constructor
    · apply le_of_not_gt
      intro hbad
      exact hfgS ⟨b, hb, Or.inl hbad⟩
    · apply le_of_not_gt
      intro hbad
      exact hfgS ⟨b, hb, Or.inr hbad⟩

end Green39Submission.SparseSourceExtraction

end

end

end
section
namespace G39Certificate
open Green39BudgetPowers G39Sparse Green39Submission SourceCanonicalMask SparseSourceExtraction
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def externalCap (d p : ℕ) := margin d * p / (16*rowConstant d)
def sourceFailure (d k p : ℕ) (A T X : Finset G) : ℝ :=
  let L := degree d
  let θ := theta L k
  failureBudget (coeff d) A T X (positiveBlocks L) L (M L k) (ordinaryCap k) (codeCap k) 5
    (d*k) (moment L) θ (margin d*p/256) (externalCap d p) 2 (amplitude L) (2/k)
    (meanBound L (perMean d L) p k) (overlapBound L (overlapConstant d L) k)
    (fun _ => rootThreshold d L k)

end
end G39Certificate

end

section
namespace G39Certificate
open Filter Topology Green39BudgetPowers G39Sparse Green39Submission
open ProtectedScores SourceCanonicalMask ConditionalMean SparseSourceExtraction OverlapGuards
noncomputable section
universe u

theorem eventually_failure (d : ℕ) (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      k^2 ≤ Fintype.card G → Fintype.card G ≤ 4*k^2 →
      ∀ A T X : Finset G, A.card = k → T.card ≤ d*k → sourceFailure d k (Fintype.card G) A T X < 1 := by
  let L := degree d
  have hL : 2 ≤ L := (degree_gates d).1
  have hβ := margin_pos d
  have hR := rowConstant_pos d
  have hMlim := (M_top hL).inv_tendsto_atTop.const_mul (2* (positiveBlocks L).card : ℝ)
  rw [mul_zero] at hMlim
  filter_upwards [variance_small d hL hβ,external_small d hL hβ hR,size_small hd hL,
    eventually_influence d hL,collision_gate hL,hMlim.eventually_le_const (by norm_num : (0:ℝ)<1/10),
    eventually_ge_atTop 1] with k hv he hs hi hg hblock hk
  intro G _ _ _ hp hp4 A T X hA hT
  let p := Fintype.card G
  let θ := theta L k
  let m := M L k
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (k:ℝ)^2 ≤ p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := (sq_pos_of_pos (zero_lt_one.trans_le hk')).trans_le hp'
  have hθ : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hk') _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk' (neg_nonpos.mpr (gates hL).sparse_thinning_pos.le)
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le (M_one hL hk)
  have hT' : (T.card:ℝ) ≤ d*(k:ℝ) := by exact_mod_cast hT
  have hB := inverseNewtonBound_le (coeff d) L hθ hθ1 zero_le_one
    (fun i _ => Scalar.abs_newtonCoeff_le_one (d:=d+1) (degree_gates d).2.1.pos i)
  rw [one_mul] at hB
  have hB0 := inverseNewtonBound_nonneg (coeff d) L θ
  have hv' : ((T.card:ℝ)*θ*(1-θ)*((k:ℝ)*(2*inverseNewtonBound (coeff d) L θ))^2) /
      (margin d*p/256)^2 ≤ 1/10 := by
    apply (div_le_iff₀ (by positivity : 0 < (margin d*p/256)^2)).2
    calc
      _ ≤ (d*(k:ℝ)*θ*1)*((k:ℝ)*(2*scalarCap L k))^2 := by
        have hh : 0 ≤ 1-θ := by linarith
        gcongr
        all_goals first | linarith | exact hB
      _ ≤ (1/10)*(margin d*(k:ℝ)^2/256)^2 := by simpa only [mul_one] using hv
      _ ≤ _ := by gcongr
  have he' : (5:ℝ)*(T.card:ℝ)^2*θ*(∑ j ∈ Finset.range L, ((m-1).choose j : ℝ)) /
      externalCap d p ≤ 1/10 := by
    apply (div_le_iff₀ (show 0 < externalCap d p by unfold externalCap; positivity)).2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hT' 2) (by norm_num)) hθ.le)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans (he.trans (by unfold externalCap; gcongr))
  let Z := (Finset.univ : Finset G) \ X
  have hz : Z.card ≤ p := Finset.card_le_univ _
  let μ := meanBound L (perMean d L) p k
  let Δ := overlapBound L (overlapConstant d L) k
  have hμ := perMean_pos d L
  have hΔ := overlap_pos d L
  have hmpos : 0 < μ := by unfold μ meanBound; positivity
  have hdpos : 0 < Δ := by unfold Δ overlapBound; positivity
  have hb (b : ℕ × ℕ) (hb : b ∈ positiveBlocks L) := block_estimates d L k p k Z.card T.card
    (codeCap k) b.1 b.2 θ hk le_rfl hz hp4 hT (M_one hL hk) ((mem_positiveBlocks L b).mp hb).2.2.2 hθ hθ1 hg
  have hb' : (∑ b ∈ positiveBlocks L,
      ((Z.card:ℝ)*(m:ℝ)^b.1*amplitude L*((T.card:ℝ)*(2/k))^b.2 / μ +
      overlapExpectationBound k Z.card T.card b.1 b.2 m (codeCap k) θ (amplitude L) (2/k) / Δ)) ≤ 1/10 := by
    calc
      _ ≤ ∑ _b ∈ positiveBlocks L, ((m:ℝ)⁻¹ + (m:ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro b hmem
        apply add_le_add
        · apply (div_le_iff₀ hmpos).2
          refine (hb b hmem).1.trans_eq ?_
          change _ = (m:ℝ)⁻¹*(perMean d L*p*(m:ℝ)^(L+1))
          rw [pow_succ]; field_simp
          rfl
        · apply (div_le_iff₀ hdpos).2
          refine (hb b hmem).2.trans_eq ?_
          change _ = (m:ℝ)⁻¹*(overlapConstant d L*(k:ℝ)^3*(m:ℝ)^(2*L+1))
          rw [pow_succ]; field_simp
          exact (pow_succ (m:ℝ) (2*L)).symm
      _ = 2*((positiveBlocks L).card:ℝ)*(m:ℝ)⁻¹ := by simp; ring
      _ ≤ _ := hblock
  unfold sourceFailure failureBudget
  rw [hA]
  exact (add_le_add (add_le_add (add_le_add (add_le_add hv' hs) he') hi) hb').trans_lt (by norm_num)

end
end G39Certificate

end

section
namespace G39Certificate
open Green39BudgetPowers G39Sparse Green39Submission
open ProtectedScores DescriptorPrior SourceCanonicalMask ConditionalMean HypergeometricCalibration
open DescriptorAsymptotics SparseObstruction SparseSourceExtraction Filter
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem select_parent {d k J : ℕ} (hd : 0 < d) (hk : 1 ≤ k)
    (hp : k^2 ≤ Fintype.card G) (hJ : J ≤ codeCap k)
    (A T X : Finset G) (hgate : CommonInputGate A J (centers k))
    (hT : T.card ≤ d*k) (hX : X.card ≤ maskAllowance (degree d) k)
    (hprof : ∀ x : G, x ∉ X → (representationCount A T x : ℝ) ≤ profileThreshold (degree d) k)
    (hholes : ((holeSet A T).card : ℝ) < margin d/128 * Fintype.card G)
    (hD : (MixedEnergy.highCenters A T ((k:ℝ)^(3/4:ℝ))).card ≤ centers k)
    (hs : DeterministicBudgets d (degree d) k (margin d))
    (hprior : ∀ t : SourceDescriptor G,
      SizeCaps (epsilonSparse (degree d)) (2*d) k t →
      (t.2.2.2.card : ℝ) ≤ budgetSourceUpper d (epsilonSparse (degree d)) k →
      PriorSizeBounds k t ∧ BudgetPriorConditions d k (theta (degree d) k) t)
    (hscalar : ∀ r : ℕ, ScalarThinning.meanPolynomial (coeff d) (degree d) (theta (degree d) k) r ≤
      (if r=0 then 1 else 0) + margin d/256)
    (hsmall : sourceFailure d k (Fintype.card G) A T X < 1) :
    ∃ D E S : Finset G, S ⊆ T ∧ G39Sparse.SourceCertificate d (degree d) k (coeff d) (margin d)
      (meanConstant d (degree d)) (overlapConstant d (degree d)) A X D E S := by
  classical
  let p := Fintype.card G
  let L := degree d
  let θ := theta L k
  let D := MixedEnergy.highCenters A T ((k:ℝ)^(3/4:ℝ))
  have hL : 2 ≤ L := (degree_gates d).1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (k:ℝ)^2 ≤ p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := lt_of_lt_of_le (by positivity : 0 < (k:ℝ)^2) hp'
  have hθ : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hk') _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk' (neg_nonpos.mpr (gates hL).sparse_thinning_pos.le)
  have hm := zero_lt_one.trans_le (M_one hL hk)
  have hβ := margin_pos d
  have hR := rowConstant_pos d
  have habs := Scalar.abs_newtonCoeff_le_one (d:=d+1) (degree_gates d).2.1.pos
  have hcode : CodegreeMultiplicity.NonzeroCodegreeBound A (codeCap k) := fun x hx => (hgate.1 x hx).trans hJ
  obtain ⟨E,hEA,hE,hclean₆⟩ := hgate.2 D hD
  have hclean (x : G) : representationCount (A \ E) D x ≤ 5 := by have := hclean₆ x; omega
  have hprofile (x : G) (hx : x ∉ X) : representationCount A T x ≤ M L k := by
    exact_mod_cast (hprof x hx).trans (M_bounds hL hk).1
  have hQ (v : G) (hv : v ∉ D) : (T.filter (fun t => t-v ∈ A)).card ≤ ordinaryCap k :=
    Nat.le_floor (MixedEnergy.ordinaryOverlap_le_of_not_mem_highCenters hv)
  have hμ := perMean_pos d L
  have hΔ := overlap_pos d L
  have hμcap : 0 < meanBound L (perMean d L) p k := by unfold meanBound; positivity
  have hΔcap : 0 < overlapBound L (overlapConstant d L) k := by unfold overlapBound; positivity
  have hroot : 0 < rootThreshold d L k := by unfold rootThreshold rootConstant; positivity
  obtain ⟨S,hST,_,hscore,hsize,hExt,hinf,hguards⟩ := exists_source_with_budgets
    (coeff d) A E T D X (positiveBlocks L) L (M L k) (ordinaryCap k) (codeCap k) 5 (d*k) (moment L)
    (fun _ => rootThreshold d L k) hθ hθ1
    (by positivity : 0 < margin d * p/256)
    (by unfold externalCap; positivity : 0 < externalCap d p)
    (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ amplitude L) (by positivity : (0:ℝ) ≤ 2/k)
    hμcap hΔcap hscalar hEA hT (Nat.mul_pos hd hk) hprofile hQ hcode (fun x _ => hclean x)
    (fun _ _ => hroot) (Nat.le_add_left 1 _) hsmall
  let t := (D,E,protectedInputs A E S D,S)
  have hS : (S.card:ℝ) ≤ d * G39Sparse.sourceScale L k + (d * G39Sparse.sourceScale L k)^(3/4:ℝ) := by
    simpa only [G39Sparse.sourceScale_eq hk, Nat.cast_mul,mul_assoc] using hsize
  have hs1 : 1 ≤ (d:ℝ) * G39Sparse.sourceScale L k := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hd) (Real.one_le_rpow hk' (by linarith [(gates hL).epsilon_order,(gates hL).rich_thinning]))
  have hc : (S.card:ℝ) ≤ 2*d*G39Sparse.sourceScale L k := by
    have hu := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (3/4:ℝ) ≤ 1)
    rw [Real.rpow_one] at hu
    linarith
  have hSc : S.card ≤ cap d L k := Nat.le_floor hc
  have hcaps : SizeCaps (epsilonSparse L) (2*d) k t :=
    SizeCaps.of_actual_protection hD hE (card_protectedInputs_le A E S D 5 (fun x _ => hclean x))
      (by change (S.card:ℝ) ≤ 2*d*(k*theta L k); rwa [← G39Sparse.sourceScale_eq hk])
  obtain ⟨sizes,cal⟩ := hprior t hcaps (by
    change (S.card:ℝ) ≤ d*(k*theta L k) + (d*(k*theta L k))^(3/4:ℝ)
    rwa [← G39Sparse.sourceScale_eq hk])
  have hcoef (c j : ℕ) (hcj : c+j ≤ L) : |shiftedCoeff (coeff d) θ c j| ≤ amplitude L/θ^(c+j) := by
    simpa only [one_mul,div_eq_mul_inv,inv_pow] using
      abs_shiftedCoeff_le_fixed_amplitude (coeff d) L hθ hθ1 zero_le_one (fun i _ => habs i) c j hcj
  have hF : sourceForcedSet t ⊆ A := by
    rw [show sourceForcedSet t = (A \ E) ∩ (S - D) from sourceForcedSet_protectedInputs ..]
    exact Finset.inter_subset_left.trans Finset.sdiff_subset
  have hobs := SourceGuardAdapters.observableGuards_of_majorizer_bounds (coeff d) A T X k L t
    hF hST sizes.remainder_le_free hθ.le (by positivity : 0 ≤ amplitude L) hμcap.le
    sizes.density_le hcoef hguards
  have hbad : (T.card*5*(1+D.card*codeCap k)) ≤ badCap d k :=
    Nat.mul_le_mul (Nat.mul_le_mul_right 5 hT) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) 1)
  have hmask : (X.card:ℝ)+(T.card*5*(1+D.card*codeCap k):ℕ) ≤
      (maskAllowance L k:ℝ)+(badCap d k:ℝ) := by exact_mod_cast Nat.add_le_add hX hbad
  have hSc' : (S.card:ℝ) ≤ cap d L k := by exact_mod_cast hSc
  let B := inverseNewtonBound (coeff d) L θ
  have hB : B ≤ scalarCap L k := by
    change inverseNewtonBound (coeff d) L θ ≤ 2^L*(θ⁻¹)^L
    simpa only [one_mul] using inverseNewtonBound_le (coeff d) L hθ hθ1 zero_le_one (fun i _ => habs i)
  have hB0 : 0 ≤ B := inverseNewtonBound_nonneg ..
  refine ⟨D,E,S,hST,hD,hEA,hE,hclean,hSc,hS,?_,?_,?_⟩
  · apply masked_prior A E S D T X hST hcode hclean cal hExt
    · exact (add_le_add hmask (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hSc' 2)
        (by norm_num))).trans (hs.excluded.trans (by gcongr))
    · exact (mul_le_mul hB hmask (by positivity) (hB0.trans hB)).trans (hs.masked.trans (by gcongr))
  · convert hobs using 1
    unfold meanBound meanConstant blocks
    ring
  · intro Y hY hb
    have hYE : Y ⊆ A \ E := by
      intro u hu
      obtain ⟨huA,huP⟩ := Finset.mem_sdiff.mp (hY hu)
      exact Finset.mem_sdiff.mpr ⟨huA,fun he => huP (Finset.mem_union_left _ he)⟩
    have hdel := MaskedScoreDeletion.fullScore_delete_upper_of_restricted_bounds (coeff d) L
      (by omega) hθ hθ1 zero_le_one (show 0 ≤ (L:ℝ)*rootThreshold d L k by positivity)
      (fun i _ => habs i) (A \ E) Y S X (budget L k) hYE hb (fun u hu => by simpa using hinf u (hY hu))
    have hE' : (E.card:ℝ) ≤ (30*centers k:ℕ) := by exact_mod_cast hE
    have heS : (E.card:ℝ)*S.card*(2*B) ≤ (30*centers k:ℕ)*(cap d L k:ℝ)*(2*scalarCap L k) := by gcongr
    have heX : 2*B*(X.card:ℝ) ≤ 2*scalarCap L k*(maskAllowance L k:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) (by exact_mod_cast hX)
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hB0.trans hB))
    have hβp := mul_le_mul_of_nonneg_left hp' hβ.le
    linarith only [hdel,hscore,hholes,heS,heX,hs.score,hβp]

end
end G39Certificate

end

section
namespace G39Certificate
open Filter Topology Green39BudgetPowers G39Sparse Green39Submission
open ProtectedScores HypergeometricCalibration SparseObstruction
noncomputable section

theorem eventually_codeCap : ∀ᶠ p : ℕ in atTop, Parameters.J p ≤ codeCap (Nat.sqrt p) := by
  have h := Green39Submission.Asymptotics.J_add_one_mul_sqrt_rpow_tendsto_zero (a:=-(1/16)) (by norm_num)
  filter_upwards [h.eventually_le_const zero_lt_one,Green39Submission.Asymptotics.nat_sqrt_tendsto_atTop.eventually_ge_atTop 1]
    with p hp hk
  have hk' : (0:ℝ) < Nat.sqrt p := by exact_mod_cast hk
  rw [Real.rpow_neg hk'.le,← div_eq_mul_inv] at hp
  exact Nat.le_floor ((show (Parameters.J p:ℝ) ≤ (Parameters.J p:ℝ)+1 by linarith).trans
    ((div_le_one (Real.rpow_pos_of_pos hk' _)).mp hp))

theorem source_obligation (d : ℕ) (hd : 0 < d) :
    SourceObligation d (coeff d) (margin d)
      (meanConstant d (degree d)) (overlapConstant d (degree d)) := by
  let _ : Inhabited RichBudget := ⟨⟨d,hd⟩⟩
  let L := degree d
  have hL := (degree_gates d).2.1
  have hβ := margin_pos d
  have ht : Tendsto (theta L) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (budget_power_gates d).sparse_thinning_pos).comp tendsto_natCast_atTop_atTop
  have hscalar := ScalarThinning.eventually_meanPolynomial_le (coeff d) L (Scalar.newtonCoeff_zero hL.pos)
    (Scalar.newtonCoeff_top_neg hL) (fun r hr => by
      change ∑ j ∈ Finset.range (Scalar.budgetDegree d + 1),
        Scalar.newtonCoeff (Scalar.budgetDegree d) (d+1) j * (r.choose j : ℝ) ≤ 0
      simpa only [if_neg (Nat.ne_of_gt hr)] using Scalar.budget_newton_minorizes d r)
    (show 0 < margin d / 256 by positivity)
  have hks := Green39Submission.Asymptotics.prime_sqrt_tendsto_atTop
  have hps := Green39Submission.Asymptotics.prime_val_tendsto_atTop
  filter_upwards [hks.eventually (eventually_deterministic d (degree_gates d).1 hβ),
    hks.eventually (eventually_failure.{0} d hd),hks.eventually (ht.eventually hscalar),
    eventually_prime_sparse_budget_prior d,hps.eventually eventually_codeCap,
    hps.eventually HighCenters.eventually_highCenter_coefficient] with p hdet hfail hsc hprior hJ hHC
  intro A hA hgate T hT X hX hprof hholes
  let k := Nat.sqrt (p:ℕ)
  have hk : 1 ≤ k := hHC.1
  have hpp : k^2 ≤ Fintype.card (ZMod (p:ℕ)) := by rw [ZMod.card]; exact Nat.sqrt_le' _
  have hp4 : Fintype.card (ZMod (p:ℕ)) ≤ 4*k^2 := by
    rw [ZMod.card]
    exact (Nat.lt_succ_sqrt' _).le.trans (by nlinarith [Nat.mul_le_mul_left k hk])
  have hsmall := hfail (ZMod (p:ℕ)) hpp hp4 A T X hA hT
  have hD := HighCenters.highCenters_card_le_H hk hA hT hgate.1 hHC.2
  obtain ⟨D,E,S,_,hcert⟩ := select_parent hd hk hpp hJ A T X hgate hT hX hprof hholes hD hdet hprior
    (hsc (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (neg_nonpos.mpr (budget_power_gates d).sparse_thinning_pos.le))) hsmall
  exact ⟨D,E,S,hcert⟩

theorem fixed_constants (d : ℕ) (hd : 0 < d) :
    ∃ Cμ Cδ : ℝ, 0 ≤ Cμ ∧ 0 < Cδ ∧ SourceObligation d
      (Scalar.newtonCoeff (degree d) (d+1)) (Scalar.budgetMargin (degree d) (d+1)) Cμ Cδ :=
  ⟨meanConstant d (degree d),overlapConstant d (degree d),
    mul_nonneg (Nat.cast_nonneg _) (perMean_pos ..).le,overlap_pos ..,source_obligation d hd⟩

end
end G39Certificate

end


theorem OMA.disproof : ¬ (type_of% @Green39.green_39.variant_theta) :=
  G39Integration.disproof_of_certificate G39Certificate.fixed_constants
