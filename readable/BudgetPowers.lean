import FormalConjectures.GreensOpenProblems.«39»

/-!
# Parameter inequalities for the square-root translate budget

Jordan's rich and sparse probability estimates use powers of the slice size
whose exponents depend on a fixed odd degree. These lemmas verify the
comparisons symbolically for every integer budget and every real degree at least two.
-/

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

/-- The power comparisons used by both source selections and by both descriptor tails. -/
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

/-- Writing the degree as two plus a nonnegative real leaves a polynomial
with nonnegative coefficients for each strict comparison after clearing denominators. -/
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
