import ReadableRoot

/-! The quantitative consequence of the two failure estimates in the readable proof. -/

open Filter Topology Green39Submission Green39BudgetPowers

namespace Green39Archive

private theorem few_holes_subset {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {d k : ℕ} {γ : ℝ} (A T : Finset G) (ht : T.card ≤ d * k)
    (hh : ((holeSet A T).card : ℝ) < γ * Fintype.card G) :
    Green39Rich.bad d k A ∨ ¬ Integration.SparseHoleObstruction A (d * k)
      (G39Sparse.profileThreshold (degree d) k) (G39Sparse.maskAllowance (degree d) k) γ := by
  by_cases hr : Green39Rich.bad d k A
  · exact Or.inl hr
  right
  intro hs
  let X := Integration.richTargets A T (Green39Rich.threshold d k)
  have hx : X.card < Green39Rich.allowance d k := lt_of_not_ge (fun h => hr ⟨T, ht, h⟩)
  exact (not_lt_of_ge (hs T ht X hx.le (fun x h => le_of_not_gt (fun hm =>
    h ((Integration.mem_richTargets A T _ x).2 hm))))) hh

/-- For each fixed positive budget, the probability of even one translate set
leaving fewer than a positive fraction of the group uncovered tends to zero. -/
theorem linear_holes (d : ℕ) (hd : 0 < d) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun p : PrimeIndex =>
      uniformProb (exactSlice (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt p))
        (fun A => ∃ T : Finset (ZMod (p : ℕ)), T.card ≤ d * Nat.sqrt p ∧
          ((holeSet A T).card : ℝ) < γ * (p : ℕ))) atTop (𝓝 0) := by
  obtain ⟨Cμ, Cδ, hμ, hδ, hc⟩ := G39Certificate.fixed_constants d hd
  have hβ := Scalar.budgetMargin_pos (degree_gates d).2.2
  have hs := G39Sparse.squareRoot_sparse_limit d (Scalar.newtonCoeff_top_neg (degree_gates d).2.1)
    hβ hμ hδ hc
  refine ⟨_, div_pos hβ (by norm_num : (0 : ℝ) < 128), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (Green39Rich.rich_failure_limit d).add hs)
    (Eventually.of_forall fun _ => uniformProb_nonneg _ _)
  apply Eventually.of_forall
  intro p
  refine (uniformProb_mono _ _ _ ?_).trans (uniformProb_or_le _ _ _)
  rintro A _ ⟨T, ht, hh⟩
  exact few_holes_subset A T ht (by simpa only [ZMod.card] using hh)

example : ¬ (type_of% @_root_.Green39.green_39.variant_theta) := _root_.OMA.disproof
#print axioms Green39Archive.linear_holes

end Green39Archive
