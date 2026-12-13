import Mathlib.Probability.ProbabilityMassFunction.Constructions

open scoped ENNReal

noncomputable section

open scoped Classical in
/-- The uniform law on a nonempty finset `s`, as a probability mass function: the definition
`PMF.uniformOfFinset` of Mathlib before v4.36.0, which now has the uniform law as a measure only
(`MeasureTheory.Measure.uniformOfFinset`). -/
def uniformPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl fun a ha => ite_eq_left ha, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (ENNReal.natCast_ne_top _))
    (fun _ ha => ite_eq_right ha)

/-- The uniform law on a nonempty finite type, as a probability mass function: the definition
`PMF.uniformOfFintype` of Mathlib before v4.36.0. -/
def uniformPMFOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformPMF Finset.univ Finset.univ_nonempty

open scoped Classical in
/-- The support of `uniformPMF s hs` is `s`. -/
theorem support_uniformPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (uniformPMF s hs).support = s := by
  ext a
  by_cases ha : a ∈ s <;> simp [uniformPMF, PMF.support_ofFinset, ha]

end
