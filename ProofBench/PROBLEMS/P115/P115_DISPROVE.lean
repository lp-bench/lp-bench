import ProofBench.PROBLEMS.P115.P115

/-- **Disprove version of P115.**  For some `k ≥ ℓ ≥ 2`, `v(k + 1, ℓ - 1) > v(k, ℓ)`. -/
theorem P115_disprove :
    ¬ ∀ (k ℓ : ℕ) (hn : k ≥ ℓ) (hℓ : ℓ ≥ 2),
      vdW_mixed k ℓ (by omega) (by omega) ≥ vdW_mixed (k + 1) (ℓ - 1) (by omega) (by omega) := by
  sorry
