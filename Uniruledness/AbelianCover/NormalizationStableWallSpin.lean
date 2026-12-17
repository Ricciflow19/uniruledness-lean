import Uniruledness.AbelianCover.NormalizationExceptionalWallSpinObstruction

/-! The exceptional wall remains non-Spin after adding trivial normal
directions, as required when the normalization lies in a bordism. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Module

noncomputable section

private abbrev WallIndex := Fin 3 × Fin 2
private abbrev Stable (K : Type*) := WallIndex ⊕ K → ℝ

variable {K : Type*} [Fintype K] [DecidableEq K]

def stabilizedExceptionalWallBasis : Basis (WallIndex ⊕ K) ℝ (Stable K) := Pi.basisFun ℝ _

def stabilizedExceptionalWallQuadraticForm : QuadraticForm ℝ (Stable K) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : WallIndex ⊕ K => (-1 : ℝ))

theorem stabilizedExceptionalWallBasis_unit (j : WallIndex ⊕ K) :
    stabilizedExceptionalWallQuadraticForm (stabilizedExceptionalWallBasis j) = -1 := by
  rw [stabilizedExceptionalWallQuadraticForm, QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single j]
  · simp [stabilizedExceptionalWallBasis, Pi.basisFun_apply]
  · intro k _ hk
    simp [stabilizedExceptionalWallBasis, Pi.basisFun_apply, hk]
  · simp

theorem stabilizedExceptionalWallBasis_orthogonal :
    Pairwise fun j k : WallIndex ⊕ K => stabilizedExceptionalWallQuadraticForm.IsOrtho (stabilizedExceptionalWallBasis j) (stabilizedExceptionalWallBasis k) := by
  intro j k hjk
  rw [QuadraticMap.isOrtho_def]
  simp only [stabilizedExceptionalWallQuadraticForm, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = j
  · subst v
    simp [stabilizedExceptionalWallBasis, Pi.basisFun_apply, hjk]
  · simp [stabilizedExceptionalWallBasis, Pi.basisFun_apply, Pi.single_apply, hv]

private def stabilize (v : WallIndex → ℝ) : Stable K := Sum.elim v 0

def normalizationExceptionalWallStabilizedColumn (z : ℂ) (j : WallIndex ⊕ K) : Stable K :=
  j.elim (fun i => stabilize (normalizationExceptionalWallRealTransition z (exceptionalWallComplexAxis i)))
    (fun i => stabilizedExceptionalWallBasis (Sum.inr i))

private theorem stableWallRotatedAxis_eq (t : ℝ) (i : Fin 3) (j : Fin 2) :
    normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) (Sum.inl (i, j) : WallIndex ⊕ K) =
      exceptionalWallRotatedAxis (fun k => stabilizedExceptionalWallBasis (Sum.inl k : WallIndex ⊕ K)) t i j := by
  change stabilize (normalizationExceptionalWallRealTransition (exceptionalWallCircle t)
    (exceptionalWallComplexAxis (i, j))) = _
  rw [normalizationExceptionalWallRealTransition_eq _ (exceptionalWallCircle_ne_zero _),
    toricExceptionalWallDerivative_real_column]
  funext k
  rcases k with k | k
  · fin_cases j <;> simp [stabilize, exceptionalWallRotatedAxis, exceptionalWallRealBasis,
      stabilizedExceptionalWallBasis, Pi.basisFun_apply, Pi.single_apply]
  · fin_cases j <;> simp [stabilize, exceptionalWallRotatedAxis, stabilizedExceptionalWallBasis, Pi.basisFun_apply]

private theorem stableWallSpinPath_fixes_added_axes (t : ℝ) (j : K) :
    let Q := stabilizedExceptionalWallQuadraticForm (K := K)
    let b := stabilizedExceptionalWallBasis (K := K)
    let r := exceptionalWallSpinPath Q (fun i => b (Sum.inl (i, 0))) (fun i => b (Sum.inl (i, 1))) t
    r * ι Q (b (Sum.inr j)) * star r = ι Q (b (Sum.inr j)) := by
  let Q := stabilizedExceptionalWallQuadraticForm (K := K)
  let b := stabilizedExceptionalWallBasis (K := K)
  let R (i : Fin 3) := cliffordPlaneRotor Q (b (Sum.inl (i, 0))) (b (Sum.inl (i, 1))) (exceptionalWallSpinHalfAngle t i)
  let x := ι Q (b (Sum.inr j))
  have hFix (i : Fin 3) : R i * x * star (R i) = x :=
    cliffordPlaneRotor_fixes_orthogonal Q _ _ _ (stabilizedExceptionalWallBasis_unit _) (stabilizedExceptionalWallBasis_unit _)
      (stabilizedExceptionalWallBasis_orthogonal (by intro h; exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (Sum.inl.inj h))))
      (stabilizedExceptionalWallBasis_orthogonal (by simp)) (stabilizedExceptionalWallBasis_orthogonal (by simp)) _
  change (R 0 * R 1 * R 2) * x * star (R 0 * R 1 * R 2) = x
  calc
    _ = R 0 * (R 1 * (R 2 * x * star (R 2)) * star (R 1)) * star (R 0) := by
      simp only [star_mul, mul_assoc]
    _ = _ := by rw [hFix, hFix, hFix]

/-- The stable exceptional-wall Spin path acts on each column by the
actual tangent transition and fixes all the added directions. -/
theorem normalizationExceptionalWallStableSpinPath_column (t : ℝ) (j : WallIndex ⊕ K) :
    let Q := stabilizedExceptionalWallQuadraticForm (K := K)
    let b := stabilizedExceptionalWallBasis (K := K)
    let r := exceptionalWallSpinPath Q (fun i => b (Sum.inl (i, 0))) (fun i => b (Sum.inl (i, 1))) t
    r * ι Q (b j) * star r = ι Q (normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) j) := by
  let Q := stabilizedExceptionalWallQuadraticForm (K := K)
  let b := stabilizedExceptionalWallBasis (K := K)
  cases j with
  | inl k =>
    obtain ⟨i, j⟩ := k
    rw [stableWallRotatedAxis_eq]
    exact exceptionalWallSpinPath_conjugation_axis Q (fun k => b (Sum.inl k))
      (fun _ => stabilizedExceptionalWallBasis_unit _) (fun _ _ h => stabilizedExceptionalWallBasis_orthogonal
        (Sum.inl_injective.ne h)) t i j
  | inr j => exact stableWallSpinPath_fixes_added_axes t j

set_option maxHeartbeats 3500000 in
/-- The actual exceptional-wall clutching action, extended by the
identity on any finite set of extra axes, has no continuous Spin
lift around the equator. -/
theorem normalizationExceptionalWallStableTransition_no_spinLift :
    let Q := stabilizedExceptionalWallQuadraticForm (K := K)
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ s : C(Metric.sphere (0 : ℂ) 1, CliffordAlgebra Q),
      (∀ z, s z ∈ spinGroup Q) ∧
      ∀ (z : Metric.sphere (0 : ℂ) 1) (j : WallIndex ⊕ K),
        s z * ι Q (stabilizedExceptionalWallBasis j) * star (s z) = ι Q (normalizationExceptionalWallStabilizedColumn z.val j) := by
  let Q := stabilizedExceptionalWallQuadraticForm (K := K)
  let b := stabilizedExceptionalWallBasis (K := K)
  let : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  change ¬ ∃ s : C(Metric.sphere (0 : ℂ) 1, CliffordAlgebra Q),
    (∀ z, s z ∈ spinGroup Q) ∧
    ∀ (z : Metric.sphere (0 : ℂ) 1) (j : WallIndex ⊕ K),
      s z * ι Q (b j) * star (s z) = ι Q (normalizationExceptionalWallStabilizedColumn z.val j)
  rintro ⟨s, hS, hLift⟩
  let u (i : Fin 3) := b (Sum.inl (i, 0))
  let v (i : Fin 3) := b (Sum.inl (i, 1))
  have hOrtho (i : Fin 3) : Q.IsOrtho (u i) (v i) :=
    stabilizedExceptionalWallBasis_orthogonal (by intro h; exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (Sum.inl.inj h)))
  apply exceptionalWallSpinPath_no_periodicLift Q b stabilizedExceptionalWallBasis_unit stabilizedExceptionalWallBasis_orthogonal u v
    (fun _ => stabilizedExceptionalWallBasis_unit _) (fun _ => stabilizedExceptionalWallBasis_unit _) hOrtho
  refine ⟨s ∘ exceptionalWallUnitCirclePath, s.continuous.comp exceptionalWallUnitCirclePath.continuous,
    fun t => congrArg s (exceptionalWallUnitCirclePath_periodic t), fun t => hS (exceptionalWallUnitCirclePath t), ?_⟩
  intro t j
  have h := hLift (exceptionalWallUnitCirclePath t) j
  cases j with
  | inl k =>
    obtain ⟨i, j⟩ := k
    have hEq := exceptionalWallSpinPath_conjugation_axis Q (fun k => b (Sum.inl k))
      (fun _ => stabilizedExceptionalWallBasis_unit _) (fun _ _ h => stabilizedExceptionalWallBasis_orthogonal (Sum.inl_injective.ne h)) t i j
    exact h.trans ((congrArg (ι Q) (stableWallRotatedAxis_eq (K := K) t i j)).trans hEq.symm)
  | inr j =>
    exact h.trans (stableWallSpinPath_fixes_added_axes t j).symm

end

end Uniruledness.AbelianCover
