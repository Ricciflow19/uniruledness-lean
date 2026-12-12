import Uniruledness.AbelianCover.CliffordPlaneSpinAction
import Uniruledness.AbelianCover.ExceptionalWallSpinPath

/-!
# The action of the exceptional-wall Spin path on the six coordinate axes
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

private def cliffordAdjoint (a : CliffordAlgebra Q) : CliffordAlgebra Q →ₗ[ℝ] CliffordAlgebra Q :=
  (LinearMap.mulRight ℝ (star a)).comp (LinearMap.mulLeft ℝ a)

private theorem cliffordAdjoint_mul_apply (a b x : CliffordAlgebra Q) :
    cliffordAdjoint Q (a * b) x = cliffordAdjoint Q a (cliffordAdjoint Q b x) := by
  change (a * b) * x * star (a * b) = a * (b * x * star b) * star a
  simp only [star_mul, mul_assoc]

/-- The two columns of the real rotation on each of the three complex axes. -/
def exceptionalWallRotatedAxis (e : Fin 3 × Fin 2 → M) (t : ℝ) (i : Fin 3) : Fin 2 → M :=
  let θ := 2 * exceptionalWallSpinHalfAngle t i
  ![Real.cos θ • e (i, 0) + Real.sin θ • e (i, 1),
    (-Real.sin θ) • e (i, 0) + Real.cos θ • e (i, 1)]

/-- The Spin path acts by diagonal plane rotations on the six real axes. -/
theorem exceptionalWallSpinPath_conjugation_axis (e : Fin 3 × Fin 2 → M)
    (he : ∀ k, Q (e k) = -1) (ho : Pairwise fun k l => Q.IsOrtho (e k) (e l))
    (t : ℝ) (i : Fin 3) (j : Fin 2) :
    let r := exceptionalWallSpinPath Q (fun k => e (k, 0)) (fun k => e (k, 1)) t
    r * ι Q (e (i, j)) * star r = ι Q (exceptionalWallRotatedAxis e t i j) := by
  let a k := exceptionalWallSpinHalfAngle t k
  let R (k : Fin 3) := cliffordPlaneRotor Q (e (k, 0)) (e (k, 1)) (a k)
  let A (k : Fin 3) := cliffordAdjoint Q (R k)
  have hPair (k : Fin 3) : Q.IsOrtho (e (k, 0)) (e (k, 1)) :=
    ho (fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h))
  have hSin (k : Fin 3) : Real.sin (2 * a k) = 2 * Real.cos (a k) * Real.sin (a k) := by
    rw [Real.sin_two_mul]
    ring
  have hRotate (i : Fin 3) (j : Fin 2) :
      A i (ι Q (e (i, j))) = ι Q (exceptionalWallRotatedAxis e t i j) := by
    fin_cases j
    · change R i * ι Q (e (i, 0)) * star (R i) =
        ι Q (Real.cos (2 * a i) • e (i, 0) + Real.sin (2 * a i) • e (i, 1))
      rw [Real.cos_two_mul, hSin]
      exact cliffordPlaneRotor_conjugation_first Q _ _ (he _) (he _) (hPair i) (a i)
    · change R i * ι Q (e (i, 1)) * star (R i) =
        ι Q ((-Real.sin (2 * a i)) • e (i, 0) + Real.cos (2 * a i) • e (i, 1))
      rw [Real.cos_two_mul, hSin]
      exact cliffordPlaneRotor_conjugation_second Q _ _ (he _) (he _) (hPair i) (a i)
  have hFix (k i : Fin 3) (hki : k ≠ i) (j : Fin 2) : A k (ι Q (e (i, j))) = ι Q (e (i, j)) :=
    cliffordPlaneRotor_fixes_orthogonal Q _ _ _ (he _) (he _) (hPair k)
      (ho (fun h => hki (congrArg Prod.fst h))) (ho (fun h => hki (congrArg Prod.fst h))) (a k)
  have hFixSpan (k i : Fin 3) (hki : k ≠ i) (c d : ℝ) :
      A k (ι Q (c • e (i, 0) + d • e (i, 1))) = ι Q (c • e (i, 0) + d • e (i, 1)) := by
    simp only [map_add, map_smul, hFix k i hki]
  have hFixRotated (k i : Fin 3) (hki : k ≠ i) (j : Fin 2) :
      A k (ι Q (exceptionalWallRotatedAxis e t i j)) = ι Q (exceptionalWallRotatedAxis e t i j) := by
    fin_cases j
    · exact hFixSpan k i hki _ _
    · exact hFixSpan k i hki _ _
  change cliffordAdjoint Q (R 0 * R 1 * R 2) (ι Q (e (i, j))) = _
  rw [cliffordAdjoint_mul_apply, cliffordAdjoint_mul_apply]
  change A 0 (A 1 (A 2 (ι Q (e (i, j))))) = _
  fin_cases i
  · change A 0 (A 1 (A 2 (ι Q (e (0, j))))) = ι Q (exceptionalWallRotatedAxis e t 0 j)
    rw [hFix 2 0 (by decide), hFix 1 0 (by decide), hRotate]
  · change A 0 (A 1 (A 2 (ι Q (e (1, j))))) = ι Q (exceptionalWallRotatedAxis e t 1 j)
    rw [hFix 2 1 (by decide), hRotate, hFixRotated 0 1 (by decide)]
  · change A 0 (A 1 (A 2 (ι Q (e (2, j))))) = ι Q (exceptionalWallRotatedAxis e t 2 j)
    rw [hRotate, hFixRotated 1 2 (by decide), hFixRotated 0 2 (by decide)]

end

end Uniruledness.AbelianCover
