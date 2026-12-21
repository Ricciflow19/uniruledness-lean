import Uniruledness.AbelianCover.ProjectiveCoordinatePositivePotential
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# A constant Kähler form on a translation atlas
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {I M J : Type*} [Fintype I] [TopologicalSpace M]
private abbrev V := I → ℂ

/-- The positive constant form obtained from the affine projective
potential at the origin. It descends through translation charts. -/
theorem translationAtlas_exists_positiveClosedOneOneForm (c : J → OpenPartialHomeomorph M (V (I := I)))
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      fderiv ℂ ((c i).symm.trans (c j)) x = ContinuousLinearMap.id ℂ (V (I := I))) :
    let A := fun i j x => fderiv ℂ ((c i).symm.trans (c j)) x
    ∃ form : closedChartTwoForms c A, form ∈ realOneOneChartForms c A ∧
      ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (form.val i x) := by
  let A := fun i j x => fderiv ℂ ((c i).symm.trans (c j)) x
  let b := extDeriv (complexPotentialOneForm projectiveCoordinatePotential) (0 : V (I := I))
  have hB : PositiveOnComplexLines b := projectiveCoordinatePotential_complexLine_pos _
  have hSmooth : ContDiffAt ℝ 2 (projectiveCoordinatePotential : V (I := I) → ℝ) 0 :=
    (projectiveCoordinateNorm_smooth.contDiffAt.of_le (by simp)).log (projectiveCoordinateNorm_pos _).ne'
  have hJ (u v : V (I := I)) : b ![Complex.I • u,Complex.I • v] = b ![u,v] :=
    extDeriv_complexPotentialOneForm_complexStructure_invariant hSmooth u v
  have hCompatible : (fun (_ : J) (_ : V (I := I)) => b) ∈ smoothCompatibleChartForms c A 2 := by
    refine ⟨fun _ => contDiffOn_const,?_⟩
    intro i j x hx
    change b = b.compContinuousLinearMap ((A i j x).restrictScalars ℝ)
    rw [show A i j x = ContinuousLinearMap.id ℂ (V (I := I)) from hT i j x hx]
    ext v
    rfl
  have hClosed (x : V (I := I)) : extDeriv (fun _ : V (I := I) => b) x = 0 := by
    have hD : fderiv ℝ (fun _ : V (I := I) => b) x = 0 := (hasFDerivAt_const b x).fderiv
    rw [extDeriv, hD, ← alternatizeUncurryFinCLM_apply]
    exact map_zero (alternatizeUncurryFinCLM ℝ (V (I := I)) ℝ)
  let form : closedChartTwoForms c A := ⟨fun _ _ => b,hCompatible,fun _ x _ => hClosed x⟩
  exact ⟨form,fun _ _ _ u v => hJ u v,fun _ _ _ => hB⟩

end

end Uniruledness.AbelianCover
