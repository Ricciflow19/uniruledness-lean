import Uniruledness.AbelianCover.DolbeaultEntirePotential

/-!
# Global real curvature potentials on affine complex space
-/

namespace Uniruledness.AbelianCover

open Complex Filter Set
open scoped ContDiff Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every smooth closed real (1,1) form on the whole affine complex space
has a global smooth real conjugate-curvature potential. -/
theorem exists_realOneOneCurvaturePotential_entire {n : ℕ}
    (η : V n → (V n) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ContDiff ℝ ∞ η) (hClosed : ∀ x, extDeriv η x = 0)
    (hType : ∀ x u v, η x ![I • u, I • v] = η x ![u,v]) :
    ∃ p : V n → ℝ, ContDiff ℝ ∞ p ∧
      ∀ x, extDeriv (complexPotentialOneForm p) x = η x := by
  let θ := radialTwoFormPrimitive η
  have hStar : ∀ x ∈ (univ : Set (V n)), ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ (univ : Set (V n)) :=
    fun _ _ _ _ => mem_univ _
  have hθOn : ContDiffOn ℝ ∞ θ univ := radialTwoFormPrimitive_contDiffOn isOpen_univ hη.contDiffOn hStar
  have hθ : ContDiff ℝ ∞ θ := contDiffOn_univ.mp hθOn
  have hDOn := extDeriv_radialTwoFormPrimitive_eqOn isOpen_univ
    (hη.contDiffOn.of_le (by simp)) hStar (fun x _ => hClosed x)
  have hD (x : V n) :
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (V n) ℝ (0 : Fin 1) (θ y)) x = η x :=
    hDOn (mem_univ x)
  let a : SmoothDolbeaultOneData (univ : Set (V n)) := {
    coeff x := antiComplexLinearPart (ofRealCLM.comp (θ x))
    smooth v := by
      have h (w : V n) : ContDiff ℝ ∞ (fun x => (θ x w : ℂ)) :=
        ofRealCLM.contDiff.comp (hθ.clm_apply contDiff_const)
      exact ((h v).add ((h (I • v)).const_smul I)).contDiffOn
    closed x _ := by
      apply dolbeaultOneClosedAt_of_realPrimitive ((hθ.contDiffAt (x := x)).differentiableAt (by simp))
      intro u v
      rw [hD,hType] }
  obtain ⟨g,hg,hgEq⟩ := exists_dolbeaultPotential_entire a
  let p (x : V n) := (g x).im
  refine ⟨p,imCLM.contDiff.comp hg,?_⟩
  intro x
  have hG : ContDiffAt ℝ 2 g x := hg.contDiffAt.of_le (by simp)
  have hSolution : ∀ᶠ y in 𝓝 x, ∀ v,
      antiHolomorphicFunctionDifferential g v y = antiHolomorphicCovectorPart θ v y :=
    Filter.Eventually.of_forall hgEq
  exact (complexPotentialCurvature_eq_of_localDolbeaultSolution hG hSolution).trans (hD x)

end
end Uniruledness.AbelianCover
