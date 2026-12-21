import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollar
import Uniruledness.AbelianCover.SmoothOpenSubsetTransition

/-!
# Restricting a marked collar to an open submanifold of its section
-/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev T := EuclideanHalfSpace 1
private abbrev I₁ := 𝓡∂ 1

variable {E F G H K L P Q M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace Q] [ChartedSpace K Q]
  [TopologicalSpace M] [ChartedSpace L M]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {A : ModelWithCorners ℝ G L}

/-- Reparametrize and restrict a collar through a diffeomorphism onto
an open submanifold of its original section. -/
def SmoothMarkedBoundaryCollar.component
    (C : SmoothMarkedBoundaryCollar I A P M) (V : Opens P) (D : Q ≃ₘ^∞⟮J,I⟯ V) :
    SmoothMarkedBoundaryCollar J A Q M := by
  let j (p : Q × C.interval) : P × C.interval := ((D p.1).val,p.2)
  have hj : IsLocalDiffeomorph (J.prod I₁) (I.prod I₁) ∞ j := by
    intro p
    obtain ⟨e,he,hEq⟩ := isLocalDiffeomorph_inclusion_comp_diffeomorph V D p.1
    let e' := PartialDiffeomorph.prodMap e (Diffeomorph.refl I₁ C.interval ∞).toPartialDiffeomorph
    refine ⟨e',⟨he,mem_univ _⟩,?_⟩
    intro q hq
    exact Prod.ext (hEq hq.1) rfl
  let f (p : Q × C.interval) : M := (C.identify (j p)).val
  have hf : IsLocalDiffeomorph (J.prod I₁) A ∞ f := fun p =>
    IsLocalDiffeomorphAt.comp A M (hj p)
      (isLocalDiffeomorph_inclusion_comp_diffeomorph C.region C.identify (j p))
  have hInj : Injective f := by
    intro x y he
    have hjEq : j x = j y := C.identify.injective (Subtype.ext he)
    exact Prod.ext (D.injective (Subtype.ext (congrArg Prod.fst hjEq))) (congrArg (fun p : P × C.interval => p.2) hjEq)
  exact ⟨hf.image,C.interval,C.zero_mem,IsLocalDiffeomorph.diffeomorphToOpenRange hf hInj⟩

@[simp] theorem SmoothMarkedBoundaryCollar.component_zeroSection
    (C : SmoothMarkedBoundaryCollar I A P M) (V : Opens P) (D : Q ≃ₘ^∞⟮J,I⟯ V) (q : Q) :
    (C.component V D).zeroSection q = C.zeroSection (D q).val := rfl

end

end Uniruledness.AbelianCover
