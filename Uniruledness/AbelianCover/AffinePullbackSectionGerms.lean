import Uniruledness.AbelianCover.AffineLineFrameSectionCoefficients
import Uniruledness.AbelianCover.SchemeAffineSectionEvaluationFunctoriality

/-!
# Generic germs of pulled-back regular sections in affine coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

universe u

variable {S : Scheme.{u}} [IsIntegral S] {B : CommRingCat.{u}}
    (l : Spec B ⟶ S) [IsOpenImmersion l] [Nonempty (Spec B)]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a regular section on a nonempty affine chart and then
passing to the function field recovers the original generic germ. -/
theorem affineChartFunctionFieldMap_evaluation (V : S.Opens) [Nonempty V]
    (h : ⊤ ≤ l ⁻¹ᵁ V) (a : Γ(S,V)) :
    affineChartFunctionFieldMap l ((Scheme.ΓSpecIso B).hom (l.appLE V ⊤ h a)) =
      S.germToFunctionField V a := by
  let W := l ''ᵁ (⊤ : (Spec B).Opens)
  have hW : W ≤ V := by
    intro x hx
    change x ∈ l ''ᵁ (⊤ : (Spec B).Opens) at hx
    rw [l.image_top_eq_opensRange] at hx
    obtain ⟨p,rfl⟩ := hx
    exact h (show p ∈ (⊤ : (Spec B).Opens) from trivial)
  letI : Nonempty W := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (Spec B))
    exact ⟨⟨l p,by change l p ∈ l ''ᵁ _; rw [l.image_top_eq_opensRange]; exact ⟨p,rfl⟩⟩⟩
  let b := S.presheaf.map (homOfLE hW).op a
  let E := affineChartCoordinates l
  have hEval : E.inv b = (Scheme.ΓSpecIso B).hom (l.appLE V ⊤ h a) := by
    change (Scheme.ΓSpecIso B).hom ((l.appIso ⊤).hom b) = _
    congr 1
    change (l.appIso ⊤).hom (S.presheaf.map (homOfLE hW).op a) = _
    rw [← ConcreteCategory.comp_apply,Scheme.Hom.appIso_hom',Scheme.Hom.map_appLE]
  change S.germToFunctionField W (E.hom ((Scheme.ΓSpecIso B).hom (l.appLE V ⊤ h a))) = _
  rw [← hEval,E.inv_hom_id_apply]
  have hη : genericPoint S ∈ W :=
    ((genericPoint_spec S).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
  exact ConcreteCategory.congr_hom (S.presheaf.germ_res (homOfLE hW) (genericPoint S) hη) a

variable {X : Scheme.{u}} {A : CommRingCat.{u}}
    (g : S ⟶ X) (q : Spec A ⟶ X) [IsOpenImmersion q]
    (r : A ⟶ B) (hComp : l ≫ g = Spec.map r ≫ q)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
include hComp in
/-- Pullback through a genuine affine square is the indicated algebra
map on section coordinates. -/
theorem affinePullbackSection_evaluation (a : Γ(X,q.opensRange))
    (h : ⊤ ≤ l ⁻¹ᵁ (g ⁻¹ᵁ q.opensRange)) :
    (Scheme.ΓSpecIso B).hom (l.appLE (g ⁻¹ᵁ q.opensRange) ⊤ h (g.app q.opensRange a)) =
      r ((Scheme.ΓSpecIso A).hom (q.appLE q.opensRange ⊤
        (by rw [← q.image_top_eq_opensRange,q.preimage_image_eq]) a)) := by
  let U := q.opensRange
  let hq : ⊤ ≤ q ⁻¹ᵁ U := by change ⊤ ≤ q ⁻¹ᵁ q.opensRange; rw [← q.image_top_eq_opensRange,q.preimage_image_eq]
  let hr : ⊤ ≤ (Spec.map r) ⁻¹ᵁ (⊤ : (Spec A).Opens) := by simp
  have h₁ : g.app U ≫ l.appLE (g ⁻¹ᵁ U) ⊤ h =
      (l ≫ g).appLE U ⊤ (by exact h) := by
    rw [← Scheme.Hom.appLE_eq_app g]
    exact Scheme.Hom.appLE_comp_appLE l g U (g ⁻¹ᵁ U) ⊤ le_rfl h
  have h₂ : q.appLE U ⊤ hq ≫ (Spec.map r).appLE ⊤ ⊤ hr =
      (Spec.map r ≫ q).appLE U ⊤ (hr.trans ((Spec.map r).preimage_mono hq)) :=
    Scheme.Hom.appLE_comp_appLE (Spec.map r) q U ⊤ ⊤ hq hr
  have hEq := h₁.trans ((affineAppLE_congr hComp U h
    (hr.trans ((Spec.map r).preimage_mono hq))).trans h₂.symm)
  have hEval := ConcreteCategory.congr_hom hEq a
  change l.appLE (g ⁻¹ᵁ U) ⊤ h (g.app U a) =
    (Spec.map r).appLE ⊤ ⊤ hr (q.appLE U ⊤ hq a) at hEval
  rw [hEval]
  have hNat := Scheme.ΓSpecIso_naturality r
  change (Scheme.ΓSpecIso B).hom ((Spec.map r).appLE ⊤ ⊤ hr (q.appLE U ⊤ hq a)) = _
  exact ConcreteCategory.congr_hom hNat (q.appLE U ⊤ hq a)

end

end Uniruledness.AbelianCover
