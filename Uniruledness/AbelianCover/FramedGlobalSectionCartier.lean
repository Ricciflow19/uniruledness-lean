import Uniruledness.AbelianCover.SchemeLineFrames
import Uniruledness.AppendixA.CartierWeilComparison
import Uniruledness.AppendixA.ModuleCoverSections

/-!
# Effective Cartier divisors from nonzero sections of framed line modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u v w

variable {X : Scheme.{u}} [IsIntegral X] {I : Type v}
  {M : X.Modules} (U : I → X.Opens) (E : ∀ i, SchemeLineFrame M (U i))

private theorem generic_mem (W : X.Opens) [Nonempty W] : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)

private theorem germ_restrict {V W : X.Opens} [Nonempty V] [Nonempty W] (h : W ≤ V) (a : Γ(X,V)) :
    X.germToFunctionField W (X.presheaf.map (homOfLE h).op a) = X.germToFunctionField V a :=
  ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE h) (genericPoint X) (generic_mem W)) a

private theorem scalarRestrict_injective {V W : X.Opens} [Nonempty V] [Nonempty W] (h : W ≤ V) :
    Function.Injective (X.presheaf.map (homOfLE h).op) := by
  intro a b hab
  apply X.germToFunctionField_injective V
  rw [← germ_restrict h a,← germ_restrict h b,hab]

private def sectionCoefficient (s : Γ(M,⊤)) (i : I) : Γ(X,U i) :=
  ((E i).isGenerator (U i) le_rfl).surjective (restrictGlobalSection M U s i) |>.choose

private theorem sectionCoefficient_spec (s : Γ(M,⊤)) (i : I) :
    sectionCoefficient U E s i • (E i).sectionValue = restrictGlobalSection M U s i := by
  have h := ((E i).isGenerator (U i) le_rfl).surjective (restrictGlobalSection M U s i) |>.choose_spec
  change sectionCoefficient U E s i • moduleSectionRestriction M (le_rfl : U i ≤ U i) (E i).sectionValue = _ at h
  simpa [moduleSectionRestriction] using h

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionCoefficient_restrict (s : Γ(M,⊤)) (i : I) {W : X.Opens} (h : W ≤ U i) :
    X.presheaf.map (homOfLE h).op (sectionCoefficient U E s i) •
      moduleSectionRestriction M h (E i).sectionValue = moduleSectionRestriction M (le_top : W ≤ ⊤) s := by
  have he := congrArg (moduleSectionRestriction M h) (sectionCoefficient_spec U E s i)
  change M.val.map (homOfLE h).op (sectionCoefficient U E s i • (E i).sectionValue) =
    moduleSectionRestriction M h (moduleSectionRestriction M (le_top : U i ≤ ⊤) s) at he
  rw [M.val.map_smul,moduleSectionRestriction_comp] at he
  exact he

variable (hU : iSup U = ⊤) [∀ i, Nonempty (U i)]

include hU in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionCoefficient_ne_zero (s : Γ(M,⊤)) (hs : s ≠ 0) (i : I) :
    sectionCoefficient U E s i ≠ 0 := by
  intro hi
  apply hs
  apply (globalSectionsEquivCover M U hU).injective
  apply Subtype.ext
  funext j
  let W := U i ⊓ U j
  letI : Nonempty W := ⟨⟨genericPoint X,generic_mem (U i),generic_mem (U j)⟩⟩
  have h₀ := sectionCoefficient_restrict U E s i (show W ≤ U i from inf_le_left)
  rw [hi,map_zero,zero_smul] at h₀
  have hJ := sectionCoefficient_restrict U E s j (show W ≤ U j from inf_le_right)
  have hZero : X.presheaf.map (homOfLE (show W ≤ U j from inf_le_right)).op (sectionCoefficient U E s j) = 0 := by
    apply ((E j).isGenerator W inf_le_right).injective
    change X.presheaf.map (homOfLE (show W ≤ U j from inf_le_right)).op (sectionCoefficient U E s j) •
      moduleSectionRestriction M (show W ≤ U j from inf_le_right) (E j).sectionValue =
        (0 : Γ(X,W)) • moduleSectionRestriction M (show W ≤ U j from inf_le_right) (E j).sectionValue
    rw [hJ,zero_smul,← h₀]
  have hC : sectionCoefficient U E s j = 0 :=
    scalarRestrict_injective (show W ≤ U j from inf_le_right) (by rw [hZero,map_zero])
  change restrictGlobalSection M U s j = restrictGlobalSection M U 0 j
  rw [← sectionCoefficient_spec U E s j,hC,zero_smul]
  exact (map_zero _).symm

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionCoefficient_ratio {J : Type w} (V : J → X.Opens)
    (F : ∀ j, SchemeLineFrame M (V j)) (i : I) (j : J) :
    let W := U i ⊓ V j
    ∃ u : Γ(X,W)ˣ, ∀ s : Γ(M,⊤), X.presheaf.map (homOfLE (show W ≤ U i from inf_le_left)).op (sectionCoefficient U E s i) =
      u.val * X.presheaf.map (homOfLE (show W ≤ V j from inf_le_right)).op (sectionCoefficient V F s j) := by
  let W := U i ⊓ V j
  let f := moduleSectionRestriction M (show W ≤ U i from inf_le_left) (E i).sectionValue
  let g := moduleSectionRestriction M (show W ≤ V j from inf_le_right) (F j).sectionValue
  obtain ⟨a,ha⟩ := ((E i).isGenerator W inf_le_left).surjective g
  obtain ⟨b,hb⟩ := ((F j).isGenerator W inf_le_right).surjective f
  change a • f = g at ha
  change b • g = f at hb
  have hba : b * a = 1 := ((E i).isGenerator W inf_le_left).injective (by
    change (b*a) • f = (1 : Γ(X,W)) • f
    rw [mul_smul,ha,hb,one_smul])
  let u : Γ(X,W)ˣ := ⟨a,b,(mul_comm a b).trans hba,hba⟩
  refine ⟨u,fun s => ?_⟩
  apply ((E i).isGenerator W inf_le_left).injective
  change _ • f = (a * _) • f
  rw [mul_comm a,mul_smul,ha]
  exact (sectionCoefficient_restrict U E s i (show W ≤ U i from inf_le_left)).trans
    (sectionCoefficient_restrict V F s j (show W ≤ V j from inf_le_right)).symm

include hU in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero global section has effective rational Cartier equations in
any cover of an integral scheme by nonempty framed opens. -/
def framedGlobalSectionCartier (s : Γ(M,⊤)) (hs : s ≠ 0) : RationalCartierEquations X I where
  opens := U
  cover := hU
  equation i := Units.mk0 (X.germToFunctionField (U i) (sectionCoefficient U E s i)) (by
    intro hz
    apply sectionCoefficient_ne_zero U E hU s hs i
    exact X.germToFunctionField_injective (U i) (hz.trans (map_zero _).symm))
  unit_ratio i j x hi hj := by
    let W := U i ⊓ U j
    letI : Nonempty W := ⟨⟨x,hi,hj⟩⟩
    have hx : x ∈ W := ⟨hi,hj⟩
    obtain ⟨u,hUcoeff⟩ := sectionCoefficient_ratio U E U E i j
    have hu := hUcoeff s
    let a := X.germToFunctionField (U i) (sectionCoefficient U E s i)
    let b := X.germToFunctionField (U j) (sectionCoefficient U E s j)
    have hb : b ≠ 0 := fun hz => sectionCoefficient_ne_zero U E hU s hs j
      (X.germToFunctionField_injective (U j) (hz.trans (map_zero _).symm))
    let t := Units.map (X.presheaf.germ W x hx).hom.toMonoidHom u
    refine ⟨t,?_⟩
    change algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hx u.val) = a / b
    rw [X.algebraMap_germ_eq_germToFunctionField hx]
    have h := congrArg (X.germToFunctionField W) hu
    rw [map_mul,germ_restrict (show W ≤ U i from inf_le_left),germ_restrict (show W ≤ U j from inf_le_right)] at h
    exact (eq_div_iff hb).mpr h.symm

include hU in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same global section gives the same actual Weil divisor on
any two framed open covers of its integral scheme. -/
theorem framedGlobalSectionCartier_toWeilDivisor_eq_of_cover
    [IsNoetherian X] [Finite I] {J : Type w} [Finite J]
    (V : J → X.Opens) (F : ∀ j, SchemeLineFrame M (V j))
    (hV : iSup V = ⊤) [∀ j, Nonempty (V j)] (s : Γ(M,⊤)) (hs : s ≠ 0) :
    (framedGlobalSectionCartier U E hU s hs).toWeilDivisor =
      (framedGlobalSectionCartier V F hV s hs).toWeilDivisor := by
  apply RationalCartierEquations.toWeilDivisor_eq
  intro i j x hi hj
  let W := U i ⊓ V j
  letI : Nonempty W := ⟨⟨x,hi,hj⟩⟩
  have hx : x ∈ W := ⟨hi,hj⟩
  obtain ⟨u,hu⟩ := sectionCoefficient_ratio U E V F i j
  let a := X.germToFunctionField (U i) (sectionCoefficient U E s i)
  let b := X.germToFunctionField (V j) (sectionCoefficient V F s j)
  have hb : b ≠ 0 := fun hz => sectionCoefficient_ne_zero V F hV s hs j
    (X.germToFunctionField_injective (V j) (hz.trans (map_zero _).symm))
  let t := Units.map (X.presheaf.germ W x hx).hom.toMonoidHom u
  refine ⟨t,?_⟩
  change algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hx u.val) = a / b
  rw [X.algebraMap_germ_eq_germToFunctionField hx]
  have H := congrArg (X.germToFunctionField W) (hu s)
  rw [map_mul,germ_restrict (show W ≤ U i from inf_le_left),germ_restrict (show W ≤ V j from inf_le_right)] at H
  exact (eq_div_iff hb).mpr H.symm

include hU in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ratio of the generic equations for a common section is
the generic value of the transition of the corresponding frames. -/
theorem framedGlobalSectionCartier_equation_ratio_of_transition
    (s : Γ(M,⊤)) (hs : s ≠ 0) (i j : I)
    (W : X.Opens) [Nonempty W] (hi : W ≤ U i) (hj : W ≤ U j)
    (a : Γ(X,W))
    (ha : a • moduleSectionRestriction M hi (E i).sectionValue =
      moduleSectionRestriction M hj (E j).sectionValue) :
    ((framedGlobalSectionCartier U E hU s hs).equation i : X.functionField) /
      ((framedGlobalSectionCartier U E hU s hs).equation j : X.functionField) =
      X.germToFunctionField W a := by
  let D := framedGlobalSectionCartier U E hU s hs
  let p := sectionCoefficient U E s i
  let q := sectionCoefficient U E s j
  have h : X.presheaf.map (homOfLE hi).op p =
      a * X.presheaf.map (homOfLE hj).op q := by
    apply ((E i).isGenerator W hi).injective
    change X.presheaf.map (homOfLE hi).op p • moduleSectionRestriction M hi (E i).sectionValue =
      (a * X.presheaf.map (homOfLE hj).op q) • moduleSectionRestriction M hi (E i).sectionValue
    rw [mul_comm a,mul_smul,ha]
    exact (sectionCoefficient_restrict U E s i hi).trans (sectionCoefficient_restrict U E s j hj).symm
  have hF := congrArg (X.germToFunctionField W) h
  rw [map_mul,germ_restrict hi,germ_restrict hj] at hF
  change X.germToFunctionField (U i) p = X.germToFunctionField W a *
    X.germToFunctionField (U j) q at hF
  change X.germToFunctionField (U i) p / X.germToFunctionField (U j) q = _
  exact (div_eq_iff (D.equation j).ne_zero).mpr hF

include hU in
theorem framedGlobalSectionCartier_effective [IsNoetherian X] (s : Γ(M,⊤)) (hs : s ≠ 0) :
    (framedGlobalSectionCartier U E hU s hs).IsEffective := by
  intro i x hx
  change x ∈ U i at hx
  refine ⟨X.presheaf.germ (U i) x hx (sectionCoefficient U E s i),?_⟩
  exact X.algebraMap_germ_eq_germToFunctionField hx (sectionCoefficient U E s i)

include hU in
/-- An effective section divisor has nonnegative residue-degree-weighted degree. -/
theorem framedGlobalSectionCartier_degree_nonneg [IsNoetherian X] [Finite I]
    {Y : Scheme.{u}} (g : X ⟶ Y) (s : Γ(M,⊤)) (hs : s ≠ 0) :
    0 ≤ AlgebraicCycle.degree g (framedGlobalSectionCartier U E hU s hs).toCycle :=
  (framedGlobalSectionCartier U E hU s hs).degree_nonneg g (framedGlobalSectionCartier_effective U E hU s hs)

include hU in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem framedSection_equation_ratios (s t : Γ(M,⊤)) (hs : s ≠ 0) (ht : t ≠ 0) (i j : I) :
    (framedGlobalSectionCartier U E hU s hs).equation i /
      (framedGlobalSectionCartier U E hU t ht).equation i =
    (framedGlobalSectionCartier U E hU s hs).equation j /
      (framedGlobalSectionCartier U E hU t ht).equation j := by
  let W := U i ⊓ U j
  letI : Nonempty W := ⟨⟨genericPoint X,generic_mem (U i),generic_mem (U j)⟩⟩
  obtain ⟨u,hu⟩ := sectionCoefficient_ratio U E U E i j
  let μ := X.germToFunctionField W u.val
  have hμ : μ ≠ 0 := (u.isUnit.map (X.germToFunctionField W).hom).ne_zero
  have h (r : Γ(M,⊤)) :
      X.germToFunctionField (U i) (sectionCoefficient U E r i) =
        μ * X.germToFunctionField (U j) (sectionCoefficient U E r j) := by
    have he := congrArg (X.germToFunctionField W) (hu r)
    rw [map_mul,germ_restrict (show W ≤ U i from inf_le_left),
      germ_restrict (show W ≤ U j from inf_le_right)] at he
    exact he
  apply Units.ext
  change X.germToFunctionField (U i) (sectionCoefficient U E s i) /
      X.germToFunctionField (U i) (sectionCoefficient U E t i) =
    X.germToFunctionField (U j) (sectionCoefficient U E s j) /
      X.germToFunctionField (U j) (sectionCoefficient U E t j)
  rw [h s,h t,mul_div_mul_left _ _ hμ]

include hU in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The divisor class obtained from a nonzero global section of an
integral framed line module is independent of the section. -/
theorem framedGlobalSectionCartier_toWeilClass_eq [IsNoetherian X] [Finite I]
    (s t : Γ(M,⊤)) (hs : s ≠ 0) (ht : t ≠ 0) :
    (framedGlobalSectionCartier U E hU s hs).toWeilClass =
      (framedGlobalSectionCartier U E hU t ht).toWeilClass := by
  let D := framedGlobalSectionCartier U E hU s hs
  let F := framedGlobalSectionCartier U E hU t ht
  have hMem : genericPoint X ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i₀,_⟩ := Opens.mem_iSup.mp hMem
  let f := D.equation i₀ / F.equation i₀
  have hEq (i : I) : D.equation i = f * F.equation i := by
    have h : D.equation i / F.equation i = f :=
      framedSection_equation_ratios U E hU s t hs ht i i₀
    rw [← h,div_mul_cancel]
  apply D.toWeilClass_eq_of_rational_rescaling F f
  intro i j x hi hj
  rw [show D.opens i = U i from rfl] at hi
  obtain ⟨a,ha⟩ := F.unit_ratio i j x hi hj
  refine ⟨a,?_⟩
  rw [hEq i,Units.val_mul,Units.val_mul,mul_div_mul_left _ _ f.ne_zero]
  exact ha

end
end Uniruledness.AbelianCover
