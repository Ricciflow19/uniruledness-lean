import Uniruledness.AbelianCover.CotangentCechRefinementNaturality
import Uniruledness.AbelianCover.TopologicalModuleCechDerivedComparison

/-!
# Naturality of the Čech-to-derived map under refinement
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

variable {K : Type u} [CommRing K] {T : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} K)]

private abbrev C := TopCat.Sheaf (ModuleCat.{u} K) T

variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable (U : I → Opens T) (V : J → Opens T) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))

set_option backward.isDefEq.respectTransparency false in
private theorem globalSections_refinement (F : C (K := K) (T := T))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (z : F.obj.obj (op (⊤ : Opens T))) :
    (modulePresheafCechRefinement F.obj U V ρ hρ).τ₁
      (topologicalModuleCechGlobalSectionsEquiv U F hU z).val =
      (topologicalModuleCechGlobalSectionsEquiv V F hV z).val := by
  funext j
  let S := ({ρ j} : Finset I).inf U
  let W := ({j} : Finset J).inf V
  have d : W ≤ S := by simpa only [S, W, Finset.inf_singleton] using hρ j
  change F.obj.map (homOfLE d).op ((topologicalModuleCechGlobalSectionsEquiv U F hU z).val (ρ j)) = _
  rw [topologicalModuleCechGlobalSectionsEquiv_apply, topologicalModuleCechGlobalSectionsEquiv_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable [HasExt.{u} (C (K := K) (T := T))] [Fintype I] [Fintype J]

private abbrev c₀ {F G : C (K := K) (T := T)} (f : F ⟶ G) :=
  (modulePresheafCechMap f.hom U).τ₁.hom

private abbrev c₁ {F G : C (K := K) (T := T)} (f : F ⟶ G) :=
  (modulePresheafCechMap f.hom U).τ₂.hom

private abbrev d₀ (F : C (K := K) (T := T)) := modulePresheafCechDifferentialZero F.obj U
private abbrev d₁ (F : C (K := K) (T := T)) := modulePresheafCechDifferentialOne F.obj U

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_primitive_and_globalSection
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂] (hU : iSup U = ⊤)
    (v : (d₁ U S.X₁).ker) :
    ∃ (y : ModulePresheafCechZero S.X₂.obj U) (z : S.X₃.obj.obj (op (⊤ : Opens T))),
      d₀ U S.X₂ y = c₁ U S.f v.val ∧
      c₀ U S.g y = (topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU z).val := by
  let A := modulePresheafCechMap S.f.hom U
  have hCycle : d₁ U S.X₂ (c₁ U S.f v.val) = 0 := by
    change _ = _
    have h := ConcreteCategory.congr_hom A.comm₂₃ v.val
    change d₁ U S.X₂ (c₁ U S.f v.val) = A.τ₃.hom (d₁ U S.X₁ v.val) at h
    rw [h, LinearMap.mem_ker.mp v.property, map_zero]
  have hMiddle : Function.Exact (d₀ U S.X₂) (d₁ U S.X₂) :=
    topologicalModuleCech_exact_of_surjective_restrictions U S.X₂ fun h =>
      injectiveTopologicalModule_restrict_surjective K T S.X₂ h
  obtain ⟨y, hy⟩ := (hMiddle _).mp hCycle
  let B := modulePresheafCechMap S.g.hom U
  have hZero : d₀ U S.X₃ (c₀ U S.g y) = 0 := by
    have h := ConcreteCategory.congr_hom B.comm₁₂ y
    change d₀ U S.X₃ (c₀ U S.g y) = c₁ U S.g (d₀ U S.X₂ y) at h
    rw [h, hy]
    funext i j
    exact ((topologicalModule_shortExact_sections_kernel hS (({i, j} : Finset I).inf U)).2 _).mpr
      ⟨v.val i j, rfl⟩
  let E := topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU
  let b : (d₀ U S.X₃).ker := ⟨c₀ U S.g y, hZero⟩
  exact ⟨y, E.symm b, hy, (congrArg Subtype.val (E.apply_symm_apply b)).symm⟩

set_option maxHeartbeats 7400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The maps from two finite covers to first derived global sections
agree on a Čech class and its restriction to a refinement. -/
theorem topologicalModuleCechHOneToDerivedOfPresentation_refinement
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂]
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (x : ModulePresheafCechHOne S.X₁.obj U) :
    (topologicalModuleCechHOneToDerivedOfPresentation V hS hV).val
      (modulePresheafCechRefinementHOne S.X₁.obj U V ρ hρ x) =
        (topologicalModuleCechHOneToDerivedOfPresentation U hS hU).val x := by
  let b := cechOneBoundaries (d₀ U S.X₁) (d₁ U S.X₁) (modulePresheafCech_square S.X₁.obj U)
  obtain ⟨v, rfl⟩ := b.range.mkQ_surjective x
  obtain ⟨y, z, hy, hz⟩ := exists_primitive_and_globalSection U hS hU v
  let R₁ := modulePresheafCechRefinement S.X₁.obj U V ρ hρ
  let R₂ := modulePresheafCechRefinement S.X₂.obj U V ρ hρ
  let R₃ := modulePresheafCechRefinement S.X₃.obj U V ρ hρ
  let w := modulePresheafCechRefinementCyclesOne S.X₁.obj U V ρ hρ v
  let y' := R₂.τ₁ y
  have hy' : d₀ V S.X₂ y' = c₁ V S.f w.val := by
    have h := ConcreteCategory.congr_hom R₂.comm₁₂ y
    change d₀ V S.X₂ y' = R₂.τ₂ (d₀ U S.X₂ y) at h
    rw [h, hy]
    exact modulePresheafCechRefinement_natural_one U V ρ hρ S.f.hom v.val
  have hz' : c₀ V S.g y' = (topologicalModuleCechGlobalSectionsEquiv V S.X₃ hV z).val := by
    have h := modulePresheafCechRefinement_natural_zero U V ρ hρ S.g.hom y
    change R₃.τ₁ (c₀ U S.g y) = c₀ V S.g y' at h
    rw [← h, hz]
    exact globalSections_refinement U V ρ hρ S.X₃ hU hV z
  change (topologicalModuleCechHOneToDerivedOfPresentation V hS hV).val (Submodule.Quotient.mk w) =
    (topologicalModuleCechHOneToDerivedOfPresentation U hS hU).val (Submodule.Quotient.mk v)
  rw [topologicalModuleCechHOneToDerivedOfPresentation_apply_lift V hS hV w y' z hy' hz',
    topologicalModuleCechHOneToDerivedOfPresentation_apply_lift U hS hU v y z hy hz]

variable [EnoughInjectives (C (K := K) (T := T))]

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first Čech comparison for sheaves of modules is natural in
the finite open covering family. -/
theorem topologicalModuleCechHOneToDerived_refinement (F : C (K := K) (T := T))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (x : ModulePresheafCechHOne F.obj U) :
    (topologicalModuleCechHOneToDerived V F hV).val
      (modulePresheafCechRefinementHOne F.obj U V ρ hρ x) =
        (topologicalModuleCechHOneToDerived U F hU).val x := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  exact topologicalModuleCechHOneToDerivedOfPresentation_refinement U V ρ hρ hS hU hV x

end

end Uniruledness.AbelianCover
