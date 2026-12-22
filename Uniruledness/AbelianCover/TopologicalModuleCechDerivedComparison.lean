import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Sites.LeftExact
import Uniruledness.AbelianCover.CechHOneInjectiveComparison
import Uniruledness.AbelianCover.TopologicalModuleCechSections
import Uniruledness.AbelianCover.TopologicalModuleHOneCokernel

/-!
# From a finite Čech cover to first derived global sections
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

variable {K : Type u} [CommRing K] {T : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} K)]

private abbrev C := TopCat.Sheaf (ModuleCat.{u} K) T
private abbrev Γtop (F : C (K := K) (T := T)) := F.obj.obj (op (⊤ : Opens T))

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a short exact sequence of sheaves is exact at its
first two section modules on every open set. -/
theorem topologicalModule_shortExact_sections_kernel
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) (W : Opens T) :
    Function.Injective (S.f.hom.app (op W)) ∧
      Function.Exact (S.f.hom.app (op W)) (S.g.hom.app (op W)) := by
  let E := sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat.{u} K) ⋙
    (evaluation _ _).obj (op W)
  have hE := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
    (by infer_instance) S hS
  refine ⟨(ModuleCat.mono_iff_injective _).mp hE.2, fun v => ?_⟩
  constructor
  · exact (ShortComplex.moduleCat_exact_iff (S.map E)).mp hE.1 v
  · rintro ⟨w, rfl⟩
    exact (S.map E).zero_apply w

variable {I : Type} [DecidableEq I] (U : I → Opens T)

private abbrev c₀ {F G : C (K := K) (T := T)} (f : F ⟶ G) :=
  (modulePresheafCechMap f.hom U).τ₁.hom

private abbrev c₁ {F G : C (K := K) (T := T)} (f : F ⟶ G) :=
  (modulePresheafCechMap f.hom U).τ₂.hom

private abbrev c₂ {F G : C (K := K) (T := T)} (f : F ⟶ G) :=
  (modulePresheafCechMap f.hom U).τ₃.hom

private abbrev d₀ (F : C (K := K) (T := T)) := modulePresheafCechDifferentialZero F.obj U
private abbrev d₁ (F : C (K := K) (T := T)) := modulePresheafCechDifferentialOne F.obj U

private theorem c₀_comm {F G : C (K := K) (T := T)} (f : F ⟶ G) (x : ModulePresheafCechZero F.obj U) :
    c₁ U f (d₀ U F x) = d₀ U G (c₀ U f x) :=
  (ConcreteCategory.congr_hom (modulePresheafCechMap f.hom U).comm₁₂ x).symm

private theorem c₁_comm {F G : C (K := K) (T := T)} (f : F ⟶ G) (x : ModulePresheafCechOne F.obj U) :
    c₂ U f (d₁ U F x) = d₁ U G (c₁ U f x) :=
  (ConcreteCategory.congr_hom (modulePresheafCechMap f.hom U).comm₂₃ x).symm

private abbrev cyclesZeroMap {F G : C (K := K) (T := T)} (f : F ⟶ G) :=
  cechZeroCyclesMap (d₀ U F) (d₀ U G) (c₀ U f) (c₁ U f) (c₀_comm U f)

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
private def globalCokernelEquiv {S : ShortComplex (C (K := K) (T := T))} (hU : iSup U = ⊤) :
    (Γtop S.X₃ ⧸ (S.g.hom.app (op ⊤)).hom.range) ≃ₗ[K]
      (↥(d₀ U S.X₃).ker ⧸ (cyclesZeroMap U S.g).range) := by
  let E₂ := topologicalModuleCechGlobalSectionsEquiv U S.X₂ hU
  let E₃ := topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU
  let g := (S.g.hom.app (op ⊤)).hom
  let J := cyclesZeroMap U S.g
  have hNat (x : Γtop S.X₂) : E₃ (g x) = J (E₂ x) :=
    Subtype.ext (topologicalModuleCechGlobalSectionsEquiv_naturality U S.X₂ S.g hU x)
  have hRange : g.range.map E₃.toLinearMap = J.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨E₂ v, (hNat v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨g (E₂.symm v), ⟨_, rfl⟩, ?_⟩
      change E₃ (g (E₂.symm v)) = J v
      rw [hNat, LinearEquiv.apply_symm_apply]
  exact Submodule.Quotient.equiv _ _ E₃ hRange

variable [HasExt.{u} (C (K := K) (T := T))] [Fintype I]

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
private def topologicalModuleCechHOneToDerivedOfPresentationWithLift
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂] (hU : iSup U = ⊤) :
    {L : ModulePresheafCechHOne S.X₁.obj U →ₗ[K] topologicalModuleHOne S.X₁ //
      Function.Injective L ∧
        ∀ (v : (d₁ U S.X₁).ker) (y : ModulePresheafCechZero S.X₂.obj U) (z : Γtop S.X₃),
          d₀ U S.X₂ y = c₁ U S.f v.val →
          c₀ U S.g y = (topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU z).val →
          L (Submodule.Quotient.mk v) = topologicalModuleHOneCokernelEquiv hS (Submodule.Quotient.mk z)} := by
  have hInj : Function.Injective (c₁ U S.f) := by
    intro a b hab
    funext i j
    exact (topologicalModule_shortExact_sections_kernel hS (({i, j} : Finset I).inf U)).1
      (congrArg (fun v : ModulePresheafCechOne S.X₂.obj U => v i j) hab)
  have hExact₀ : Function.Exact (c₀ U S.f) (c₀ U S.g) := by
    intro b
    constructor
    · intro hb
      choose a ha using fun i =>
        ((topologicalModule_shortExact_sections_kernel hS (({i} : Finset I).inf U)).2 (b i)).mp
          (congrArg (fun z : ModulePresheafCechZero S.X₃.obj U => z i) hb)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      funext i
      exact ((topologicalModule_shortExact_sections_kernel hS (({i} : Finset I).inf U)).2
        (c₀ U S.f a i)).mpr ⟨a i, rfl⟩
  have hExact₁ : Function.Exact (c₁ U S.f) (c₁ U S.g) := by
    intro b
    constructor
    · intro hb
      choose a ha using fun i j =>
        ((topologicalModule_shortExact_sections_kernel hS (({i, j} : Finset I).inf U)).2 (b i j)).mp
          (congrArg (fun z : ModulePresheafCechOne S.X₃.obj U => z i j) hb)
      exact ⟨a, funext fun i => funext (ha i)⟩
    · rintro ⟨a, rfl⟩
      funext i j
      exact ((topologicalModule_shortExact_sections_kernel hS (({i, j} : Finset I).inf U)).2
        (c₁ U S.f a i j)).mpr ⟨a i j, rfl⟩
  have hMiddle : Function.Exact (d₀ U S.X₂) (d₁ U S.X₂) :=
    topologicalModuleCech_exact_of_surjective_restrictions U S.X₂ fun h =>
      injectiveTopologicalModule_restrict_surjective K T S.X₂ h
  let L := cechHOneInjectiveComparison (d₀ U S.X₁) (d₁ U S.X₁) (d₀ U S.X₂) (d₁ U S.X₂) (d₀ U S.X₃)
    (c₀ U S.f) (c₁ U S.f) (c₂ U S.f) (c₀ U S.g) (c₁ U S.g)
    (modulePresheafCech_square S.X₁.obj U) (c₀_comm U S.f) (c₁_comm U S.f) (c₀_comm U S.g)
    hInj hExact₀ hExact₁ hMiddle
  let G := globalCokernelEquiv U (S := S) hU
  let E := G.symm.trans (topologicalModuleHOneCokernelEquiv hS)
  refine ⟨E.toLinearMap.comp L.val, E.injective.comp L.property.1, ?_⟩
  intro v y z hy hz
  let J := cyclesZeroMap U S.g
  let E₃ := topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU
  have hClosed : d₀ U S.X₃ (c₀ U S.g y) = 0 := by
    rw [← c₀_comm U S.g, hy]
    exact (hExact₁ _).mpr ⟨v.val, rfl⟩
  let w : (d₀ U S.X₃).ker := ⟨c₀ U S.g y, hClosed⟩
  have hLift : L.val (Submodule.Quotient.mk v) = J.range.mkQ w := L.property.2 v y hy
  have hGz : G (Submodule.Quotient.mk z) = J.range.mkQ w := by
    change J.range.mkQ (E₃ z) = J.range.mkQ w
    exact congrArg J.range.mkQ (Subtype.ext hz.symm)
  have hBack : G.symm (J.range.mkQ w) = Submodule.Quotient.mk z := by
    exact (LinearEquiv.symm_apply_eq G).mpr hGz.symm
  calc
    E (L.val (Submodule.Quotient.mk v)) = E (J.range.mkQ w) := congrArg E hLift
    _ = _ := congrArg (topologicalModuleHOneCokernelEquiv hS) hBack

/-- For any finite open cover, the first Čech group injects linearly
into first sheaf cohomology. -/
def topologicalModuleCechHOneToDerivedOfPresentation
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂] (hU : iSup U = ⊤) :
    {L : ModulePresheafCechHOne S.X₁.obj U →ₗ[K] topologicalModuleHOne S.X₁ // Function.Injective L} :=
  let E := topologicalModuleCechHOneToDerivedOfPresentationWithLift U hS hU
  ⟨E.val, E.property.1⟩

/-- The Čech-to-derived map is represented by the global section
obtained from any local primitive of the given Čech cocycle. -/
theorem topologicalModuleCechHOneToDerivedOfPresentation_apply_lift
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂] (hU : iSup U = ⊤)
    (v : (d₁ U S.X₁).ker) (y : ModulePresheafCechZero S.X₂.obj U) (z : Γtop S.X₃)
    (hy : d₀ U S.X₂ y = c₁ U S.f v.val)
    (hz : c₀ U S.g y = (topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU z).val) :
    (topologicalModuleCechHOneToDerivedOfPresentation U hS hU).val (Submodule.Quotient.mk v) =
      topologicalModuleHOneCokernelEquiv hS (Submodule.Quotient.mk z) :=
  (topologicalModuleCechHOneToDerivedOfPresentationWithLift U hS hU).property.2 v y z hy hz

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite-cover comparison is surjective when sections of the
quotient sheaf lift on every member of the cover. -/
theorem topologicalModuleCechHOneToDerivedOfPresentation_surjective
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂]
    (hU : iSup U = ⊤)
    (hLift : ∀ i : I, Function.Surjective (S.g.hom.app (op (({i} : Finset I).inf U)))) :
    Function.Surjective (topologicalModuleCechHOneToDerivedOfPresentation U hS hU).val := by
  intro x
  let E := topologicalModuleHOneCokernelEquiv hS
  let G := topologicalModuleCechGlobalSectionsEquiv U S.X₃ hU
  obtain ⟨z, hz⟩ := (S.g.hom.app (op ⊤)).hom.range.mkQ_surjective (E.symm x)
  choose y hy using fun i => hLift i ((G z).val i)
  have hy' : c₀ U S.g y = (G z).val := funext hy
  have hd : c₁ U S.g (d₀ U S.X₂ y) = 0 := by
    rw [c₀_comm U S.g, hy']
    exact LinearMap.mem_ker.mp (G z).property
  choose v hv using fun i j =>
    ((topologicalModule_shortExact_sections_kernel hS (({i, j} : Finset I).inf U)).2
      (d₀ U S.X₂ y i j)).mp (congrArg (fun w : ModulePresheafCechOne S.X₃.obj U => w i j) hd)
  have hv' : c₁ U S.f v = d₀ U S.X₂ y := funext fun i => funext (hv i)
  have hvClosed : d₁ U S.X₁ v = 0 := by
    have hf : c₂ U S.f (d₁ U S.X₁ v) = 0 := by
      rw [c₁_comm U S.f, hv']
      exact modulePresheafCech_square S.X₂.obj U y
    funext i j k
    apply (topologicalModule_shortExact_sections_kernel hS (({i, j, k} : Finset I).inf U)).1
    have hi := congrArg (fun w : ModulePresheafCechTwo S.X₂.obj U => w i j k) hf
    change (S.f.hom.app (op (({i, j, k} : Finset I).inf U))).hom (d₁ U S.X₁ v i j k) = 0 at hi
    change (S.f.hom.app (op (({i, j, k} : Finset I).inf U))).hom (d₁ U S.X₁ v i j k) =
      (S.f.hom.app (op (({i, j, k} : Finset I).inf U))).hom 0
    rw [map_zero, hi]
  refine ⟨Submodule.Quotient.mk ⟨v, hvClosed⟩, ?_⟩
  rw [topologicalModuleCechHOneToDerivedOfPresentation_apply_lift U hS hU
    ⟨v, hvClosed⟩ y z hv'.symm hy']
  exact (congrArg E hz).trans (E.apply_symm_apply x)

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite-cover comparison is an isomorphism for a presentation
whose quotient sections lift on every member of the cover. -/
def topologicalModuleCechHOneEquivDerivedOfPresentation
    {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact) [Injective S.X₂]
    (hU : iSup U = ⊤)
    (hLift : ∀ i : I, Function.Surjective (S.g.hom.app (op (({i} : Finset I).inf U)))) :
    ModulePresheafCechHOne S.X₁.obj U ≃ₗ[K] topologicalModuleHOne S.X₁ :=
  LinearEquiv.ofBijective (topologicalModuleCechHOneToDerivedOfPresentation U hS hU).val
    ⟨(topologicalModuleCechHOneToDerivedOfPresentation U hS hU).property,
      topologicalModuleCechHOneToDerivedOfPresentation_surjective U hS hU hLift⟩

variable [EnoughInjectives (C (K := K) (T := T))]

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An injective presentation produces the map from Čech cohomology to
derived sheaf cohomology. -/
def topologicalModuleCechHOneToDerived (F : C (K := K) (T := T)) (hU : iSup U = ⊤) :
    {L : ModulePresheafCechHOne F.obj U →ₗ[K] topologicalModuleHOne F // Function.Injective L} := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  exact topologicalModuleCechHOneToDerivedOfPresentation U hS hU

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise lifting for the canonical injective presentation
makes the canonical finite-cover comparison surjective. -/
theorem topologicalModuleCechHOneToDerived_surjective_of_sections_lift
    (F : C (K := K) (T := T)) (hU : iSup U = ⊤)
    (hLift : ∀ i : I, Function.Surjective
      ((cokernel.π (Injective.ι F)).hom.app (op (({i} : Finset I).inf U)))) :
    Function.Surjective (topologicalModuleCechHOneToDerived U F hU).val := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  exact topologicalModuleCechHOneToDerivedOfPresentation_surjective U hS hU hLift

end

end Uniruledness.AbelianCover
