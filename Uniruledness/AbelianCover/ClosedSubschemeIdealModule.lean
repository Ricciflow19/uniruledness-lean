import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Uniruledness.AbelianCover.ModuleShortExactSections
import Uniruledness.AppendixA.ModulePushforwardUnits

/-!
# The module of a closed subscheme's defining ideal
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- The defining ideal, as the module kernel of restriction to the
associated closed subscheme. -/
def closedSubschemeIdealModule (I : X.IdealSheafData) : X.Modules :=
  kernel (pushforwardUnitMap I.subschemeι)

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the module kernel has the sections prescribed by
the closed subscheme's ideal sheaf data. -/
def closedSubschemeIdealModuleSections (I : X.IdealSheafData) (U : X.affineOpens) :
    Γ(closedSubschemeIdealModule I, U.val) ≃ₗ[Γ(X, U.val)] (I.ideal U) := by
  let j := I.subschemeι
  let f := pushforwardUnitMap j
  let E : X.Modules ⥤ ModuleCat (X.ringCatSheaf.obj.obj (op U.val)) :=
    SheafOfModules.evaluation X.ringCatSheaf (op U.val)
  letI : PreservesFiniteLimits E :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U.val)))
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  let T := S.map E
  let l : Γ(closedSubschemeIdealModule I, U.val) →ₗ[Γ(X, U.val)] Γ(X, U.val) := T.f.hom
  have hExact : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel f)
  have hT : T.Exact := hExact.map_of_mono_of_preservesKernel E inferInstance inferInstance
  have hInjective : Function.Injective l :=
    (ModuleCat.mono_iff_injective (E.map (kernel.ι f))).mp inferInstance
  have hIdeal : I.ideal U = RingHom.ker (j.app U.val).hom :=
    (I.ker_subschemeι_app U).symm
  have hMem (x : Γ(closedSubschemeIdealModule I, U.val)) : l x ∈ I.ideal U := by
    rw [hIdeal]
    change j.app U.val (l x) = 0
    rw [← pushforwardUnitMap_app j U.val]
    exact ConcreteCategory.congr_hom T.zero x
  let l' : Γ(closedSubschemeIdealModule I, U.val) →ₗ[Γ(X, U.val)] (I.ideal U) :=
    l.codRestrict (I.ideal U) hMem
  refine LinearEquiv.ofBijective l' ⟨?_, ?_⟩
  · intro x y h
    exact hInjective (congrArg (fun z : I.ideal U => z.val) h)
  · intro x
    have hx : j.app U.val x.val = 0 :=
      (congrArg (fun J : Ideal Γ(X, U.val) => x.val ∈ J) hIdeal).mp x.property
    have hZero : T.g x.val = 0 := (pushforwardUnitMap_app j U.val x.val).trans hx
    obtain ⟨y, hy⟩ := T.moduleCat_exact_iff.mp hT x.val hZero
    exact ⟨y, Subtype.ext hy⟩

/-- A nonzerodivisor generator of the affine ideal supplies a frame of
the defining ideal module on that open. -/
def closedSubschemeIdealModuleSectionsPrincipal (I : X.IdealSheafData)
    (U : X.affineOpens) (r : Γ(X, U.val)) (hIdeal : I.ideal U = Ideal.span {r})
    (hRegular : Function.Injective fun a : Γ(X, U.val) => a * r) :
    Γ(closedSubschemeIdealModule I, U.val) ≃ₗ[Γ(X, U.val)] Γ(X, U.val) := by
  let R := Γ(X, U.val)
  let mul : R →ₗ[R] R :=
    { toFun := fun a => a * r
      map_add' := fun a b => add_mul a b r
      map_smul' := fun a b => mul_assoc a b r }
  have hMem (a : R) : mul a ∈ I.ideal U := by
    rw [hIdeal]
    exact Ideal.mem_span_singleton.mpr ⟨a, mul_comm a r⟩
  let l := mul.codRestrict (I.ideal U) hMem
  have hBij : Function.Bijective l := by
    constructor
    · intro a b h
      exact hRegular (congrArg (fun z : I.ideal U => z.val) h)
    · intro z
      have hz : z.val ∈ Ideal.span {r} :=
        (congrArg (fun J : Ideal R => z.val ∈ J) hIdeal).mp z.property
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hz
      exact ⟨a, Subtype.ext ((mul_comm a r).trans ha.symm)⟩
  exact (closedSubschemeIdealModuleSections I U).trans (LinearEquiv.ofBijective l hBij).symm

end

end Uniruledness.AbelianCover
