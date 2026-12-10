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
  let l := T.f.hom
  have hExact : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel f)
  have hT : T.Exact := hExact.map_of_mono_of_preservesKernel E inferInstance inferInstance
  have hInjective : Function.Injective l :=
    (ModuleCat.mono_iff_injective (E.map (kernel.ι f))).mp inferInstance
  have hIdeal : I.ideal U = RingHom.ker (j.app U.val).hom := by
    calc
      I.ideal U = j.ker.ideal U :=
        congrArg (fun J : X.IdealSheafData => J.ideal U)
          (Scheme.IdealSheafData.ker_subschemeι I).symm
      _ = _ := by
        rw [Scheme.ker_of_isAffine]
        simp
  have hMem (x : E.obj S.X₁) : l x ∈ I.ideal U := by
    rw [hIdeal]
    change j.app U.val (l x) = 0
    rw [← pushforwardUnitMap_app j U.val]
    exact ConcreteCategory.congr_hom T.zero x
  refine LinearEquiv.ofBijective (l.codRestrict (I.ideal U) hMem) ⟨?_, ?_⟩
  · intro x y h
    exact hInjective (congrArg (fun z : I.ideal U => z.val) h)
  · intro x
    have hx : j.app U.val x.val = 0 := by
      have hm := x.property
      rw [hIdeal] at hm
      exact hm
    have hZero : T.g x.val = 0 := (pushforwardUnitMap_app j U.val x.val).trans hx
    obtain ⟨y, hy⟩ := T.moduleCat_exact_iff.mp hT x.val hZero
    exact ⟨y, Subtype.ext hy⟩

end

end Uniruledness.AbelianCover
