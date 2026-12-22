import Uniruledness.AbelianCover.GlobalSectionFrameCoefficients
import Uniruledness.AbelianCover.FiniteLinearNonvanishing

/-!
# Choosing a section nonvanishing at a finite collection of scheme points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

universe u v

variable (K : Type u) [Field K] [Infinite K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) {M : X.Modules}
    {I : Type v} (z : I → X) (U : I → X.Opens) (E : ∀ i, SchemeLineFrame M (U i))
    (hz : ∀ i, z i ∈ U i)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
include K f in

/-- If each of finitely many points admits a section with nonzero
value, one global section is nonzero at all of them simultaneously. -/
theorem exists_globalSection_nonvanishing (T : Finset I)
    (hGen : ∀ i ∈ T, ∃ s : Γ(M,⊤),
      X.evaluation (U i) (z i) (hz i) (lineFrameGlobalCoefficient (E i) s) ≠ 0) :
    ∃ s : Γ(M,⊤), ∀ i ∈ T,
      X.evaluation (U i) (z i) (hz i) (lineFrameGlobalCoefficient (E i) s) ≠ 0 := by
  let R := Γ(X,⊤)
  let A (i : I) := Γ(X,U i)
  let F (i : I) := X.residueField (z i)
  let c := (schemeSectionsGroundHom K f ⊤).hom
  let v (i : I) := (X.evaluation (U i) (z i) (hz i)).hom
  let d (i : I) := (v i).comp (schemeSectionsGroundHom K f (U i)).hom
  letI : Module K Γ(M,⊤) := Module.compHom Γ(M,⊤) c
  letI (i : I) : Module K (F i) := Module.compHom (F i) (d i)
  let L (i : I) : Γ(M,⊤) →ₗ[K] F i :=
    { toFun := fun s => v i (lineFrameGlobalCoefficient (E i) s)
      map_add' := by
        intro s t
        rw [lineFrameGlobalCoefficient_add,map_add]
      map_smul' := by
        intro a s
        change v i (lineFrameGlobalCoefficient (E i) (c a • s)) =
          d i a * v i (lineFrameGlobalCoefficient (E i) s)
        rw [lineFrameGlobalCoefficient_smul,map_mul]
        have hc : X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (c a) =
            schemeSectionsGroundHom K f (U i) a :=
          ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality K f
            (homOfLE (le_top : U i ≤ ⊤)).op) a
        rw [hc]
        rfl }
  have hNonzero (i : I) (hi : i ∈ T) : L i ≠ 0 := by
    obtain ⟨s,hs⟩ := hGen i hi
    intro h
    exact hs (congrArg (fun l : Γ(M,⊤) →ₗ[K] F i => l s) h)
  exact exists_finite_linear_nonvanishing T L hNonzero

/-- Nonzero evaluation of the regular coefficient says that the
corresponding germ is a unit in the local ring. -/
theorem lineFrameGlobalCoefficient_isUnit_germ (i : I) (s : Γ(M,⊤))
    (hs : X.evaluation (U i) (z i) (hz i) (lineFrameGlobalCoefficient (E i) s) ≠ 0) :
    IsUnit (X.presheaf.germ (U i) (z i) (hz i) (lineFrameGlobalCoefficient (E i) s)) :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hs

end

end Uniruledness.AbelianCover
