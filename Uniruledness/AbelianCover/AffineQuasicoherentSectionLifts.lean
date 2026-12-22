import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Lifting sections along affine quasi-coherent epimorphisms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent epimorphism on an affine spectrum is surjective on
global sections. -/
theorem affineQuasicoherent_epi_surjective_sections {A : CommRingCat.{u}}
    {M N : (Spec A).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) [Epi f] : Function.Surjective (f.app ⊤) := by
  let F := tilde.functor A
  let G := moduleSpecΓFunctor (R := A)
  let g := G.map f
  let eM : F.obj (G.obj M) ≅ M := asIso M.fromTildeΓ
  let eN : F.obj (G.obj N) ≅ N := asIso N.fromTildeΓ
  have h : F.map g ≫ eN.hom = eM.hom ≫ f :=
    (Scheme.Modules.fromTildeΓNatTrans (R := A)).naturality f
  have hEq : F.map g = (eM.hom ≫ f) ≫ eN.inv := by
    calc
      _ = (F.map g ≫ eN.hom) ≫ eN.inv := by simp [Category.assoc]
      _ = _ := congrArg (fun z => z ≫ eN.inv) h
  letI : Epi (F.map g) := by
    rw [hEq]
    infer_instance
  letI : Epi g := by
    constructor
    intro P a b hab
    apply F.map_injective
    apply (cancel_epi (F.map g)).mp
    simpa only [← Functor.map_comp] using congrArg F.map hab
  exact (ModuleCat.epi_iff_surjective g).mp inferInstance

end Uniruledness.AbelianCover
