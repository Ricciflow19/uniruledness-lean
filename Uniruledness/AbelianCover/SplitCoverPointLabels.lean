import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Labels of a field-valued lift into a split cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from a one-point scheme to a coproduct of copies of X
lands in a unique copy, and its projection to X determines its map there. -/
theorem existsUnique_splitCoverPointLabel {W X : Scheme.{u}} [Unique W]
    (I : Type v) [Small.{u} I] (t : W ⟶ ∐ fun _ : I => X) :
    ∃! i : I, t =
      (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι (fun _ : I => X) i := by
  let F : I → Scheme.{u} := fun _ => X
  let C := Scheme.sigmaOpenCover F
  let w : W := default
  obtain ⟨i, x, hx⟩ : ∃ (i : I) (x : X), Sigma.ι F i x = t w := by
    let i := C.idx (t w)
    obtain ⟨x, hx⟩ := C.covers (t w)
    exact ⟨i, x, hx⟩
  have hRange : Set.range t ⊆ Set.range (Sigma.ι F i) := by
    rintro _ ⟨y, rfl⟩
    have hy : y = w := Subsingleton.elim _ _
    exact ⟨x, hx.trans (congrArg t hy).symm⟩
  let l := IsOpenImmersion.lift (Sigma.ι F i) t hRange
  have hLift : l ≫ Sigma.ι F i = t := IsOpenImmersion.lift_fac _ _ _
  have hProj : t ≫ Sigma.desc (fun _ : I => 𝟙 X) = l := by
    rw [← hLift, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
  have hLabel : t = (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι F i := by
    rw [hProj, hLift]
  refine ⟨i, hLabel, ?_⟩
  intro j hj
  let z := (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) w
  have hz : Sigma.ι F j z = Sigma.ι F i z := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : W ⟶ ∐ F => f w) (hj.symm.trans hLabel)
  have hSigma : (⟨j, z⟩ : Σ i, F i) = ⟨i, z⟩ :=
    (Scheme.sigmaMk F).injective (by simpa only [Scheme.sigmaMk_mk] using hz)
  exact congrArg Sigma.fst hSigma

end Uniruledness.AbelianCover
