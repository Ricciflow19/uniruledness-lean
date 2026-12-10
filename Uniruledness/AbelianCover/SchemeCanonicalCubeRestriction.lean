import Uniruledness.AbelianCover.SchemeCanonicalCubePresheaf
import Uniruledness.AbelianCover.SchemeCotangentPresheafComparison
import Uniruledness.AbelianCover.RelativeCanonicalCubeAlgebraMaps

/-!
# Restriction in the actual canonical cube presheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite
open PresheafOfModulesOfCommRing.Monoidal
open scoped TensorProduct

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the structured cotangent presheaf is the ordinary
map of Kähler differentials of the section-ring restriction. -/
theorem schemeRelativeCotangentPresheaf_map_apply {U V : X.Opensᵒᵖ} (j : U ⟶ V)
    (x : Ω[((schemeSectionsOver K f).obj U)⁄K]) :
    ((schemeRelativeCotangentPresheaf K f).map j).hom x =
      cotangentOfAlgHom ((schemeSectionsOver K f).map j).hom x := by
  let A := (schemeSectionsOver K f).obj U
  let B := (schemeSectionsOver K f).obj V
  let P := schemeRelativeCotangentPresheaf K f
  let r := ((schemeSectionsOver K f).map j).hom
  let u := P.restrictₛₗ j
  let v := cotangentOfAlgHom r
  change u x = v x
  have hx : x ∈ Submodule.span A (Set.range (D K A)) := by
    rw [span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun y _ => u y = v y) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    exact (schemeRelativeCotangentPresheaf_map_D K f j a).trans (cotangentOfAlgHom_D r a).symm
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro a x _ hx
    exact (u.map_smulₛₗ a x).trans
      ((congrArg (r a • ·) hx).trans (cotangentOfAlgHom_smul r a x).symm)

/-- The pure tensor of three decomposable top wedges, as a section
of the actual canonical cube presheaf. -/
def schemeCanonicalCubeWedgeTensor (n : ℕ) (U : X.Opensᵒᵖ)
    (x y z : Fin n → (schemeRelativeCotangentPresheaf K f).obj U) :
    (schemeCanonicalCubePresheaf K f n).obj U :=
  let w (v : Fin n → (schemeRelativeCotangentPresheaf K f).obj U) :=
    exteriorPower.ιMulti (X.presheaf.obj U) n v
  w x ⊗ₜ[X.presheaf.obj U] (w y ⊗ₜ[X.presheaf.obj U] w z)

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube restriction applies the differential map to
each entry of the three top wedges. -/
theorem schemeCanonicalCubePresheaf_map_wedgeTensor (n : ℕ) {U V : X.Opensᵒᵖ} (j : U ⟶ V)
    (x y z : Fin n → (schemeRelativeCotangentPresheaf K f).obj U) :
    ((schemeCanonicalCubePresheaf K f n).map j).hom (schemeCanonicalCubeWedgeTensor K f n U x y z) =
      schemeCanonicalCubeWedgeTensor K f n V
        (fun k => (schemeRelativeCotangentPresheaf K f).map j (x k))
        (fun k => (schemeRelativeCotangentPresheaf K f).map j (y k))
        (fun k => (schemeRelativeCotangentPresheaf K f).map j (z k)) := by
  let P := schemeRelativeCotangentPresheaf K f
  let M := schemeExteriorPowerPresheaf P n
  let w (v : Fin n → P.obj U) := exteriorPower.ιMulti (X.presheaf.obj U) n v
  let a (v : Fin n → P.obj U) : M.obj V := (M.map j).hom (w v)
  let b (v : Fin n → P.obj U) : M.obj V :=
    exteriorPower.ιMulti (X.presheaf.obj V) n (fun k => (P.map j (v k) : P.obj V))
  have h (v : Fin n → P.obj U) : a v = b v := schemeExteriorPowerPresheaf_map_wedge P n j v
  change ((tensorObj M (tensorObj M M)).map j).hom (w x ⊗ₜ[X.presheaf.obj U] (w y ⊗ₜ[X.presheaf.obj U] w z)) =
    b x ⊗ₜ[X.presheaf.obj V] (b y ⊗ₜ[X.presheaf.obj V] b z)
  let yz : (tensorObj M M).obj V := ((tensorObj M M).map j).hom (w y ⊗ₜ[X.presheaf.obj U] w z)
  calc
    _ = a x ⊗ₜ[X.presheaf.obj V] yz :=
      tensorObj_map_tmul (M₁ := M) (M₂ := tensorObj M M) j (w x) (w y ⊗ₜ[X.presheaf.obj U] w z)
    _ = a x ⊗ₜ[X.presheaf.obj V] (a y ⊗ₜ[X.presheaf.obj V] a z) :=
      congrArg (fun (t : (tensorObj M M).obj V) => a x ⊗ₜ[X.presheaf.obj V] t)
        (tensorObj_map_tmul (M₁ := M) (M₂ := M) j (w y) (w z))
    _ = _ := congrArg₂ (fun (u : M.obj V) (v : (tensorObj M M).obj V) => u ⊗ₜ[X.presheaf.obj V] v) (h x)
      (congrArg₂ (fun u v : M.obj V => u ⊗ₜ[X.presheaf.obj V] v) (h y) (h z))

set_option maxHeartbeats 8700000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every section of the canonical cube presheaf, restriction
agrees with the functorial cube map of the section algebra. -/
theorem schemeCanonicalCubePresheaf_map_apply (n : ℕ) {U V : X.Opensᵒᵖ} (j : U ⟶ V)
    (x : RelativeCanonicalCube K ((schemeSectionsOver K f).obj U) n) :
    ((schemeCanonicalCubePresheaf K f n).map j).hom x =
      canonicalCubeOfAlgHom n ((schemeSectionsOver K f).map j).hom x := by
  let A := (schemeSectionsOver K f).obj U
  let B := (schemeSectionsOver K f).obj V
  let r := ((schemeSectionsOver K f).map j).hom
  let P := schemeRelativeCotangentPresheaf K f
  let M := schemeExteriorPowerPresheaf P n
  let W := ⋀[A]^n Ω[A⁄K]
  let W' := ⋀[B]^n Ω[B⁄K]
  let b := exteriorPowerSemilinearMap n (cotangentOfAlgHomSemilinear r)
  have hb (y : W) : ((M.map j).hom y : W') = b y := by
    let a : W →ₛₗ[r.toRingHom] W' := M.restrictₛₗ j
    have h : a = b := by
      apply exteriorPowerSemilinearMap_ext n
      intro y
      change (M.map j).hom (exteriorPower.ιMulti A n y) =
        b (exteriorPower.ιMulti A n y)
      calc
        _ = exteriorPower.ιMulti B n (fun i => (P.map j (y i) : Ω[B⁄K])) :=
          schemeExteriorPowerPresheaf_map_wedge P n j y
        _ = exteriorPower.ιMulti B n (cotangentOfAlgHom r ∘ y) :=
          congrArg (exteriorPower.ιMulti B n)
            (funext fun i => show (P.map j (y i) : Ω[B⁄K]) = cotangentOfAlgHom r (y i) from
              schemeRelativeCotangentPresheaf_map_apply K f j (y i))
        _ = _ := (exteriorPowerSemilinearMap_wedge n (cotangentOfAlgHomSemilinear r) y).symm
    exact DFunLike.congr_fun h y
  have hPair (y : W ⊗[A] W) :
      ((tensorObj M M).map j).hom y = TensorProduct.map b b y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul y z =>
      exact (tensorObj_map_tmul (M₁ := M) (M₂ := M) j y z).trans
        ((congrArg₂ (fun v w : W' => v ⊗ₜ[B] w) (hb y) (hb z)).trans (TensorProduct.map_tmul b b y z).symm)
    | add y z hy hz => simp only [map_add, hy, hz]
  change ((tensorObj M (tensorObj M M)).map j).hom x = TensorProduct.map b (TensorProduct.map b b) x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y z =>
    exact (tensorObj_map_tmul (M₁ := M) (M₂ := tensorObj M M) j y z).trans
      ((congrArg₂ (fun (v : W') (w : W' ⊗[B] W') => v ⊗ₜ[B] w) (hb y) (hPair z)).trans
        (TensorProduct.map_tmul b (TensorProduct.map b b) y z).symm)
  | add y z hy hz => simp only [map_add, hy, hz]

end

end Uniruledness.AbelianCover
