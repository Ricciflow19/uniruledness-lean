import Uniruledness.AbelianCover.FundamentalGroupProductModels
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Normal generation by a map of fundamental groups is invariant
under homotopy of the map. -/

namespace Uniruledness.AbelianCover

open CategoryTheory Function Set
open scoped ContinuousMap

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}

/-- A homotopy conjugates the two induced maps by the path traced by
the basepoint. -/
theorem fundamentalGroup_maps_conjugate_of_homotopy (H : f.Homotopy g) (x : X) :
    ∃ D : FundamentalGroup Y (f x) ≃* FundamentalGroup Y (g x),
      (D.toMonoidHom.comp (FundamentalGroup.map f x)) = FundamentalGroup.map g x := by
  let T := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  let α := asIso (T.app (FundamentalGroupoid.mk x))
  refine ⟨α.conj, ?_⟩
  apply MonoidHom.ext
  intro a
  apply End.homEquiv.injective
  change α.inv ≫ (FundamentalGroupoid.map f).map a.toArrow ≫ α.hom =
    (FundamentalGroupoid.map g).map a.toArrow
  have hNat : (FundamentalGroupoid.map f).map a.toArrow ≫ α.hom =
      α.hom ≫ (FundamentalGroupoid.map g).map a.toArrow := T.naturality a.toArrow
  rw [hNat, ← Category.assoc, α.inv_hom_id, Category.id_comp]

/-- If the image of the first map normally generates the fundamental
group, so does the image of the homotopic map. -/
theorem fundamentalGroup_normalGenerators_of_homotopy (H : f.Homotopy g) (x : X)
    (h : Subgroup.normalClosure (FundamentalGroup.map f x).range.carrier = ⊤) :
    Subgroup.normalClosure (FundamentalGroup.map g x).range.carrier = ⊤ := by
  obtain ⟨D, hD⟩ := fundamentalGroup_maps_conjugate_of_homotopy H x
  let S := (FundamentalGroup.map f x).range
  have hImage : D.toMonoidHom '' S.carrier = (FundamentalGroup.map g x).range.carrier := by
    rw [← hD, MonoidHom.range_comp]
    rfl
  rw [← hImage, ← Subgroup.map_normalClosure _ _ D.surjective]
  change (Subgroup.normalClosure S.carrier).map D.toMonoidHom = ⊤
  rw [h, Subgroup.map_top_of_surjective _ D.surjective]

end

end Uniruledness.AbelianCover
