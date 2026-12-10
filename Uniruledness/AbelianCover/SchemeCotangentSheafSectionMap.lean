import Uniruledness.AbelianCover.SchemeCotangentSheafUniversal
import Uniruledness.AbelianCover.SchemeModuleGroundPresheaf

/-!
# The canonical map from section-ring differentials to cotangent sheaf sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (M : X.Modules) (d : SchemeCotangentSheafDerivation K f M)

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The prescribed sheaf-valued derivation gives a map from
differentials of the functions on any open to sections of its target. -/
def schemeCotangentDerivationSectionMap (U : X.Opensᵒᵖ) :
    ((schemeCotangentPresheaf K f).obj U) →ₗ[K] ((schemeModuleGroundPresheaf K f M).obj U) := by
  let B := (schemeSectionsOver K f).obj U
  letI : Module B Γ(M, U.unop) := (M.val.obj U).isModule
  letI : Module K Γ(M, U.unop) := schemeModuleGroundAction K f M U.unop
  letI : IsScalarTower K B Γ(M, U.unop) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let δ : Derivation K B Γ(M, U.unop) := d.app U
  exact δ.liftKaehlerDifferential.restrictScalars K

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeCotangentDerivationSectionMap_D (U : X.Opensᵒᵖ) (a : (schemeSectionsOver K f).obj U) :
    schemeCotangentDerivationSectionMap K f M d U (D K ((schemeSectionsOver K f).obj U) a) = d.d a := by
  let B := (schemeSectionsOver K f).obj U
  letI : Module B Γ(M, U.unop) := (M.val.obj U).isModule
  letI : Module K Γ(M, U.unop) := schemeModuleGroundAction K f M U.unop
  letI : IsScalarTower K B Γ(M, U.unop) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let δ : Derivation K B Γ(M, U.unop) := d.app U
  exact Derivation.liftKaehlerDifferential_comp_D δ a

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeCotangentDerivationSectionMap_smul (U : X.Opensᵒᵖ)
    (a : (schemeSectionsOver K f).obj U) (x : Ω[((schemeSectionsOver K f).obj U)⁄K]) :
    (schemeCotangentDerivationSectionMap K f M d U (a • x) : Γ(M, U.unop)) =
      a • (schemeCotangentDerivationSectionMap K f M d U x : Γ(M, U.unop)) := by
  let B := (schemeSectionsOver K f).obj U
  letI : Module B Γ(M, U.unop) := (M.val.obj U).isModule
  letI : Module K Γ(M, U.unop) := schemeModuleGroundAction K f M U.unop
  letI : IsScalarTower K B Γ(M, U.unop) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let δ : Derivation K B Γ(M, U.unop) := d.app U
  exact δ.liftKaehlerDifferential.map_smul a x

set_option maxHeartbeats 8400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The maps from affine differentials obtained from a sheaf derivation
commute with all restrictions. -/
theorem schemeCotangentDerivationSectionMap_natural {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (x : (schemeCotangentPresheaf K f).obj U) :
    schemeCotangentDerivationSectionMap K f M d V ((schemeCotangentPresheaf K f).map i x) =
      (schemeModuleGroundPresheaf K f M).map i (schemeCotangentDerivationSectionMap K f M d U x) := by
  let A := (schemeSectionsOver K f).obj U
  let B := (schemeSectionsOver K f).obj V
  let r := ((schemeSectionsOver K f).map i).hom
  let u := schemeCotangentDerivationSectionMap K f M d U
  let v := schemeCotangentDerivationSectionMap K f M d V
  let q := cotangentOfAlgHom r
  change (v (q x) : Γ(M, V.unop)) = M.presheaf.map i (u x)
  have hx : x ∈ Submodule.span A (Set.range (D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun z _ => (v (q z) : Γ(M, V.unop)) = M.presheaf.map i (u z))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    rw [show q (D K A a) = D K B (r a) from cotangentOfAlgHom_D r a]
    rw [show v (D K B (r a)) = d.d (r a) from schemeCotangentDerivationSectionMap_D K f M d V _,
      show u (D K A a) = d.d a from schemeCotangentDerivationSectionMap_D K f M d U a]
    exact d.d_map i a
  · change (v (q 0) : Γ(M, V.unop)) = (M.presheaf.map i).hom (u 0)
    simp only [map_zero]
  · intro b c _ _ hb hc
    change (v (q (b + c)) : Γ(M, V.unop)) = (M.presheaf.map i).hom (u (b + c))
    simp only [map_add, hb, hc]
  · intro a b _ hb
    rw [show q (a • b) = r a • q b from cotangentOfAlgHom_smul r a b]
    rw [schemeCotangentDerivationSectionMap_smul K f M d V, hb,
      schemeCotangentDerivationSectionMap_smul K f M d U]
    exact (M.val.map_smul i a (u b)).symm

/-- The canonical morphism from the cotangent presheaf to the sections
of the cotangent sheaf. -/
def schemeRelativeCotangentToSheafSections :
    schemeCotangentPresheaf K f ⟶ schemeModuleGroundPresheaf K f (schemeRelativeCotangentSheaf K f) where
  app U := ModuleCat.ofHom (schemeCotangentDerivationSectionMap K f _
    (schemeCotangentSheafUniversalDerivation K f) U)
  naturality U V i := by
    apply ConcreteCategory.hom_ext
    intro x
    exact schemeCotangentDerivationSectionMap_natural K f _ (schemeCotangentSheafUniversalDerivation K f) i x

end

end Uniruledness.AbelianCover
