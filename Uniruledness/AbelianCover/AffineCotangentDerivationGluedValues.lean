import Uniruledness.AbelianCover.AffineCotangentPrincipalDerivationNaturality

/-!
# Glue the values of the principal-open derivations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace.Opens

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]
variable (M : (Spec A).Modules)

attribute [local instance] affineModuleSectionsOverCoordinates affineModuleSectionsOverGround

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineDerivation_values_exists (d : Derivation K A Γ(M, ⊤))
    (U : (Spec A).Opens) (x : Γ(Spec A, U)) :
    ∃ y : Γ(M, U), ∀ (r : A) (i : PrimeSpectrum.basicOpen r ⟶ U),
      M.presheaf.map i.op y =
        affinePrincipalDerivation K A M d r ((Spec A).presheaf.map i.op x) := by
  let J := {r : A // PrimeSpectrum.basicOpen r ≤ U}
  let V (r : J) : (Spec A).Opens := PrimeSpectrum.basicOpen r.val
  let j (r : J) : V r ⟶ U := homOfLE r.property
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (Spec A)) := ⟨M.presheaf, M.isSheaf⟩
  let v (r : J) : Γ(M, V r) :=
    affinePrincipalDerivation K A M d r.val ((Spec A).presheaf.map (j r).op x)
  have hCompat : TopCat.Presheaf.IsCompatible F.1 V v := by
    intro r s
    have h (W : (Spec A).Opens) (i₀ : W ⟶ V r) (i₁ : W ⟶ V s)
        (a : A) (ha : PrimeSpectrum.basicOpen a = W) :
        M.presheaf.map i₀.op (v r) = M.presheaf.map i₁.op (v s) := by
      subst W
      change M.presheaf.map i₀.op (affinePrincipalDerivation K A M d r.val
          ((Spec A).presheaf.map (j r).op x)) =
        M.presheaf.map i₁.op (affinePrincipalDerivation K A M d s.val
          ((Spec A).presheaf.map (j s).op x))
      rw [← affinePrincipalDerivation_naturality K A M d i₀,
        ← affinePrincipalDerivation_naturality K A M d i₁]
      have hComp : (j r).op ≫ i₀.op = (j s).op ≫ i₁.op := Subsingleton.elim _ _
      rw [← ConcreteCategory.comp_apply, ← (Spec A).presheaf.map_comp,
        hComp, (Spec A).presheaf.map_comp, ConcreteCategory.comp_apply]
    exact h _ _ _ (r.val * s.val) (PrimeSpectrum.basicOpen_mul r.val s.val)
  obtain ⟨y, hy, _⟩ := F.existsUnique_gluing' V U j
    (affinePrincipalOpens_cover A U).ge v hCompat
  refine ⟨y, fun r i => ?_⟩
  let r' : J := ⟨r, i.le⟩
  have h : j r' = i := Subsingleton.elim _ _
  simpa only [v, h] using hy r'

/-- The section obtained by gluing all principal-open derivative values. -/
def affineDerivationGluedValue (d : Derivation K A Γ(M, ⊤))
    (U : (Spec A).Opens) (x : Γ(Spec A, U)) : Γ(M, U) :=
  (affineDerivation_values_exists K A M d U x).choose

/-- The glued derivative restricts to the specified principal-open derivative. -/
theorem affineDerivationGluedValue_restrict_basic (d : Derivation K A Γ(M, ⊤))
    {U : (Spec A).Opens} (x : Γ(Spec A, U)) (r : A) (i : PrimeSpectrum.basicOpen r ⟶ U) :
    M.presheaf.map i.op (affineDerivationGluedValue K A M d U x) =
      affinePrincipalDerivation K A M d r ((Spec A).presheaf.map i.op x) :=
  (affineDerivation_values_exists K A M d U x).choose_spec r i

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of sections may be checked on all principal opens of the
ambient affine scheme contained in the given open. -/
theorem affineModuleSections_ext_basic {U : (Spec A).Opens} {x y : Γ(M, U)}
    (h : ∀ (r : A) (i : PrimeSpectrum.basicOpen r ⟶ U),
      M.presheaf.map i.op x = M.presheaf.map i.op y) : x = y := by
  let J := {r : A // PrimeSpectrum.basicOpen r ≤ U}
  let V (r : J) : (Spec A).Opens := PrimeSpectrum.basicOpen r.val
  let j (r : J) : V r ⟶ U := homOfLE r.property
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (Spec A)) := ⟨M.presheaf, M.isSheaf⟩
  exact F.eq_of_locally_eq' V U j (affinePrincipalOpens_cover A U).ge x y
    (fun r => h r.val (j r))

end

end Uniruledness.AbelianCover
