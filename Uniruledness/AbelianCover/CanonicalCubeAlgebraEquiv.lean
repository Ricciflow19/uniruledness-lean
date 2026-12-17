import Uniruledness.AbelianCover.RelativeCanonicalCubeAlgebraMaps

/-!
# Transport of the canonical cube along a ring isomorphism
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCubeOfAlgEquiv_cancel (n : ℕ) (e : A ≃ₐ[K] B)
    (x : RelativeCanonicalCube K A n) :
    canonicalCubeOfAlgHom n e.symm.toAlgHom (canonicalCubeOfAlgHom n e.toAlgHom x) = x := by
  have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := AlgHom.ext e.symm_apply_apply
  calc
    _ = canonicalCubeOfAlgHom n (e.symm.toAlgHom.comp e.toAlgHom) x :=
      (DFunLike.congr_fun (canonicalCubeOfAlgHom_comp n e.toAlgHom e.symm.toAlgHom) x).symm
    _ = canonicalCubeOfAlgHom n (AlgHom.id K A) x := congrArg (fun r => canonicalCubeOfAlgHom n r x) he
    _ = x := DFunLike.congr_fun (canonicalCubeOfAlgHom_id (K := K) (A := A) n) x

set_option backward.isDefEq.respectTransparency false in
/-- An algebra isomorphism identifies the two canonical cubes, with
the source module regarded over the target coordinate ring. -/
def canonicalCubeOfAlgEquiv (n : ℕ) (e : A ≃ₐ[K] B) :
    letI : Module B (RelativeCanonicalCube K A n) := Module.compHom _ e.symm.toRingHom
    RelativeCanonicalCube K A n ≃ₗ[B] RelativeCanonicalCube K B n := by
  letI : Module B (RelativeCanonicalCube K A n) := Module.compHom _ e.symm.toRingHom
  let F := canonicalCubeOfAlgHom n e.toAlgHom
  exact
    { toFun := F
      invFun := canonicalCubeOfAlgHom n e.symm.toAlgHom
      left_inv := canonicalCubeOfAlgEquiv_cancel n e
      right_inv := canonicalCubeOfAlgEquiv_cancel n e.symm
      map_add' := F.map_add
      map_smul' := fun r x => by
        change F (e.symm r • x) = r • F x
        rw [F.map_smulₛₗ]
        exact congrArg (fun a : B => a • F x) (e.apply_symm_apply r) }

theorem canonicalCubeOfAlgEquiv_apply (n : ℕ) (e : A ≃ₐ[K] B) (x : RelativeCanonicalCube K A n) :
    canonicalCubeOfAlgEquiv n e x = canonicalCubeOfAlgHom n e.toAlgHom x := rfl

end

end Uniruledness.AbelianCover
