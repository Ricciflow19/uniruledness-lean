import Uniruledness.AbelianCover.CotangentAlgebraMaps

/-!
# Transporting cotangent actions across affine coordinate isomorphisms
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

noncomputable section

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- An affine algebra isomorphism induces the corresponding cotangent
linear isomorphism over the ground ring. -/
def cotangentOfAlgEquiv (e : A ≃ₐ[K] B) : Ω[A⁄K] ≃ₗ[K] Ω[B⁄K] := by
  let F := cotangentOfAlgHom e.toAlgHom
  let G := cotangentOfAlgHom e.symm.toAlgHom
  have hGF : G.comp F = LinearMap.id := by
    rw [← cotangentOfAlgHom_comp, show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A from
      AlgHom.ext (fun x => e.symm_apply_apply x), cotangentOfAlgHom_id]
  have hFG : F.comp G = LinearMap.id := by
    rw [← cotangentOfAlgHom_comp, show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B from
      AlgHom.ext (fun x => e.apply_symm_apply x), cotangentOfAlgHom_id]
  exact
    { F with
      invFun := G
      left_inv := fun x => DFunLike.congr_fun hGF x
      right_inv := fun x => DFunLike.congr_fun hFG x }

@[simp]
theorem cotangentOfAlgEquiv_D (e : A ≃ₐ[K] B) (x : A) :
    cotangentOfAlgEquiv e (D K A x) = D K B (e x) :=
  cotangentOfAlgHom_D e.toAlgHom x

theorem cotangentOfAlgEquiv_smul (e : A ≃ₐ[K] B) (a : A) (x : Ω[A⁄K]) :
    cotangentOfAlgEquiv e (a • x) = e a • cotangentOfAlgEquiv e x :=
  cotangentOfAlgHom_smul e.toAlgHom a x

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating algebra endomorphisms through an affine isomorphism
conjugates their cotangent endomorphisms through its induced map. -/
theorem cotangentOfAlgEquiv_intertwines (e : A ≃ₐ[K] B) (σ : A →ₐ[K] A) (τ : B →ₐ[K] B)
    (h : e.toAlgHom.comp σ = τ.comp e.toAlgHom) (x : Ω[A⁄K]) :
    cotangentOfAlgEquiv e (cotangentOfAlgHom σ x) =
      cotangentOfAlgHom τ (cotangentOfAlgEquiv e x) := by
  have hMap := congrArg cotangentOfAlgHom h
  rw [cotangentOfAlgHom_comp, cotangentOfAlgHom_comp] at hMap
  exact DFunLike.congr_fun hMap x

/-- A cotangent eigencondition is preserved by a compatible change
of affine coordinates. -/
theorem cotangentOfAlgEquiv_eigen_iff (e : A ≃ₐ[K] B) (σ : A →ₐ[K] A) (τ : B →ₐ[K] B)
    (h : e.toAlgHom.comp σ = τ.comp e.toAlgHom) (c : K) (x : Ω[A⁄K]) :
    cotangentOfAlgHom σ x = c • x ↔
      cotangentOfAlgHom τ (cotangentOfAlgEquiv e x) = c • cotangentOfAlgEquiv e x := by
  rw [← cotangentOfAlgEquiv_intertwines e σ τ h, ← (cotangentOfAlgEquiv e).map_smul]
  exact (cotangentOfAlgEquiv e).injective.eq_iff.symm

end

end Uniruledness.AbelianCover
