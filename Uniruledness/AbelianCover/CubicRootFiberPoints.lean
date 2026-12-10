import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# The geometric points of a cubic branch algebra
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable {K : Type u} [Field K] [IsAlgClosed K]

private def nonzeroCubeRootsEquiv {ξ b : K} (hξ : IsPrimitiveRoot ξ 3) (hb : b ≠ 0) :
    Fin 3 ≃ {r : K // r ^ 3 = b} := by
  classical
  let hRoot := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < (3 : ℕ))
  let r := hRoot.choose
  have hr : r ^ 3 = b := hRoot.choose_spec
  have hr₀ : r ≠ 0 := by
    intro h
    apply hb
    rw [← hr, h, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  let f (i : Fin 3) : {t : K // t ^ 3 = b} := ⟨r * ξ ^ i.val, by
    have h : (ξ ^ i.val) ^ 3 = 1 := by rw [← pow_mul, mul_comm i.val, pow_mul, hξ.pow_eq_one, one_pow]
    rw [mul_pow, hr, h, mul_one]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have he : r * ξ ^ i.val = r * ξ ^ j.val := congrArg Subtype.val hij
    exact Fin.ext (hξ.pow_inj i.isLt j.isLt (mul_left_cancel₀ hr₀ he))
  · intro t
    have ht : (t.val / r) ^ 3 = 1 := by rw [div_pow, t.property, hr, div_self hb]
    obtain ⟨i, hi, he⟩ := hξ.eq_pow_of_pow_eq_one ht
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    change r * ξ ^ i = t.val
    rw [he, mul_comm, div_mul_cancel₀ _ hr₀]

private def cubicRootPointEquiv (a : Fin 3 → K) :
    (CubicRootAlgebra a →ₐ[K] K) ≃ {t : Fin 3 → K // ∀ i, t i ^ 3 = a i} where
  toFun f := ⟨fun i => f (cubicRoot a i), fun i => by
    rw [← map_pow, cubicRoot_cube, f.commutes, Algebra.algebraMap_self_apply]⟩
  invFun t := cubicRootLift a t.val (fun i => by simpa only [Algebra.algebraMap_self_apply] using t.property i)
  left_inv f := cubicRootHom_ext (fun i => cubicRootLift_root _ _ _ i)
  right_inv t := Subtype.ext (funext fun i => cubicRootLift_root _ _ _ i)

set_option backward.isDefEq.respectTransparency false in
/-- Each nonzero cubic coordinate gives three choices. A zero cubic
coordinate gives only one. -/
def cubicRootFiberPointEquiv (a : Fin 3 → K) {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    (CubicRootAlgebra a →ₐ[K] K) ≃ ({i : Fin 3 // a i ≠ 0} → Fin 3) := by
  classical
  let I := {i : Fin 3 // a i ≠ 0}
  let e (i : I) := nonzeroCubeRootsEquiv hξ i.property
  let t (f : I → Fin 3) (i : Fin 3) : K :=
    if hi : a i ≠ 0 then (e ⟨i, hi⟩ (f ⟨i, hi⟩)).val else 0
  have ht (f : I → Fin 3) (i : Fin 3) : t f i ^ 3 = a i := by
    by_cases hi : a i ≠ 0
    · simpa only [t, dif_pos hi] using (e ⟨i, hi⟩ (f ⟨i, hi⟩)).property
    · simp only [t, dif_neg hi, zero_pow (by decide : (3 : ℕ) ≠ 0)]
      exact (not_not.mp hi).symm
  refine (cubicRootPointEquiv a).trans
    { toFun := fun r i => (e i).symm ⟨r.val i, r.property i⟩
      invFun := fun f => ⟨t f, ht f⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    apply Subtype.ext
    funext i
    change t (fun j => (e j).symm ⟨r.val j, r.property j⟩) i = r.val i
    by_cases hi : a i ≠ 0
    · simp only [t, dif_pos hi, Equiv.apply_symm_apply]
    · simp only [t, dif_neg hi]
      by_contra h
      exact pow_ne_zero 3 (Ne.symm h) ((r.property i).trans (not_not.mp hi))
  · intro f
    funext i
    have h : (⟨t f i, ht f i⟩ : {r : K // r ^ 3 = a i}) = e i (f i) :=
      Subtype.ext (by simp only [t, dif_pos i.property])
    exact (congrArg (e i).symm h).trans ((e i).symm_apply_apply (f i))

private theorem branchRatio_ne_zero_iff (s : Fin 4 → K) (π : Equiv.Perm (Fin 4))
    (u : Kˣ) (i : Fin 3) :
    branchLocalRatio (s ∘ π) u i ≠ 0 ↔ s (π i.castSucc) ≠ 0 := by
  change (↑(u⁻¹) : K) * s (π i.castSucc) ≠ 0 ↔ _
  exact ⟨fun h hz => h (by rw [hz, mul_zero]), mul_ne_zero (u⁻¹).ne_zero⟩

private def branchNonzeroCoordinateEquiv (s : Fin 4 → K) (π : Equiv.Perm (Fin 4))
    (u : Kˣ) (hu : s (π 3) = (u : K)) :
    Fin 1 ⊕ {i : Fin 3 // branchLocalRatio (s ∘ π) u i ≠ 0} ≃ {i : Fin 4 // s i ≠ 0} := by
  have h₃ : s (π 3) ≠ 0 := by rw [hu]; exact u.ne_zero
  let f : Fin 1 ⊕ {i : Fin 3 // branchLocalRatio (s ∘ π) u i ≠ 0} → {i : Fin 4 // s i ≠ 0}
    | .inl _ => ⟨π 3, h₃⟩
    | .inr i => ⟨π i.val.castSucc, (branchRatio_ne_zero_iff s π u i).mp i.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Subsingleton.elim x y)
    · have he : π 3 = π y.val.castSucc := congrArg Subtype.val h
      exact False.elim (Fin.castSucc_ne_last y.val (π.injective he).symm)
    · have he : π x.val.castSucc = π 3 := congrArg Subtype.val h
      exact False.elim (Fin.castSucc_ne_last x.val (π.injective he))
    · have he : π x.val.castSucc = π y.val.castSucc := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext (Fin.castSucc_injective 3 (π.injective he)))
  · intro i
    obtain ⟨j, hj⟩ := π.surjective i.val
    revert hj
    refine Fin.lastCases ?_ (fun j hj => ?_) j
    · intro hj
      exact ⟨Sum.inl 0, Subtype.ext hj⟩
    · have hz : s (π j.castSucc) ≠ 0 := fun h => i.property (hj ▸ h)
      exact ⟨Sum.inr ⟨j, (branchRatio_ne_zero_iff s π u j).mpr hz⟩, Subtype.ext hj⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a cubic branch algebra with at least one nonzero branch
value, the number of geometric points is three to the number of
nonzero values after the denominator is excluded. -/
theorem branchAlgebra_card_rationalPoints (s : Fin 4 → K) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (hs : ∃ j, s j ≠ 0) :
    Nat.card (BranchAlgebra s →ₐ[K] K) = 3 ^ (Nat.card {j : Fin 4 // s j ≠ 0} - 1) := by
  obtain ⟨j, hj⟩ := hs
  let π := Equiv.swap (3 : Fin 4) j
  have hπ : π 3 = j := Equiv.swap_apply_left _ _
  let u : Kˣ := Units.mk0 (s j) hj
  have hu : s (π 3) = (u : K) := congrArg s hπ
  let a := branchLocalRatio (s ∘ π) u
  let E := branchMixedModelEquiv s π u hu
  let H : (BranchAlgebra s →ₐ[K] K) ≃ (CubicRootAlgebra a →ₐ[K] K) :=
    { toFun := fun f => f.comp E.symm.toAlgHom
      invFun := fun f => f.comp E.toAlgHom
      left_inv := fun f => AlgHom.ext fun x => congrArg f (E.symm_apply_apply x)
      right_inv := fun f => AlgHom.ext fun x => congrArg f (E.apply_symm_apply x) }
  have h := Nat.card_congr (branchNonzeroCoordinateEquiv s π u hu)
  rw [Nat.card_sum, Nat.card_fin] at h
  change 1 + Nat.card {i : Fin 3 // a i ≠ 0} = Nat.card {j : Fin 4 // s j ≠ 0} at h
  rw [Nat.card_congr (H.trans (cubicRootFiberPointEquiv a hξ)), Nat.card_fun, Nat.card_fin, ← h]
  congr 1 <;> omega


set_option backward.isDefEq.respectTransparency false in
/-- Rational points of an affine scheme are the algebra maps to its ground field. -/
def affineRationalPointEquiv (K : Type u) [Field K] (R : Type u) [CommRing R] [Algebra K R] :
    {h : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) //
      h ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _} ≃ (R →ₐ[K] K) where
  toFun p :=
    { (Spec.preimage p.val).hom with
      commutes' := fun a => by
        have h := congrArg Spec.preimage p.property
        rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h
        exact ConcreteCategory.congr_hom h a }
  invFun f := ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    rw [← Spec.map_comp, Spec.map_eq_id]
    apply CommRingCat.hom_ext
    exact RingHom.ext f.commutes⟩
  left_inv p := Subtype.ext (Spec.map_preimage p.val)
  right_inv f := by
    apply AlgHom.ext
    intro a
    exact ConcreteCategory.congr_hom (Spec.preimage_map (CommRingCat.ofHom f.toRingHom)) a

end

end Uniruledness.AbelianCover
