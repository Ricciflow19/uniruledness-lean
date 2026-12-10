import Mathlib.FieldTheory.IsAlgClosed.Basic
import Uniruledness.AbelianCover.NormalizationBoundaryIntersectionLength
import Uniruledness.AbelianCover.NormalizationFixedIntersectionBranchValues
import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Rational points at the ramified fixed triple boundary intersection
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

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
    exact hb (hr.symm.trans (by simp only [h, zero_pow (by decide)]))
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

private def zeroAndTwoNonzeroRootsEquiv (b : Fin 3 → K) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (h₀ : b 0 = 0) (h₁ : b 1 ≠ 0) (h₂ : b 2 ≠ 0) :
    Fin 3 × Fin 3 ≃ {t : Fin 3 → K // ∀ i, t i ^ 3 = b i} := by
  let e₁ := nonzeroCubeRootsEquiv hξ h₁
  let e₂ := nonzeroCubeRootsEquiv hξ h₂
  let f (p : Fin 3 × Fin 3) : {t : Fin 3 → K // ∀ i, t i ^ 3 = b i} :=
    ⟨![0, (e₁ p.1).val, (e₂ p.2).val], by
      intro i
      fin_cases i
      · change (0 : K) ^ 3 = b 0
        rw [h₀, zero_pow (by decide)]
      · exact (e₁ p.1).property
      · exact (e₂ p.2).property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    apply Prod.ext
    · exact e₁.injective (Subtype.ext (congrArg (fun t => t.val (1 : Fin 3)) h))
    · exact e₂.injective (Subtype.ext (congrArg (fun t => t.val (2 : Fin 3)) h))
  · intro t
    let t₁ : {r : K // r ^ 3 = b 1} := ⟨t.val 1, t.property 1⟩
    let t₂ : {r : K // r ^ 3 = b 2} := ⟨t.val 2, t.property 2⟩
    refine ⟨(e₁.symm t₁, e₂.symm t₂), Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · change (0 : K) = t.val 0
      by_contra h
      exact (pow_ne_zero 3 (Ne.symm h)) ((t.property 0).trans h₀)
    · exact congrArg Subtype.val (e₁.apply_symm_apply t₁)
    · exact congrArg Subtype.val (e₂.apply_symm_apply t₂)

variable (K) [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev s := (maximalChartOriginEvaluation K 0).toRingHom ∘ hBranchChartSections K 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At this fixed intersection one cubic coordinate vanishes and
the other two each admit three choices. -/
def hBranchFixedIntersectionFiber_pointCoordinates {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    (BranchAlgebra (s K) →ₐ[K] K) ≃ Fin 3 × Fin 3 := by
  have hs₀ : s K 0 = 0 := (hBranchChartOriginValue K 0).trans (by norm_num [hBranchCoefficient])
  have hs₁ : s K 1 = 1 := (hBranchChartOriginValue K 1).trans (by norm_num [hBranchCoefficient])
  have hs₂ : s K 2 = 1 := (hBranchChartOriginValue K 2).trans (by norm_num [hBranchCoefficient])
  have hs₃ : s K 3 = 2 := (hBranchChartOriginValue K 3).trans (by norm_num [hBranchCoefficient])
  let u : Kˣ := Units.mk0 2 (by norm_num)
  let π : Equiv.Perm (Fin 4) := Equiv.refl _
  let a := branchLocalRatio (s K ∘ π) u
  let E := branchMixedModelEquiv (s K) π u (show s K (π 3) = (u : K) from hs₃)
  let H : (BranchAlgebra (s K) →ₐ[K] K) ≃ (CubicRootAlgebra a →ₐ[K] K) :=
    { toFun := fun f => f.comp E.symm.toAlgHom
      invFun := fun f => f.comp E.toAlgHom
      left_inv := fun f => AlgHom.ext fun x => congrArg f (E.symm_apply_apply x)
      right_inv := fun f => AlgHom.ext fun x => congrArg f (E.apply_symm_apply x) }
  have h₀ : a 0 = 0 := by
    change (↑(u⁻¹) : K) * s K 0 = 0
    rw [hs₀, mul_zero]
  have h₁ : a 1 ≠ 0 := by
    change (↑(u⁻¹) : K) * s K 1 ≠ 0
    rw [hs₁, mul_one]
    exact (u⁻¹).ne_zero
  have h₂ : a 2 ≠ 0 := by
    change (↑(u⁻¹) : K) * s K 2 ≠ 0
    rw [hs₂, mul_one]
    exact (u⁻¹).ne_zero
  exact H.trans ((cubicRootPointEquiv a).trans (zeroAndTwoNonzeroRootsEquiv a hξ h₀ h₁ h₂).symm)

set_option backward.isDefEq.respectTransparency false in
private def affineRationalPointEquiv (R : Type u) [CommRing R] [Algebra K R] :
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

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual nonreduced fixed-boundary pullback has nine rational
points over the algebraically closed coefficient field. -/
theorem hBranchNormalization_fixedBoundaryIntersection_card_points {ξ : K}
    (hξ : IsPrimitiveRoot ξ 3) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let b := boundaryIntersectionInclusion K (chartFacets 0)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let f := pullback.fst b p ≫ b ≫ toricStructureMap K
    Nat.card {x : Spec (CommRingCat.of K) ⟶ pullback b p // x ≫ f = 𝟙 _} = 9 := by
  let b := boundaryIntersectionInclusion K (chartFacets 0)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let f := pullback.fst b p ≫ b ≫ toricStructureMap K
  obtain ⟨E, hE, _⟩ := hBranchNormalization_maximalBoundaryIntersection_length K 0 hζ
  let R := BranchAlgebra (s K)
  let g := Spec.map (CommRingCat.ofHom (algebraMap K R))
  have hg : E.inv ≫ f = g := hE
  let J : {x : Spec (CommRingCat.of K) ⟶ pullback b p // x ≫ f = 𝟙 _} ≃
      {x : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) // x ≫ g = 𝟙 _} :=
    { toFun := fun x => ⟨x.val ≫ E.hom, by rw [Category.assoc, ← hg, E.hom_inv_id_assoc, x.property]⟩
      invFun := fun x => ⟨x.val ≫ E.inv, by rw [Category.assoc, hg, x.property]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  let T := J.trans ((affineRationalPointEquiv K R).trans (hBranchFixedIntersectionFiber_pointCoordinates K hξ))
  exact (Nat.card_congr T).trans (by simp)

end

end Uniruledness.AbelianCover
