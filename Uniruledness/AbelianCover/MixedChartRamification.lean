import Mathlib.RingTheory.Etale.Kaehler
import Uniruledness.AbelianCover.CubicRamificationInCoordinates
import Uniruledness.AbelianCover.MixedBranchSmooth
import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# The cotangent determinant on the mixed normalization charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits KaehlerDifferential TensorProduct

noncomputable section

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coordinate differentials form a basis on a chart étale over
affine three-space. -/
theorem exists_etaleCoordinateDifferentialBasis (r : Fin 3 → A)
    [Etale (cubeChartCoordinateMap k A r)] :
    ∃ b : Module.Basis (Fin 3) A Ω[A⁄k], ∀ j, b j = D k A (r j) := by
  let P := CubeChartRing k
  let f : P →ₐ[k] A := MvPolynomial.aeval r
  let _ : Algebra P A := f.toRingHom.toAlgebra
  let _ : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq (fun s => (f.commutes s).symm)
  have hs : Etale (Spec.map (CommRingCat.ofHom f.toRingHom)) :=
    inferInstanceAs (Etale (cubeChartCoordinateMap k A r))
  have he : f.toRingHom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hs
  let _ : Algebra.Etale P A := RingHom.etale_algebraMap.mp he
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k P A
  let b := (KaehlerDifferential.mvPolynomialBasis k (Fin 3)).baseChange A
  refine ⟨b.map E, fun j => ?_⟩
  apply E.symm.injective
  have hX : algebraMap P A (MvPolynomial.X j) = r j := MvPolynomial.aeval_X r j
  rw [← hX]
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]

/-- Coordinate functions on the full local cover use roots precisely for
the active branches. -/
def mixedChartAffineCoordinates (a r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) :
    CubicRootAlgebra a :=
  if i ∈ B then cubicRoot a i else algebraMap A (CubicRootAlgebra a) (r i)

private theorem cubeChartEquationIsoPushout_inv_inr (r : Fin 3 → A) (B : Finset (Fin 3)) :
    pushout.inr (cubeChartCoordinateRingHom k r) (cubeChartPowerRingHom k B) ≫
      (cubeChartEquationIsoPushout k r B).inv =
        CommRingCat.ofHom (MvPolynomial.aeval (cubeChartRoot r B) :
          CubeChartRing k →ₐ[k] CubeChartEquationAlgebra r B).toRingHom := by
  unfold cubeChartEquationIsoPushout
  exact pushout.inr_desc _ _ _

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem mixedChartToAffineSpace_eq_coordinateMap (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) :
    mixedChartToAffineSpace k A a r B hr =
      cubeChartCoordinateMap k (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r B) := by
  let f := cubeChartCoordinateRingHom k r
  let g := cubeChartPowerRingHom k B
  let e := cubeChartEquationIsoPushout k r B
  let P := CubicRootAlgebra a
  let Q := CubeChartEquationAlgebra r B
  let c := mixedChartCoreMap a r B hr
  let w : CubeChartRing k →ₐ[k] Q := MvPolynomial.aeval (cubeChartRoot r B)
  let h := isPullback_SpecMap_pushout f g
  change Spec.map (CommRingCat.ofHom c.toRingHom) ≫ Spec.map e.inv ≫
    h.isoPullback.hom ≫ pullback.snd (Spec.map f) (Spec.map g) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
      (mixedChartAffineCoordinates A a r B) : CubeChartRing k →ₐ[k] P).toRingHom)
  rw [h.isoPullback_hom_snd, ← Spec.map_comp (pushout.inr f g) e.inv]
  have hRight : pushout.inr f g ≫ e.inv = CommRingCat.ofHom w.toRingHom :=
    cubeChartEquationIsoPushout_inv_inr k A r B
  rw [hRight, ← Spec.map_comp]
  apply congrArg Spec.map
  have he : (c.restrictScalars k).comp w = MvPolynomial.aeval (mixedChartAffineCoordinates A a r B) := by
    ext i
    change c (w (MvPolynomial.X i)) = MvPolynomial.aeval
      (mixedChartAffineCoordinates A a r B) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact cubeChartEquationLift_root _ _ _ _ _
  exact CommRingCat.hom_ext (RingHom.ext fun x => AlgHom.congr_fun he x)

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every mixed chart the determinant of cotangent pullback generates
the square of each active ramification ideal. -/
theorem mixedChartCotangent_determinantIdeal (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] :
    let P := CubicRootAlgebra a
    ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄k], ∃ b₁ : Module.Basis (Fin 3) P Ω[P⁄k],
      Ideal.span ({(LinearMap.toMatrix (b₀.baseChange P) b₁
        (KaehlerDifferential.mapBaseChange k A P)).det} : Set P) =
        ∏ j ∈ B, Ideal.span ({cubicRoot a j} : Set P) ^ 2 := by
  let P := CubicRootAlgebra a
  let w := mixedChartAffineCoordinates A a r B
  have he := mixedChartToAffineSpace_etale k A a r B hr hUnit h3
  rw [mixedChartToAffineSpace_eq_coordinateMap] at he
  let _ : Etale (cubeChartCoordinateMap k P w) := he
  obtain ⟨b₀, hb₀⟩ := exists_etaleCoordinateDifferentialBasis k A r
  obtain ⟨b₁, hb₁⟩ := exists_etaleCoordinateDifferentialBasis k P w
  have hPower (j : Fin 3) :
      algebraMap A P (r j) = if j ∈ B then w j ^ 3 else w j := by
    by_cases hj : j ∈ B
    · simp [P, w, mixedChartAffineCoordinates, hj, hr j hj, cubicRoot_cube]
    · simp [P, w, mixedChartAffineCoordinates, hj]
  have hThree : IsUnit (3 : P) := by
    have h := h3.map (algebraMap A P)
    simpa only [map_ofNat] using h
  refine ⟨b₀, b₁, (cubicCotangentInCoordinates_determinantIdeal B r w b₀ b₁ hb₀ hb₁ hPower hThree).trans ?_⟩
  apply Finset.prod_congr rfl
  intro j hj
  simp [P, w, mixedChartAffineCoordinates, hj]


set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a transverse affine chart of the actual relative normalization,
the affine model respects the structural morphism and the determinant
of cotangent pullback has the cubic ramification multiplicities. -/
theorem branchNormalization_mixedChart_determinantIdeal
    (K : Type u) [Field K] (X : Scheme.{u}) [IsIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [Algebra K Γ(X, U)]
    (s : Fin 4 → Γ(X, U))
    (χ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : Γ(X, U)ˣ) (hv : s (π 3) = (v : Γ(X, U)))
    (r : Fin 3 → Γ(X, U)) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : Γ(X, U))) [Etale (cubeChartCoordinateMap K Γ(X, U) r)] :
    let A := Γ(X, U)
    let a := branchLocalRatio (s ∘ π) v
    let P := CubicRootAlgebra a
    ∃ e : ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of P),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A P)) =
        (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom ∧
      ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄K], ∃ b₁ : Module.Basis (Fin 3) P Ω[P⁄K],
        Ideal.span ({(LinearMap.toMatrix (b₀.baseChange P) b₁
          (KaehlerDifferential.mapBaseChange K A P)).det} : Set P) =
          ∏ j ∈ B, Ideal.span ({cubicRoot a j} : Set P) ^ 2 := by
  obtain ⟨e, he⟩ := branchNormalization_hasMixedChart K X L U hU s χ π v hv r B hr hUnit h3
  exact ⟨e, he, mixedChartCotangent_determinantIdeal K Γ(X, U)
    (branchLocalRatio (s ∘ π) v) r B hr hUnit h3⟩


/-- The cube of the local cotangent determinant ideal equals the square
of the product of the pullback branch ideals. -/
theorem mixedChartCotangent_cubed_determinantIdeal (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] :
    let P := CubicRootAlgebra a
    ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄k], ∃ b₁ : Module.Basis (Fin 3) P Ω[P⁄k],
      Ideal.span ({(LinearMap.toMatrix (b₀.baseChange P) b₁
        (KaehlerDifferential.mapBaseChange k A P)).det} : Set P) ^ 3 =
        ∏ j ∈ B, Ideal.span ({algebraMap A P (r j)} : Set P) ^ 2 := by
  let P := CubicRootAlgebra a
  obtain ⟨b₀, b₁, h⟩ := mixedChartCotangent_determinantIdeal k A a r B hr hUnit h3
  refine ⟨b₀, b₁, ?_⟩
  rw [h, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j hj
  let I : Ideal P := Ideal.span {cubicRoot a j}
  change (I ^ 2) ^ 3 = Ideal.span ({algebraMap A P (r j)} : Set P) ^ 2
  calc
    (I ^ 2) ^ 3 = (I ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
    _ = Ideal.span ({(cubicRoot a j) ^ 3} : Set P) ^ 2 := by
      simp only [I, Ideal.span_singleton_pow, pow_mul]
    _ = _ := by rw [cubicRoot_cube, hr j hj]

end

end Uniruledness.AbelianCover
