import Uniruledness.AbelianCover.BranchScrollRingRecovery
import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.DiagonalFermatAffineChart
import Uniruledness.AbelianCover.GenericBranchScrollFiberCoordinates

/-!
# From the affine diagonal cubic to the generic normalization chart
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private abbrev P := MvPolynomial (Fin 2) K

private abbrev localizedSection (a : Fin 4 → K × K) := branchScrollLocalizedSection a

private abbrev C (a : Fin 4 → K × K) := DiagonalCubicAffineChart (branchScrollDiagonalCoefficients a)

private def radicalCoordinate (a : Fin 4 → K × K) (i : Fin 3) : C a :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

private def radicalCubes (a : Fin 4 → K × K) (i : Fin 4) : C a :=
  (Fin.lastCases 1 (radicalCoordinate a) i) ^ 3

private theorem lastBranchIndex : Fin.last 3 = (3 : Fin 4) := rfl

private theorem radicalCubes_relation (a : Fin 4 → K × K) :
    ∑ i, branchScrollDiagonalCoefficients (branchScrollMapCoefficients (algebraMap K (C a)) a) i *
      radicalCubes a i = 0 := by
  let c := branchScrollDiagonalCoefficients a
  let e : MvPolynomial (Fin 3) K →ₐ[K] C a := Ideal.Quotient.mkₐ K _
  let q := e.toRingHom
  have h : q (diagonalCubicAffineEquation c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hConst (z : K) : q (MvPolynomial.C z) = algebraMap K (C a) z := e.commutes z
  have hRoot (i : Fin 3) : q (MvPolynomial.X i) = radicalCoordinate a i := rfl
  let p (i : Fin 3) := MvPolynomial.C (c i.castSucc) * MvPolynomial.X i ^ 3
  let v (i : Fin 3) := algebraMap K (C a) (c i.castSucc) * radicalCoordinate a i ^ 3
  have hTerm (i : Fin 3) : q (p i) = v i :=
    (map_mul q _ _).trans (congrArg₂ (· * ·) (hConst _) ((map_pow q _ _).trans
      (congrArg (fun x : C a => x ^ 3) (hRoot i))))
  have hEval : q (diagonalCubicAffineEquation c) =
      (∑ i, v i) + algebraMap K (C a) (c 3) := by
    calc
      _ = q (∑ i, p i) + q (MvPolynomial.C (c 3)) := map_add q _ _
      _ = _ := congrArg₂ (· + ·)
        ((map_sum q p Finset.univ).trans (Finset.sum_congr rfl (fun i _ => hTerm i))) (hConst _)
  calc
    _ = (∑ i, v i) + algebraMap K (C a) (c 3) := by
      have hLast : radicalCubes a (Fin.last 3) = 1 := by
        simp only [radicalCubes, Fin.lastCases_last, one_pow]
      rw [Fin.sum_univ_castSucc, hLast, mul_one]
      simp only [radicalCubes, Fin.lastCases_castSucc, branchScrollDiagonalCoefficients_map,
        lastBranchIndex, c, v]
    _ = q (diagonalCubicAffineEquation c) := hEval.symm
    _ = 0 := h

private def constantDeterminant (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    Kˣ :=
  Units.mk0 (branchScrollMinor a 0 1 2) hD

private def recoveredPoint (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    C a × C a × C a :=
  branchScrollRecoverWithUnit (branchScrollMapCoefficients (algebraMap K (C a)) a) (radicalCubes a)
    (Units.map (algebraMap K (C a)).toMonoidHom (constantDeterminant a hD))

/-- The recovered coordinate inverted to obtain the original affine scroll chart. -/
def diagonalCubicRecoveredX (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) : C a :=
  (recoveredPoint a hD).2.1

/-- The part of the affine diagonal chart in the original scroll chart. -/
abbrev DiagonalCubicBranchOpen (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :=
  Localization.Away (diagonalCubicRecoveredX a hD)

private def recoveredCoordinateUnit (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    (DiagonalCubicBranchOpen a hD)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := DiagonalCubicBranchOpen a hD)
    (diagonalCubicRecoveredX a hD)).unit

private theorem recoveredCoordinateUnit_val (a : Fin 4 → K × K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    (recoveredCoordinateUnit a hD : DiagonalCubicBranchOpen a hD) =
      algebraMap (C a) (DiagonalCubicBranchOpen a hD) (recoveredPoint a hD).2.1 :=
  (IsLocalization.Away.algebraMap_isUnit (S := DiagonalCubicBranchOpen a hD)
    (diagonalCubicRecoveredX a hD)).unit_spec

/-- Evaluation of the original affine scroll coordinates on the diagonal chart. -/
def diagonalCubicRecoveredBaseEvaluation (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    P (K := K) →ₐ[K] DiagonalCubicBranchOpen a hD :=
  let t := recoveredPoint a hD
  let j := algebraMap (C a) (DiagonalCubicBranchOpen a hD)
  let w : DiagonalCubicBranchOpen a hD := ↑((recoveredCoordinateUnit a hD)⁻¹)
  MvPolynomial.aeval ![j t.2.2 * w, j t.1 * w]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private def diagonalCubicBranchChartHomWithCoordinates (a : Fin 4 → K × K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    { f : BranchScrollFiberCubicChart a →+* DiagonalCubicBranchOpen a hD //
      (∀ i, f (branchQuotientRoot (localizedSection a) i) =
        algebraMap (C a) (DiagonalCubicBranchOpen a hD) (radicalCoordinate a i)) ∧
      ∀ p : P (K := K), f (algebraMap (P (K := K)) (BranchScrollFiberCubicChart a) p) =
        diagonalCubicRecoveredBaseEvaluation a hD p } := by
  let W := DiagonalCubicBranchOpen a hD
  let D := BranchScrollFiberBaseOpen a
  let j : C a →+* W := algebraMap (C a) W
  let k : K →+* W := algebraMap K W
  let b := branchScrollMapCoefficients k a
  let u := Units.map k.toMonoidHom (constantDeterminant a hD)
  let r (i : Fin 3) := j (radicalCoordinate a i)
  let v : Fin 4 → W := fun i => (Fin.lastCases 1 r i) ^ 3
  let t := recoveredPoint a hD
  let x : Wˣ := recoveredCoordinateUnit a hD
  have hx : (x : W) = j t.2.1 := recoveredCoordinateUnit_val a hD
  have hk : j.comp (algebraMap K (C a)) = k := (IsScalarTower.algebraMap_eq K (C a) W).symm
  have hv : j ∘ radicalCubes a = v := by
    funext i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp only [v, radicalCubes, Function.comp_apply, Fin.lastCases_last, one_pow, map_one]
    · simp [v, radicalCubes, r, Function.comp_apply]
  have hu : branchScrollMinor b 0 1 2 = (u : W) := by
    rw [branchScrollMinor_map_coefficients]
    rfl
  have hC : ∑ i, branchScrollDiagonalCoefficients b i * v i = 0 := by
    have h := congrArg j (radicalCubes_relation a)
    rw [map_zero, map_sum] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, branchScrollDiagonalCoefficients_map, branchScrollDiagonalCoefficients_map,
      ← RingHom.comp_apply, hk, ← hv]
    rfl
  have hRecover : branchScrollRecoverWithUnit b v u = (j t.1, j t.2.1, j t.2.2) := by
    have hb : branchScrollMapCoefficients j (branchScrollMapCoefficients (algebraMap K (C a)) a) = b := by
      funext i
      exact Prod.ext (DFunLike.congr_fun hk (a i).1) (DFunLike.congr_fun hk (a i).2)
    have hU : Units.map j.toMonoidHom
        (Units.map (algebraMap K (C a)).toMonoidHom (constantDeterminant a hD)) = u := by
      apply Units.ext
      exact DFunLike.congr_fun hk (constantDeterminant a hD : K)
    have h := branchScrollRecoverWithUnit_map j
      (branchScrollMapCoefficients (algebraMap K (C a)) a) (radicalCubes a)
      (Units.map (algebraMap K (C a)).toMonoidHom (constantDeterminant a hD))
    rw [hv, hb, hU] at h
    exact h
  have hX : (branchScrollRecoverWithUnit b v u).2.1 = (x : W) := by
    rw [hRecover, hx]
  let w : W := ↑(x⁻¹)
  let g : P (K := K) →ₐ[K] W := diagonalCubicRecoveredBaseEvaluation a hD
  have hg (i : Fin 4) : g (branchScrollFiberPolynomial a i) =
      branchScrollValue b (j t.1 * w) 1 (j t.2.2 * w) i := by
    change g.toRingHom
      (MvPolynomial.X 1 + 1 * MvPolynomial.C (a i).1 + MvPolynomial.X 0 * MvPolynomial.C (a i).2) = _
    have h₀ : g.toRingHom (MvPolynomial.X 0) = j t.2.2 * w :=
      (MvPolynomial.aeval_X _ _).trans rfl
    have h₁ : g.toRingHom (MvPolynomial.X 1) = j t.1 * w :=
      (MvPolynomial.aeval_X _ _).trans rfl
    have hCoeff (z : K) : g.toRingHom (MvPolynomial.C z) = k z := MvPolynomial.aeval_C _ _
    rw [one_mul, map_add, map_add, map_mul, h₀, h₁, hCoeff, hCoeff]
    simp only [branchScrollValue, b, branchScrollMapCoefficients, one_mul]
  have hEq := branchScroll_radicals_of_diagonalCubic_overRing b r u hu hC x hX
  change branchScrollValue b ((branchScrollRecoverWithUnit b v u).1 * w) 1
    ((branchScrollRecoverWithUnit b v u).2.2 * w) 3 = w ∧ _ at hEq
  rw [hRecover] at hEq
  change branchScrollValue b (j t.1 * w) 1 (j t.2.2 * w) 3 = w ∧
    (∀ i : Fin 3, r i ^ 3 * branchScrollValue b (j t.1 * w) 1 (j t.2.2 * w) 3 =
      branchScrollValue b (j t.1 * w) 1 (j t.2.2 * w) i.castSucc) at hEq
  have hUnit : IsUnit (g (branchScrollFiberPolynomial a 3)) := by
    rw [hg, hEq.1]
    exact (x⁻¹).isUnit
  let d : D →+* W := IsLocalization.Away.lift (g := g.toRingHom) (branchScrollFiberPolynomial a 3) hUnit
  have hD' (i : Fin 4) : d (localizedSection a i) = g (branchScrollFiberPolynomial a i) :=
    IsLocalization.Away.lift_eq (branchScrollFiberPolynomial a 3) hUnit _
  let e := MvPolynomial.eval₂Hom d r
  have hIdeal : Ideal.span (Set.range (branchCubicRelation (localizedSection a))) ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    change e (MvPolynomial.X i ^ 3 * MvPolynomial.C (localizedSection a 3) -
      MvPolynomial.C (localizedSection a i.castSucc)) = 0
    rw [map_sub, map_mul, map_pow]
    have hroot : e (MvPolynomial.X i) = r i := MvPolynomial.eval₂Hom_X' _ _ _
    have hconst (l : Fin 4) : e (MvPolynomial.C (localizedSection a l)) =
        branchScrollValue b (j t.1 * w) 1 (j t.2.2 * w) l :=
      (MvPolynomial.eval₂Hom_C d r _).trans ((hD' l).trans (hg l))
    rw [hroot, hconst, hconst]
    exact sub_eq_zero.mpr (hEq.2 i)
  let f : BranchScrollFiberCubicChart a →+* W :=
    Ideal.Quotient.lift _ e (fun p hp => RingHom.mem_ker.mp (hIdeal hp))
  refine ⟨f, fun i => ?_, fun p => ?_⟩
  · change e (MvPolynomial.X i) = r i
    exact MvPolynomial.eval₂Hom_X' _ _ _
  · change f (algebraMap (P (K := K)) (BranchScrollFiberCubicChart a) p) = g p
    rw [IsScalarTower.algebraMap_apply (P (K := K)) D (BranchScrollFiberCubicChart a)]
    change e (MvPolynomial.C (algebraMap (P (K := K)) D p)) = g p
    rw [MvPolynomial.eval₂Hom_C]
    exact IsLocalization.Away.lift_eq (branchScrollFiberPolynomial a 3) hUnit p

/-- The recovered scroll coordinates and affine radicals define a
morphism from the diagonal open to the normalized branch chart. -/
def diagonalCubicBranchChartHom (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    BranchScrollFiberCubicChart a →+* DiagonalCubicBranchOpen a hD :=
  (diagonalCubicBranchChartHomWithCoordinates a hD).val

private def branchChartDenominator (a : Fin 4 → K × K) : (BranchScrollFiberCubicChart a)ˣ :=
  Units.map (algebraMap (BranchScrollFiberBaseOpen a) (BranchScrollFiberCubicChart a)).toMonoidHom
    (IsLocalization.Away.algebraMap_isUnit (S := BranchScrollFiberBaseOpen a)
      (branchScrollFiberPolynomial a 3)).unit

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
private def branchChartDiagonalCubicHomWithCoordinates (a : Fin 4 → K × K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    { f : DiagonalCubicBranchOpen a hD →+* BranchScrollFiberCubicChart a //
      (∀ i, f (algebraMap (C a) (DiagonalCubicBranchOpen a hD) (radicalCoordinate a i)) =
        branchQuotientRoot (localizedSection a) i) ∧
      (∀ z : K, f (algebraMap K (DiagonalCubicBranchOpen a hD) z) =
        algebraMap K (BranchScrollFiberCubicChart a) z) ∧
      let D := branchChartDenominator a
      let t := recoveredPoint a hD
      let e := algebraMap (C a) (DiagonalCubicBranchOpen a hD)
      (f (e t.1), f (e t.2.1), f (e t.2.2)) =
        (algebraMap (P (K := K)) (BranchScrollFiberCubicChart a) (MvPolynomial.X 1) * ↑(D⁻¹),
          ↑(D⁻¹), algebraMap (P (K := K)) (BranchScrollFiberCubicChart a) (MvPolynomial.X 0) * ↑(D⁻¹)) } := by
  let D := BranchScrollFiberBaseOpen a
  let B := BranchScrollFiberCubicChart a
  let k : K →+* B := algebraMap K B
  let b := branchScrollMapCoefficients k a
  let δ := Units.map k.toMonoidHom (constantDeterminant a hD)
  let y : B := algebraMap (P (K := K)) B (MvPolynomial.X 0)
  let u : B := algebraMap (P (K := K)) B (MvPolynomial.X 1)
  let S : Bˣ := branchChartDenominator a
  let r := branchQuotientRoot (localizedSection a)
  let v : Fin 4 → B := fun i => (Fin.lastCases 1 r i) ^ 3
  have hDelta : branchScrollMinor b 0 1 2 = (δ : B) := by
    rw [branchScrollMinor_map_coefficients]
    rfl
  have hBase (i : Fin 4) : algebraMap D B (localizedSection a i) = branchScrollValue b u 1 y i := by
    change algebraMap D B (algebraMap (P (K := K)) D (branchScrollFiberPolynomial a i)) = _
    rw [← IsScalarTower.algebraMap_apply (P (K := K)) D B]
    simp only [branchScrollFiberPolynomial, branchScrollValue, branchScrollMapCoefficients, b, k, u, y,
      Algebra.algebraMap_self_apply, one_mul, map_add, map_mul,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (P (K := K)) B]
  have hS : branchScrollValue b u 1 y 3 = (S : B) := by
    rw [← hBase]
    change algebraMap D B (algebraMap (P (K := K)) D (branchScrollFiberPolynomial a 3)) =
      algebraMap D B (↑(IsLocalization.Away.algebraMap_isUnit (S := D)
        (branchScrollFiberPolynomial a 3)).unit : D)
    exact congrArg (algebraMap D B) (IsLocalization.Away.algebraMap_isUnit (S := D)
      (branchScrollFiberPolynomial a 3)).unit_spec.symm
  have hCube (i : Fin 3) : r i ^ 3 * (S : B) = branchScrollValue b u 1 y i.castSucc := by
    rw [← hS, ← hBase, ← hBase]
    exact branchQuotientRoot_cube_mul (localizedSection a) i
  have h := branchScroll_diagonalCubic_of_radicals_overRing b r δ hDelta y u S hS hCube
  change (∑ i, branchScrollDiagonalCoefficients b i * v i = 0) ∧
    branchScrollRecoverWithUnit b v δ = (u * (↑(S⁻¹) : B), ↑(S⁻¹), y * (↑(S⁻¹) : B)) at h
  let e₀ := MvPolynomial.eval₂Hom k r
  have hEquation : e₀ (diagonalCubicAffineEquation (branchScrollDiagonalCoefficients a)) = 0 := by
    have h' := h.1
    rw [Fin.sum_univ_castSucc] at h'
    have hLast : v (Fin.last 3) = 1 := by
      simp only [v, Fin.lastCases_last, one_pow]
    rw [hLast, mul_one] at h'
    have hCoeff (i : Fin 4) : branchScrollDiagonalCoefficients b i =
        k (branchScrollDiagonalCoefficients a i) := branchScrollDiagonalCoefficients_map k a i
    simpa only [v, Fin.lastCases_castSucc, Fin.lastCases_last, one_pow, mul_one, e₀,
      diagonalCubicAffineEquation, map_add, map_mul, map_sum, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', hCoeff, lastBranchIndex] using h'
  have hIdeal : Ideal.span {diagonalCubicAffineEquation (branchScrollDiagonalCoefficients a)} ≤ RingHom.ker e₀ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr hEquation
  let e : C a →+* B := Ideal.Quotient.lift _ e₀ (fun p hp => RingHom.mem_ker.mp (hIdeal hp))
  have he (i : Fin 3) : e (radicalCoordinate a i) = r i := MvPolynomial.eval₂Hom_X' _ _ _
  have hk : e.comp (algebraMap K (C a)) = k := by
    apply RingHom.ext
    intro z
    change e₀ (MvPolynomial.C z) = k z
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hv : e ∘ radicalCubes a = v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [radicalCubes, v, Function.comp_apply, Fin.lastCases_last, one_pow, map_one]
    · simp [radicalCubes, v, Function.comp_apply, he]
  have hb : branchScrollMapCoefficients e (branchScrollMapCoefficients (algebraMap K (C a)) a) = b := by
    funext i
    exact Prod.ext (DFunLike.congr_fun hk (a i).1) (DFunLike.congr_fun hk (a i).2)
  have hDmap : Units.map e.toMonoidHom
      (Units.map (algebraMap K (C a)).toMonoidHom (constantDeterminant a hD)) = δ := by
    apply Units.ext
    exact DFunLike.congr_fun hk (constantDeterminant a hD : K)
  have hRec := branchScrollRecoverWithUnit_map e
    (branchScrollMapCoefficients (algebraMap K (C a)) a) (radicalCubes a)
    (Units.map (algebraMap K (C a)).toMonoidHom (constantDeterminant a hD))
  rw [hb, hv, hDmap] at hRec
  have hX : e (recoveredPoint a hD).2.1 = (↑(S⁻¹) : B) := by
    have hX := congrArg (fun z : B × B × B => z.2.1) hRec
    exact hX.symm.trans (congrArg (fun z : B × B × B => z.2.1) h.2)
  have hUnit : IsUnit (e (recoveredPoint a hD).2.1) := hX.symm ▸ (S⁻¹).isUnit
  let f : DiagonalCubicBranchOpen a hD →+* B :=
    IsLocalization.Away.lift (g := e) (diagonalCubicRecoveredX a hD) hUnit
  have hF (z : C a) : f (algebraMap (C a) (DiagonalCubicBranchOpen a hD) z) = e z :=
    IsLocalization.Away.lift_eq (diagonalCubicRecoveredX a hD) hUnit z
  refine ⟨f, fun i => (hF _).trans (he i), fun z => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply K (C a) (DiagonalCubicBranchOpen a hD), hF]
    exact DFunLike.congr_fun hk z
  · dsimp only
    rw [hF, hF, hF]
    exact hRec.symm.trans h.2

/-- The normalized branch roots define the chart map back to the
diagonal surface open. -/
def branchChartDiagonalCubicHom (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    DiagonalCubicBranchOpen a hD →+* BranchScrollFiberCubicChart a :=
  (branchChartDiagonalCubicHomWithCoordinates a hD).val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized branch chart and the corresponding open of the
diagonal cubic are isomorphic, with inverse maps given by Cramer's rule. -/
def diagonalCubicBranchChartRingEquiv (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    BranchScrollFiberCubicChart a ≃+* DiagonalCubicBranchOpen a hD := by
  let B := BranchScrollFiberCubicChart a
  let W := DiagonalCubicBranchOpen a hD
  let D := BranchScrollFiberBaseOpen a
  let j : C a →+* W := algebraMap (C a) W
  let α := diagonalCubicBranchChartHomWithCoordinates a hD
  let β := branchChartDiagonalCubicHomWithCoordinates a hD
  let r := branchQuotientRoot (localizedSection a)
  let t := recoveredPoint a hD
  let x := recoveredCoordinateUnit a hD
  let S := branchChartDenominator a
  have hx : (x : W) = j t.2.1 := recoveredCoordinateUnit_val a hD
  have hT := β.property.2.2
  have hU : β.val (j t.1) = algebraMap (P (K := K)) B (MvPolynomial.X 1) * (↑(S⁻¹) : B) :=
    congrArg (fun p : B × B × B => p.1) hT
  have hY : β.val (j t.2.2) = algebraMap (P (K := K)) B (MvPolynomial.X 0) * (↑(S⁻¹) : B) :=
    congrArg (fun p : B × B × B => p.2.2) hT
  have hX : β.val (j t.2.1) = (↑(S⁻¹) : B) := congrArg (fun p : B × B × B => p.2.1) hT
  have hUnitMap : Units.map β.val.toMonoidHom x = S⁻¹ := by
    apply Units.ext
    change β.val (x : W) = ↑(S⁻¹)
    rw [hx]
    exact hX
  have hInv : β.val (↑(x⁻¹) : W) = S := by
    have h := congrArg (fun z : Bˣ => ((z⁻¹ : Bˣ) : B)) hUnitMap
    change β.val (↑(x⁻¹) : W) = (↑((S⁻¹)⁻¹) : B) at h
    simpa only [inv_inv] using h
  have hOne : (↑(S⁻¹) : B) * ↑S = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGround (z : K) : α.val (algebraMap K B z) = algebraMap K W z := by
    rw [IsScalarTower.algebraMap_apply K (P (K := K)) B, α.property.2]
    change diagonalCubicRecoveredBaseEvaluation a hD (MvPolynomial.C z) = _
    exact MvPolynomial.aeval_C _ _
  have hCompW : α.val.comp β.val = RingHom.id W := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (diagonalCubicRecoveredX a hD))
    let q : MvPolynomial (Fin 3) K →+* C a := Ideal.Quotient.mk _
    let F := (α.val.comp β.val).comp j
    have hComp : F.comp q = j.comp q := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change α.val (β.val (j (algebraMap K (C a) z))) = j (algebraMap K (C a) z)
        rw [← IsScalarTower.algebraMap_apply K (C a) W, β.property.2.1, hGround]
      · intro i
        change α.val (β.val (j (radicalCoordinate a i))) = j (radicalCoordinate a i)
        rw [β.property.1, α.property.1]
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hComp p
  have hP : β.val.comp (diagonalCubicRecoveredBaseEvaluation a hD).toRingHom =
      algebraMap (P (K := K)) B := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change β.val (diagonalCubicRecoveredBaseEvaluation a hD (MvPolynomial.C z)) = _
      rw [diagonalCubicRecoveredBaseEvaluation, MvPolynomial.aeval_C, β.property.2.1]
      rw [IsScalarTower.algebraMap_apply K (P (K := K)) B]
      rfl
    · intro i
      fin_cases i
      · change β.val (diagonalCubicRecoveredBaseEvaluation a hD (MvPolynomial.X 0)) = _
        rw [diagonalCubicRecoveredBaseEvaluation, MvPolynomial.aeval_X]
        change β.val (j t.2.2 * (↑(x⁻¹) : W)) = _
        rw [map_mul, hY, hInv, mul_assoc, hOne, mul_one]
        rfl
      · change β.val (diagonalCubicRecoveredBaseEvaluation a hD (MvPolynomial.X 1)) = _
        rw [diagonalCubicRecoveredBaseEvaluation, MvPolynomial.aeval_X]
        change β.val (j t.1 * (↑(x⁻¹) : W)) = _
        rw [map_mul, hU, hInv, mul_assoc, hOne, mul_one]
        rfl
  have hCompD : (β.val.comp α.val).comp (algebraMap D B) = algebraMap D B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (branchScrollFiberPolynomial a 3))
    apply RingHom.ext
    intro z
    change β.val (α.val (algebraMap D B (algebraMap (P (K := K)) D z))) =
      algebraMap D B (algebraMap (P (K := K)) D z)
    rw [← IsScalarTower.algebraMap_apply (P (K := K)) D B, α.property.2]
    exact DFunLike.congr_fun hP z
  have hCompB : β.val.comp α.val = RingHom.id B := by
    let q : MvPolynomial (Fin 3) D →+* B := Ideal.Quotient.mk _
    have hComp : (β.val.comp α.val).comp q = q := by
      apply MvPolynomial.ringHom_ext
      · intro z
        exact DFunLike.congr_fun hCompD z
      · intro i
        change β.val (α.val (r i)) = r i
        rw [α.property.1, β.property.1]
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hComp p
  exact {
    __ := α.val
    invFun := β.val
    left_inv := DFunLike.congr_fun hCompB
    right_inv := DFunLike.congr_fun hCompW }

/-- The diagonal chart isomorphism preserves the coefficient field. -/
def diagonalCubicBranchChartAlgEquiv (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    BranchScrollFiberCubicChart a ≃ₐ[K] DiagonalCubicBranchOpen a hD where
  __ := diagonalCubicBranchChartRingEquiv a hD
  commutes' z := by
    change (diagonalCubicBranchChartHomWithCoordinates a hD).val (algebraMap K _ z) = _
    rw [IsScalarTower.algebraMap_apply K (P (K := K)),
      (diagonalCubicBranchChartHomWithCoordinates a hD).property.2]
    exact (diagonalCubicRecoveredBaseEvaluation a hD).commutes z

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A diagonal cubic point with both required denominators nonzero
certifies that the recovered coordinate is nonzero in the affine ring. -/
theorem diagonalCubicRecoveredX_ne_zero_of_point (a : Fin 4 → K × K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0) (w : Fin 4 → K)
    (hC : ∑ i, branchScrollDiagonalCoefficients a i * w i ^ 3 = 0)
    (h₃ : w 3 ≠ 0) (hX : branchScrollRecoverX a (fun i => w i ^ 3) ≠ 0) :
    diagonalCubicRecoveredX a hD ≠ 0 := by
  let c := branchScrollDiagonalCoefficients a
  let r (i : Fin 3) := w i.castSucc / w 3
  let d := constantDeterminant a hD
  have hC' : ∑ i, c i * (w i / w 3) ^ 3 = 0 := by
    simp only [div_eq_mul_inv, mul_pow, ← mul_assoc, ← Finset.sum_mul, c, hC, zero_mul]
  have hr : (∑ i : Fin 3, c i.castSucc * r i ^ 3) + c 3 = 0 := by
    rw [Fin.sum_univ_castSucc] at hC'
    simpa only [r, lastBranchIndex, div_self h₃, one_pow, mul_one] using hC'
  let e := diagonalCubicAffineChartEvaluation c r hr
  let f := e.toRingHom
  have hv : f ∘ radicalCubes a = (fun i => (w 3 ^ 3)⁻¹ * w i ^ 3) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change f ((Fin.lastCases 1 (radicalCoordinate a) (Fin.last 3)) ^ 3) =
        (w 3 ^ 3)⁻¹ * w 3 ^ 3
      rw [Fin.lastCases_last, one_pow, map_one, inv_mul_cancel₀ (pow_ne_zero 3 h₃)]
    · simp only [Function.comp_apply, radicalCubes, Fin.lastCases_castSucc, map_pow]
      change (e (Ideal.Quotient.mk _ (MvPolynomial.X j))) ^ 3 = (w 3 ^ 3)⁻¹ * w j.castSucc ^ 3
      rw [diagonalCubicAffineChartEvaluation_coordinate, show r j = w j.castSucc / w 3 from rfl,
        div_pow, div_eq_mul_inv, mul_comm]
  have ha : branchScrollMapCoefficients f (branchScrollMapCoefficients (algebraMap K (C a)) a) = a := by
    funext i
    apply Prod.ext
    · change e (algebraMap K (C a) (a i).1) = (a i).1
      exact e.commutes (a i).1
    · change e (algebraMap K (C a) (a i).2) = (a i).2
      exact e.commutes (a i).2
  have hu : Units.map f.toMonoidHom
      (Units.map (algebraMap K (C a)).toMonoidHom d) = d := by
    apply Units.ext
    change e (algebraMap K (C a) (d : K)) = (d : K)
    exact e.commutes (d : K)
  have h := branchScrollRecoverWithUnit_map f
    (branchScrollMapCoefficients (algebraMap K (C a)) a) (radicalCubes a)
    (Units.map (algebraMap K (C a)).toMonoidHom d)
  rw [ha, hv, hu] at h
  have hX' := congrArg (fun p : K × K × K => p.2.1) h
  change (branchScrollRecoverWithUnit a (fun i => (w 3 ^ 3)⁻¹ * w i ^ 3) (Units.mk0 _ hD)).2.1 =
    f (diagonalCubicRecoveredX a hD) at hX'
  rw [branchScrollRecoverWithUnit_x_eq, branchScrollRecoverX_smul] at hX'
  intro hz
  rw [hz, map_zero] at hX'
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero 3 h₃)) hX hX'

end

end Uniruledness.AbelianCover
