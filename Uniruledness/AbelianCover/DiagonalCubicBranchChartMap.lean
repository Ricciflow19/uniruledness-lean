import Uniruledness.AbelianCover.BranchScrollRingRecovery
import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.DiagonalFermatAffineChart

/-!
# From the affine diagonal cubic to the generic normalization chart
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private abbrev P := MvPolynomial (Fin 2) K

/-- The four branch polynomials on the affine chart of the scroll fiber. -/
def branchScrollFiberPolynomial (a : Fin 4 → K × K) (i : Fin 4) : P (K := K) :=
  branchScrollValue (branchScrollMapCoefficients MvPolynomial.C a)
    (MvPolynomial.X 1) 1 (MvPolynomial.X 0) i

abbrev BranchScrollFiberBaseOpen (a : Fin 4 → K × K) :=
  Localization.Away (branchScrollFiberPolynomial a 3)

private def localizedSection (a : Fin 4 → K × K) (i : Fin 4) : BranchScrollFiberBaseOpen a :=
  algebraMap (P (K := K)) (BranchScrollFiberBaseOpen a) (branchScrollFiberPolynomial a i)

abbrev BranchScrollFiberCubicChart (a : Fin 4 → K × K) :=
  BranchCubicQuotient (localizedSection a)

private abbrev C (a : Fin 4 → K × K) := DiagonalCubicAffineChart (branchScrollDiagonalCoefficients a)

private def radicalCoordinate (a : Fin 4 → K × K) (i : Fin 3) : C a :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

private def radicalCubes (a : Fin 4 → K × K) (i : Fin 4) : C a :=
  (Fin.lastCases 1 (radicalCoordinate a) i) ^ 3

private theorem radicalCubes_relation (a : Fin 4 → K × K) :
    ∑ i, branchScrollDiagonalCoefficients (branchScrollMapCoefficients (algebraMap K (C a)) a) i *
      radicalCubes a i = 0 := by
  let c := branchScrollDiagonalCoefficients a
  let q : MvPolynomial (Fin 3) K →ₐ[K] C a := Ideal.Quotient.mkₐ K _
  have h : q (diagonalCubicAffineEquation c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  calc
    _ = q (diagonalCubicAffineEquation c) := by
      rw [Fin.sum_univ_castSucc, diagonalCubicAffineEquation, map_add, map_sum]
      simp only [radicalCubes, Fin.lastCases_last, Fin.lastCases_castSucc, one_pow, mul_one, map_mul,
        map_pow, branchScrollDiagonalCoefficients_map, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        c, radicalCoordinate, q]
    _ = 0 := h

private def constantDeterminant (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    Kˣ :=
  Units.mk0 (branchScrollMinor a 0 1 2) hD

private def recoveredPoint (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    C a × C a × C a :=
  branchScrollRecoverWithUnit (branchScrollMapCoefficients (algebraMap K (C a)) a) (radicalCubes a)
    (Units.map (algebraMap K (C a)).toMonoidHom (constantDeterminant a hD))

/-- The part of the affine diagonal chart in the original scroll chart. -/
abbrev DiagonalCubicBranchOpen (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :=
  Localization.Away (recoveredPoint a hD).2.1

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The recovered scroll coordinates and the three affine diagonal
coordinates define a morphism to the normalized branch cubic chart. -/
def diagonalCubicBranchChartHom (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    BranchScrollFiberCubicChart a →+* DiagonalCubicBranchOpen a hD := by
  let W := DiagonalCubicBranchOpen a hD
  let D := BranchScrollFiberBaseOpen a
  let j : C a →+* W := algebraMap (C a) W
  let k : K →+* W := algebraMap K W
  let b := branchScrollMapCoefficients k a
  let u := Units.map k.toMonoidHom (constantDeterminant a hD)
  let r (i : Fin 3) := j (radicalCoordinate a i)
  let v : Fin 4 → W := fun i => (Fin.lastCases 1 r i) ^ 3
  let t := recoveredPoint a hD
  let x : Wˣ := (IsLocalization.Away.algebraMap_isUnit t.2.1).unit
  have hx : (x : W) = j t.2.1 := IsUnit.unit_spec _
  have hk : j.comp (algebraMap K (C a)) = k := (IsScalarTower.algebraMap_eq K (C a) W).symm
  have hv : j ∘ radicalCubes a = v := by
    funext i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [v, radicalCubes, Function.comp_apply]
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
  let g : P (K := K) →ₐ[K] W := MvPolynomial.aeval ![j t.2.2 * w, j t.1 * w]
  have hg (i : Fin 4) : g (branchScrollFiberPolynomial a i) =
      branchScrollValue b (j t.1 * w) 1 (j t.2.2 * w) i := by
    simp [g, branchScrollFiberPolynomial, branchScrollValue, branchScrollMapCoefficients, b, k]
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
  refine Ideal.Quotient.lift _ e (fun p hp => ?_)
  have hIdeal : Ideal.span (Set.range (branchCubicRelation (localizedSection a))) ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp only [e, branchCubicRelation, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, hD', hg]
    exact sub_eq_zero.mpr (hEq.2 i)
  exact RingHom.mem_ker.mp (hIdeal hp)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The three normalized branch roots give the inverse chart map
back to the affine diagonal surface with its recovered coordinate invertible. -/
def branchChartDiagonalCubicHom (a : Fin 4 → K × K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    DiagonalCubicBranchOpen a hD →+* BranchScrollFiberCubicChart a := by
  let D := BranchScrollFiberBaseOpen a
  let B := BranchScrollFiberCubicChart a
  let k : K →+* B := algebraMap K B
  let b := branchScrollMapCoefficients k a
  let δ := Units.map k.toMonoidHom (constantDeterminant a hD)
  let y : B := algebraMap (P (K := K)) B (MvPolynomial.X 0)
  let u : B := algebraMap (P (K := K)) B (MvPolynomial.X 1)
  let S : Bˣ := Units.map (algebraMap D B).toMonoidHom
    (IsLocalization.Away.algebraMap_isUnit (branchScrollFiberPolynomial a 3)).unit
  let r := branchQuotientRoot (localizedSection a)
  let v : Fin 4 → B := fun i => (Fin.lastCases 1 r i) ^ 3
  have hDelta : branchScrollMinor b 0 1 2 = (δ : B) := by
    rw [branchScrollMinor_map_coefficients]
    rfl
  have hBase (i : Fin 4) : algebraMap D B (localizedSection a i) = branchScrollValue b u 1 y i := by
    change algebraMap D B (algebraMap (P (K := K)) D (branchScrollFiberPolynomial a i)) = _
    rw [← IsScalarTower.algebraMap_apply (P (K := K)) D B]
    simp [branchScrollFiberPolynomial, branchScrollValue, branchScrollMapCoefficients, b, k, u, y,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (P (K := K)) B]
  have hS : branchScrollValue b u 1 y 3 = (S : B) := by
    rw [← hBase]
    change algebraMap D B (algebraMap (P (K := K)) D (branchScrollFiberPolynomial a 3)) =
      algebraMap D B ((IsLocalization.Away.algebraMap_isUnit (branchScrollFiberPolynomial a 3)).unit : D)
    exact congrArg (algebraMap D B) (IsUnit.unit_spec _).symm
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
    simpa only [v, Fin.lastCases_castSucc, Fin.lastCases_last, one_pow, mul_one, e₀,
      diagonalCubicAffineEquation, map_add, map_mul, map_sum, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', branchScrollDiagonalCoefficients_map] using h'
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
    · simp [radicalCubes, v, Function.comp_apply]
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
  exact IsLocalization.Away.lift (g := e) _ (hX.symm ▸ (S⁻¹).isUnit)

end

end Uniruledness.AbelianCover
