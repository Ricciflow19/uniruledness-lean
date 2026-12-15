import Uniruledness.AbelianCover.CoordinateFamilyScalarLowerBound
import Uniruledness.AbelianCover.PositiveSliceCollarStretching
import Uniruledness.AbelianCover.ThinTubeSliceCoordinates

/-! Interpolating a thin tube slice with its round and tangential product. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V := I ⊕ J → ℝ
private abbrev Ang := ℝ → V (I := I) (J := J) → Matrix I I ℝ
private abbrev Mix := ℝ → V (I := I) (J := J) → Matrix I J ℝ
private abbrev Tan := ℝ → V (I := I) (J := J) → Matrix J J ℝ

private def tubeAngularProduct (a : (I → ℝ) → Matrix I I ℝ) : Ang (I := I) (J := J) :=
  fun _ z => a (firstCoordinateProjection z)

private def tubeTangentProduct (b : (J → ℝ) → Matrix J J ℝ) : Tan (I := I) (J := J) :=
  fun _ z => b (secondCoordinateProjection z)

private def tubeAngularBlend (A : Ang (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (u : ℝ) :
    Ang (I := I) (J := J) := fun r z => (1 - u) • A r z + u • tubeAngularProduct a r z

private def tubeMixedBlend (C : Mix (I := I) (J := J)) (u : ℝ) : Mix (I := I) (J := J) :=
  fun r z => (1 - u) • C r z

private def tubeTangentBlend (B : Tan (I := I) (J := J)) (b : (J → ℝ) → Matrix J J ℝ) (u : ℝ) :
    Tan (I := I) (J := J) := fun r z => (1 - u) • B r z + u • tubeTangentProduct b r z

/-- The slice interpolation goes from the original tube to the exact
product of the angular limit, at radius `r`, and the tangent metric. -/
def thinTubeStraightenedSliceMetric (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ) (u r : ℝ) :
    V (I := I) (J := J) → Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  thinTubeSliceMetric (tubeAngularBlend A a u) (tubeMixedBlend C u) (tubeTangentBlend B b u) r

private def thinTubeStraightenedNormalizedMetric (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (u : ℝ) (p : ℝ × V (I := I) (J := J)) : V (I := I) (J := J) → Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  thinTubeNormalizedSliceMetric (tubeAngularBlend A a u) (tubeMixedBlend C u) (tubeTangentBlend B b u) p

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem thinTubeStraightenedSliceMetric_zero (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ) (r : ℝ) :
    thinTubeStraightenedSliceMetric A C B a b 0 r = thinTubeSliceMetric A C B r := by
  funext z
  simp [thinTubeStraightenedSliceMetric, thinTubeSliceMetric, tubeAngularBlend, tubeMixedBlend, tubeTangentBlend]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem thinTubeStraightenedSliceMetric_one (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ) (r : ℝ) :
    thinTubeStraightenedSliceMetric A C B a b 1 r = productCoordinateMetric (fun x => r^2 • a x) b := by
  funext z
  simp [thinTubeStraightenedSliceMetric, thinTubeSliceMetric, tubeAngularBlend, tubeMixedBlend, tubeTangentBlend,
    tubeAngularProduct, tubeTangentProduct, productCoordinateMetric]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem thinTubeStraightenedNormalizedMetric_eq (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (u : ℝ) (p : ℝ × V (I := I) (J := J)) (z : V (I := I) (J := J)) :
    thinTubeStraightenedNormalizedMetric A C B a b u p z = (1 - u) • thinTubeNormalizedSliceMetric A C B p z +
      u • thinTubeNormalizedSliceMetric (tubeAngularProduct a) (fun _ _ => 0) (tubeTangentProduct b) p z := by
  ext (i | i) (j | j) <;>
    simp [thinTubeStraightenedNormalizedMetric, thinTubeNormalizedSliceMetric, tubeAngularBlend, tubeMixedBlend,
      tubeTangentBlend, smul_eq_mul] <;> ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem thinTubeStraightenedSliceMetric_eq (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (u r : ℝ) (z : V (I := I) (J := J)) :
    thinTubeStraightenedSliceMetric A C B a b u r z = (1 - u) • thinTubeSliceMetric A C B r z +
      u • thinTubeSliceMetric (tubeAngularProduct a) (fun _ _ => 0) (tubeTangentProduct b) r z := by
  ext (i | i) (j | j) <;>
    simp [thinTubeStraightenedSliceMetric, thinTubeSliceMetric, tubeAngularBlend, tubeMixedBlend,
      tubeTangentBlend, smul_eq_mul] <;> ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The straightening is the affine interpolation between the original slice
and the product of the limiting angular and tangent metrics. -/
theorem thinTubeStraightenedSliceMetric_eq_blend (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (u r : ℝ) (z : V (I := I) (J := J)) :
    thinTubeStraightenedSliceMetric A C B a b u r z = (1 - u) • thinTubeSliceMetric A C B r z +
      u • productCoordinateMetric (fun x => r ^ 2 • a x) b z := by
  rw [thinTubeStraightenedSliceMetric_eq]
  simp [thinTubeSliceMetric, tubeAngularProduct, tubeTangentProduct, productCoordinateMetric]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem thinTubeStraightenedNormalizedMetric_at_radius_zero
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (hA : ∀ z, A 0 z = a (firstCoordinateProjection z)) (hB : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (u : ℝ) (q : V (I := I) (J := J)) :
    thinTubeStraightenedNormalizedMetric A C B a b u (0, q) =
      productCoordinateMetric a (fun _ => b (secondCoordinateProjection q)) := by
  apply thinTubeNormalizedSliceMetric_zero
  · intro z
    rw [tubeAngularBlend, hA, tubeAngularProduct, ← add_smul, sub_add_cancel, one_smul]
  · intro z
    rw [tubeTangentBlend, hB, tubeTangentProduct, ← add_smul, sub_add_cancel, one_smul]

set_option maxHeartbeats 1800000 in
private theorem thinTubeStraightenedSliceMetric_regularity
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (r u : ℝ) (q : V (I := I) (J := J))
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (r, q))
    (hC : ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (r, q))
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (r, q))
    (ha : ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (hb : ∀ i j, ContDiffAt ℝ 2 (fun z => b z i j) (secondCoordinateProjection q)) (i j : I ⊕ J) :
    ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × V (I := I) (J := J)) =>
      thinTubeStraightenedSliceMetric A C B a b z.2.1 z.1 z.2.2 i j) (r, (u, q)) ∧
      ContDiffAt ℝ 2 (fun z : (ℝ × (ℝ × V (I := I) (J := J))) × V (I := I) (J := J) =>
        thinTubeStraightenedNormalizedMetric A C B a b z.1.2.1 (z.1.1, z.1.2.2) z.2 i j)
        ((r, (u, q)), thinTubeNormalizedSlicePoint q) := by
  let P (z : ℝ × (ℝ × V (I := I) (J := J))) := (z.1, z.2.2)
  let Q (z : (ℝ × (ℝ × V (I := I) (J := J))) × V (I := I) (J := J)) := (P z.1, z.2)
  have hP : ContDiffAt ℝ 2 P (r, (u, q)) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.comp (r, (u, q)) contDiffAt_snd)
  have hQ : ContDiffAt ℝ 2 Q ((r, (u, q)), thinTubeNormalizedSlicePoint q) :=
    (hP.comp ((r, (u, q)), thinTubeNormalizedSlicePoint q) contDiffAt_fst).prodMk contDiffAt_snd
  have hU : ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × V (I := I) (J := J)) => z.2.1) (r, (u, q)) :=
    contDiffAt_fst.comp (r, (u, q)) contDiffAt_snd
  have hFst : ContDiffAt ℝ 2 (Prod.fst : (ℝ × (ℝ × V (I := I) (J := J))) × V (I := I) (J := J) →
      ℝ × (ℝ × V (I := I) (J := J))) ((r, (u, q)), thinTubeNormalizedSlicePoint q) := contDiffAt_fst
  have hU' : ContDiffAt ℝ 2 (fun z : (ℝ × (ℝ × V (I := I) (J := J))) × V (I := I) (J := J) => z.1.2.1)
      ((r, (u, q)), thinTubeNormalizedSlicePoint q) := by
    simpa only [Function.comp_def] using hU.comp ((r, (u, q)), thinTubeNormalizedSlicePoint q) hFst
  have haP (k l : I) : ContDiffAt ℝ 2 (fun z => tubeAngularProduct a z.1 z.2 k l) (r, q) :=
    (ha k l).comp (r, q) ((firstCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt.comp (r, q) contDiffAt_snd)
  have hbP (k l : J) : ContDiffAt ℝ 2 (fun z => tubeTangentProduct b z.1 z.2 k l) (r, q) :=
    (hb k l).comp (r, q) ((secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt.comp (r, q) contDiffAt_snd)
  have hZero (k : I) (l : J) : ContDiffAt ℝ 2 (fun _ : ℝ × V (I := I) (J := J) => (0 : Matrix I J ℝ) k l)
      (r, q) := contDiffAt_const
  constructor
  · have hOld := thinTubeSliceMetric_contDiffAt A C B 2 (r, q) hA hC hB i j
    have hNew := thinTubeSliceMetric_contDiffAt (tubeAngularProduct a) (fun _ _ => 0) (tubeTangentProduct b)
      2 (r, q) haP hZero hbP i j
    simp only [thinTubeStraightenedSliceMetric_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiffAt_const.sub hU).mul (hOld.comp (r, (u, q)) hP)).add (hU.mul (hNew.comp (r, (u, q)) hP))
  · have hOld := thinTubeNormalizedSliceMetric_contDiffAt_anchor A C B 2 (r, q) hA hC hB i j
    have hNew := thinTubeNormalizedSliceMetric_contDiffAt_anchor (tubeAngularProduct a) (fun _ _ => 0) (tubeTangentProduct b)
      2 (r, q) haP hZero hbP i j
    simp only [thinTubeStraightenedNormalizedMetric_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hO := hOld.comp ((r, (u, q)), thinTubeNormalizedSlicePoint q) hQ
    have hN := hNew.comp ((r, (u, q)), thinTubeNormalizedSlicePoint q) hQ
    simpa only [Function.comp_def, Q, P] using ((contDiffAt_const.sub hU').mul hO).add (hU'.mul hN)

set_option maxHeartbeats 2600000 in
/-- At sufficiently small nonzero radius the entire interpolation to the
product slice has the same uniform inverse-square scalar-curvature lower bound. -/
theorem thinTubeStraightenedSliceMetric_eventually_scalarCurvature_gt
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) (β : ℝ)
    (hA₀ : ∀ z, A 0 z = a (firstCoordinateProjection z)) (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (ha : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (hb : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => b z i j) (secondCoordinateProjection q))
    (haDet : ∀ q ∈ K, IsUnit (a (firstCoordinateProjection q)).det)
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det)
    (hPos : ∀ q ∈ K, β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection q)) :
    ∀ᶠ r in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, r ≠ 0 →
      let g := thinTubeStraightenedSliceMetric A C B a b
      (∀ i j, ContDiffAt ℝ 2 (fun z => g z.1 r z.2 i j) (u, q)) ∧ IsUnit (g u r q).det ∧
        β / r^2 < coordinateScalarCurvature (g u r) (coordinateChristoffel (g u r)) q := by
  let U := Icc (0 : ℝ) 1 ×ˢ K
  let Q := thinTubeNormalizedSlicePoint (I := I) (J := J)
  let N (z : ℝ × (ℝ × V (I := I) (J := J))) := thinTubeStraightenedNormalizedMetric A C B a b z.2.1 (z.1, z.2.2)
  let p (z : ℝ × (ℝ × V (I := I) (J := J))) := (z, Q z.2.2)
  let G := thinTubeStraightenedSliceMetric A C B a b
  have hU : IsCompact U := isCompact_Icc.prod hK
  have hp : Continuous p := continuous_id.prodMk (Q.continuous.comp (continuous_snd.comp continuous_snd))
  have hQ (q : V (I := I) (J := J)) : firstCoordinateProjection (Q q) = firstCoordinateProjection q := rfl
  have hN (w : ℝ × V (I := I) (J := J)) :
      N (0, w) = productCoordinateMetric a (fun _ => b (secondCoordinateProjection w.2)) :=
    thinTubeStraightenedNormalizedMetric_at_radius_zero A C B a b hA₀ hB₀ w.1 w.2
  have hReg (w : ℝ × V (I := I) (J := J)) (hw : w ∈ U) (i j : I ⊕ J) :=
    thinTubeStraightenedSliceMetric_regularity A C B a b 0 w.1 w.2
      (hA w.2 hw.2) (hC w.2 hw.2) (hB w.2 hw.2) (ha w.2 hw.2) (hb w.2 hw.2) i j
  have hDet₀ (w : ℝ × V (I := I) (J := J)) (hw : w ∈ U) : IsUnit (N (0, w) (Q w.2)).det := by
    rw [hN, productCoordinateMetric, Matrix.det_fromBlocks_zero₂₁, hQ]
    exact (haDet w.2 hw.2).mul (hbDet w.2 hw.2)
  have hPos₀ (w : ℝ × V (I := I) (J := J)) (hw : w ∈ U) :
      β < coordinateScalarCurvature (N (0, w)) (coordinateChristoffel (N (0, w))) (Q w.2) := by
    rw [hN, coordinateScalarCurvature_product_const_of_contDiffAt, hQ]
    · exact hPos w.2 hw.2
    · simpa only [hQ] using ha w.2 hw.2
    · simpa only [hQ] using haDet w.2 hw.2
    · exact hbDet w.2 hw.2
  have hScalar := coordinateScalarCurvature_family_eventually_gt_at_compact_points N p hU β
    (fun _ _ => hp.continuousAt) (fun w hw i j => (hReg w hw i j).2) hDet₀ hPos₀
  have hRegNear : ∀ᶠ r in 𝓝 0, ∀ w ∈ U, ∀ i j,
      ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × V (I := I) (J := J)) => G z.2.1 z.1 z.2.2 i j) (r, w) := by
    apply hU.eventually_forall_of_forall_eventually
    intro w hw
    exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hReg w hw i j).1.eventually (by norm_num)
  filter_upwards [hScalar, hRegNear] with r hS hR u hu q hq hr
  obtain ⟨hNDet, hNBound⟩ := hS (u, q) ⟨hu, hq⟩
  have hRegAt (i j : I ⊕ J) : ContDiffAt ℝ 2 (fun z => G z.1 r z.2 i j) (u, q) := by
    have hEmbed : ContDiffAt ℝ 2 (fun z : ℝ × V (I := I) (J := J) => (r, z)) (u, q) :=
      contDiffAt_const.prodMk contDiffAt_id
    have h := (hR (u, q) ⟨hu, hq⟩ i j).comp (u, q) hEmbed
    simpa only [Function.comp_def] using h
  have hSlice (i j : I ⊕ J) : ContDiffAt ℝ 2 (fun z => G u r z i j) q := by
    have hEmbed : ContDiffAt ℝ 2 (fun z : V (I := I) (J := J) => (u, z)) q := contDiffAt_const.prodMk contDiffAt_id
    have h := (hRegAt i j).comp q hEmbed
    simpa only [Function.comp_def] using h
  have hDet : IsUnit (G u r q).det := thinTubeSliceMetric_isUnit_det_of_normalized
    (tubeAngularBlend A a u) (tubeMixedBlend C u) (tubeTangentBlend B b u) r q hr hNDet
  refine ⟨hRegAt, hDet, ?_⟩
  have hScale := thinTubeNormalizedSliceMetric_scalarCurvature
    (tubeAngularBlend A a u) (tubeMixedBlend C u) (tubeTangentBlend B b u) r q hr hDet hSlice
  change coordinateScalarCurvature (N (r, (u, q))) (coordinateChristoffel (N (r, (u, q)))) (Q q) =
    r^2 * coordinateScalarCurvature (G u r) (coordinateChristoffel (G u r)) q at hScale
  change β < coordinateScalarCurvature (N (r, (u, q))) (coordinateChristoffel (N (r, (u, q)))) (Q q) at hNBound
  rw [hScale] at hNBound
  exact (div_lt_iff₀ (sq_pos_of_ne_zero hr)).mpr (by simpa only [mul_comm] using hNBound)

/-- All charts in a finite thin-tube cover admit the same slow
interpolation function to the round product collar. -/
theorem thinTubeStraightening_family_eventually_exists_positiveScalarCurvature_collar {Λ : Type*} [Finite Λ]
    (A : Λ → Ang (I := I) (J := J)) (C : Λ → Mix (I := I) (J := J)) (B : Λ → Tan (I := I) (J := J))
    (a : Λ → (I → ℝ) → Matrix I I ℝ) (b : Λ → (J → ℝ) → Matrix J J ℝ)
    (K : Λ → Set (V (I := I) (J := J))) (hK : ∀ l, IsCompact (K l)) {β : ℝ} (hβ : 0 < β)
    (hA₀ : ∀ l z, A l 0 z = a l (firstCoordinateProjection z))
    (hB₀ : ∀ l z, B l 0 z = b l (secondCoordinateProjection z))
    (hASymm : ∀ l r z i j, A l r z i j = A l r z j i)
    (hBSymm : ∀ l r z i j, B l r z i j = B l r z j i)
    (haSymm : ∀ l z i j, a l z i j = a l z j i) (hbSymm : ∀ l z i j, b l z i j = b l z j i)
    (hA : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => A l z.1 z.2 i j) (0, q))
    (hC : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => C l z.1 z.2 i j) (0, q))
    (hB : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => B l z.1 z.2 i j) (0, q))
    (ha : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => a l z i j) (firstCoordinateProjection q))
    (hb : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => b l z i j) (secondCoordinateProjection q))
    (haDet : ∀ l, ∀ q ∈ K l, IsUnit (a l (firstCoordinateProjection q)).det)
    (hbDet : ∀ l, ∀ q ∈ K l, IsUnit (b l (secondCoordinateProjection q)).det)
    (hPos : ∀ l, ∀ q ∈ K l, β < coordinateScalarCurvature (a l) (coordinateChristoffel (a l)) (firstCoordinateProjection q)) :
    ∀ᶠ r in 𝓝 0, r ≠ 0 → ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ s, τ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 0 → τ s = 0) ∧ (∀ s, T ≤ s → τ s = 1) ∧
      ∀ l s q, q ∈ K l →
        let g := collarCoordinateMetric (fun t => thinTubeStraightenedSliceMetric (A l) (C l) (B l) (a l) (b l) (τ t) r)
        0 < coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s q) := by
  have hThin (l : Λ) := thinTubeStraightenedSliceMetric_eventually_scalarCurvature_gt
    (A l) (C l) (B l) (a l) (b l) (hK l) β (hA₀ l) (hB₀ l) (hA l) (hC l) (hB l)
    (ha l) (hb l) (haDet l) (hbDet l) (hPos l)
  filter_upwards [Filter.eventually_all.mpr hThin] with r hR hr
  let g (l : Λ) (u : ℝ) := thinTubeStraightenedSliceMetric (A l) (C l) (B l) (a l) (b l) u r
  have hSymm (l : Λ) (u : ℝ) (z : V (I := I) (J := J)) (i j : I ⊕ J) : g l u z i j = g l u z j i := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [g, thinTubeStraightenedSliceMetric, thinTubeSliceMetric, tubeAngularBlend, tubeMixedBlend,
        tubeTangentBlend, tubeAngularProduct, tubeTangentProduct, hASymm, hBSymm, haSymm, hbSymm]
  have hδ : 0 < β / r^2 := div_pos hβ (sq_pos_of_ne_zero hr)
  obtain ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hResult⟩ := exists_positiveScalarCurvature_slow_collar_family
    g K hK hδ hSymm (fun l u hu q hq => (hR l u hu q hq hr).1) (fun l u hu q hq => (hR l u hu q hq hr).2.1)
    (fun l u hu q hq => (hR l u hu q hq hr).2.2.le)
  exact ⟨T, τ, hT, hτ, hRange, hInner, hOuter, fun l s q hq => (half_pos hδ).trans_le (hResult l s q hq)⟩

/-- A thin slice with a positive angular limit can be straightened to
the exact product slice through a positive-curvature collar. -/
theorem thinTubeStraightening_eventually_exists_positiveScalarCurvature_collar
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) {β : ℝ} (hβ : 0 < β)
    (hA₀ : ∀ z, A 0 z = a (firstCoordinateProjection z)) (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hASymm : ∀ r z i j, A r z i j = A r z j i) (hBSymm : ∀ r z i j, B r z i j = B r z j i)
    (haSymm : ∀ z i j, a z i j = a z j i) (hbSymm : ∀ z i j, b z i j = b z j i)
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (ha : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (hb : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => b z i j) (secondCoordinateProjection q))
    (haDet : ∀ q ∈ K, IsUnit (a (firstCoordinateProjection q)).det)
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det)
    (hPos : ∀ q ∈ K, β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection q)) :
    ∀ᶠ r in 𝓝 0, r ≠ 0 → ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ s, τ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 0 → τ s = 0) ∧ (∀ s, T ≤ s → τ s = 1) ∧
      ∀ s q, q ∈ K →
        let g := collarCoordinateMetric (fun t => thinTubeStraightenedSliceMetric A C B a b (τ t) r)
        0 < coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s q) := by
  have h := thinTubeStraightening_family_eventually_exists_positiveScalarCurvature_collar (Λ := Unit)
    (fun _ => A) (fun _ => C) (fun _ => B) (fun _ => a) (fun _ => b) (fun _ => K)
    (fun _ => hK) hβ (fun _ => hA₀) (fun _ => hB₀) (fun _ => hASymm) (fun _ => hBSymm)
    (fun _ => haSymm) (fun _ => hbSymm) (fun _ => hA) (fun _ => hC) (fun _ => hB)
    (fun _ => ha) (fun _ => hb) (fun _ => haDet) (fun _ => hbDet) (fun _ => hPos)
  filter_upwards [h] with r hr hne
  obtain ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hResult⟩ := hr hne
  exact ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hResult ()⟩

end

end Uniruledness.AbelianCover
