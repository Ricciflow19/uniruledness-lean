import Uniruledness.AbelianCover.ScaledStereographicEmbedding
import Uniruledness.AbelianCover.SmoothRadialDivision
import Uniruledness.AbelianCover.ThinTubeSliceCurvature

/-! The slice metric obtained by pulling back an ambient metric in polar coordinates. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

variable {I J E T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup T] [NormedSpace ℝ T]

private abbrev Slice := I ⊕ J → ℝ
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ
private abbrev AmbientMetric := E × T → (E × T) →L[ℝ] (E × T) →L[ℝ] ℝ

/-- Evaluate the ambient bilinear form at its base point and two vectors. -/
def polarTubeAmbientMetricEvaluation (g : AmbientMetric (E := E) (T := T))
    (p : (E × T) × ((E × T) × (E × T))) : ℝ := g p.1 p.2.1 p.2.2

/-- A polar slice with stereographic angular coordinates and linear
coordinates in the base directions. -/
def polarTubeSliceMap (v : E) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) : E × T :=
  (r • scaledStereographicEmbedding v (e (firstCoordinateProjection z)), f (secondCoordinateProjection z))

private def polarTubeAngularDirection (v : E) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v)
    (z : Slice (I := I) (J := J)) (i : I) : E :=
  fderiv ℝ (scaledStereographicEmbedding v) (e (firstCoordinateProjection z)) (e (Pi.single i 1))

/-- The angular block with its explicit `r²` factor removed. -/
def polarTubeAngularBlock (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) : Matrix I I ℝ :=
  Matrix.of fun i j => g (polarTubeSliceMap v e f r z) (polarTubeAngularDirection v e z i, 0)
    (polarTubeAngularDirection v e z j, 0)

private def polarTubeMixedCoefficient (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) (i : I) (j : J)
    (p : ℝ × Slice (I := I) (J := J)) : ℝ :=
  g (polarTubeSliceMap v e f p.1 p.2) (polarTubeAngularDirection v e p.2 i, 0) (0, f (Pi.single j 1))

/-- Removing the second radial factor from the mixed entries uses
smooth radial division. -/
def polarTubeMixedBlock (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) : Matrix I J ℝ :=
  Matrix.of fun i j => smoothRadialQuotient (polarTubeMixedCoefficient g v e f i j) (r, z)

/-- The block of the ambient metric tangent to the tube base. -/
def polarTubeTangentBlock (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) : Matrix J J ℝ :=
  Matrix.of fun i j => g (polarTubeSliceMap v e f r z) (0, f (Pi.single i 1)) (0, f (Pi.single j 1))

/-- The actual coordinate metric of a polar slice, by pullback. -/
def polarTubeSlicePullbackMetric (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.of fun i j => g (polarTubeSliceMap v e f r z)
    (fderiv ℝ (polarTubeSliceMap v e f r) z (Pi.single i 1))
    (fderiv ℝ (polarTubeSliceMap v e f r) z (Pi.single j 1))

omit [DecidableEq I] [DecidableEq J] in
theorem polarTubeSliceMap_contDiff {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) :
    ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => polarTubeSliceMap v e f p.1 p.2) := by
  have hP : ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => e (firstCoordinateProjection p.2)) :=
    e.contDiff.comp ((firstCoordinateProjection (I := I) (J := J)).contDiff.comp contDiff_snd)
  have hF : ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => f (secondCoordinateProjection p.2)) :=
    f.contDiff.comp ((secondCoordinateProjection (I := I) (J := J)).contDiff.comp contDiff_snd)
  exact (contDiff_fst.smul ((scaledStereographicEmbedding_contDiff hv).comp hP)).prodMk hF

omit [DecidableEq J] in
private theorem polarTubeAngularDirection_contDiff {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (i : I) :
    ContDiff ℝ ∞ (polarTubeAngularDirection (J := J) v e · i) := by
  have hD := (scaledStereographicEmbedding_contDiff hv).fderiv_right (m := ∞) (by simp)
  have hI : ContDiff ℝ ∞ (fun x => fderiv ℝ (scaledStereographicEmbedding v) x (e (Pi.single i 1))) :=
    hD.clm_apply contDiff_const
  exact hI.comp (e.contDiff.comp (firstCoordinateProjection (I := I) (J := J)).contDiff)

private theorem polarTubeMixedCoefficient_contDiff
    (g : AmbientMetric (E := E) (T := T)) (hg : ContDiff ℝ ∞ (polarTubeAmbientMetricEvaluation g))
    {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) (i : I) (j : J) :
    ContDiff ℝ ∞ (polarTubeMixedCoefficient g v e f i j) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => (polarTubeAngularDirection v e p.2 i, (0 : T))) :=
    ((polarTubeAngularDirection_contDiff (J := J) hv e i).comp contDiff_snd).prodMk contDiff_const
  exact hg.comp ((polarTubeSliceMap_contDiff hv e f).prodMk (hV.prodMk contDiff_const))

/-- The three slice blocks extend smoothly through radius zero. -/
theorem polarTubeSliceBlocks_contDiff (g : AmbientMetric (E := E) (T := T))
    (hg : ContDiff ℝ ∞ (polarTubeAmbientMetricEvaluation g))
    {v : E} (hv : ‖v‖ = 1) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) :
    (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => polarTubeAngularBlock g v e f p.1 p.2 i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => polarTubeMixedBlock g v e f p.1 p.2 i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => polarTubeTangentBlock g v e f p.1 p.2 i j)) := by
  have hM := polarTubeSliceMap_contDiff hv e f
  have hV (i : I) : ContDiff ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => (polarTubeAngularDirection v e p.2 i, (0 : T))) :=
    ((polarTubeAngularDirection_contDiff (J := J) hv e i).comp contDiff_snd).prodMk contDiff_const
  refine ⟨fun i j => hg.comp (hM.prodMk ((hV i).prodMk (hV j))),
    fun i j => smoothRadialQuotient_contDiff _ (polarTubeMixedCoefficient_contDiff g hg hv e f i j), ?_⟩
  intro i j
  have hT : ContDiff ℝ ∞ (fun _ : ℝ × Slice (I := I) (J := J) =>
    (((0 : E), f (Pi.single i 1)), ((0 : E), f (Pi.single j 1)))) := contDiff_const
  exact hg.comp (hM.prodMk hT)

omit [DecidableEq I] [DecidableEq J] in
theorem polarTubeSliceMap_fderiv {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z u : Slice (I := I) (J := J)) :
    fderiv ℝ (polarTubeSliceMap v e f r) z u =
      (r • fderiv ℝ (scaledStereographicEmbedding v) (e (firstCoordinateProjection z)) (e (firstCoordinateProjection u)),
        f (secondCoordinateProjection u)) := by
  let P := e.comp (firstCoordinateProjection (I := I) (J := J))
  let Q := f.comp (secondCoordinateProjection (I := I) (J := J))
  have hD := ((scaledStereographicEmbedding_contDiff hv).differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt
  have h := (hD.const_smul r).prodMk Q.hasFDerivAt
  have hF : fderiv ℝ (polarTubeSliceMap v e f r) z =
      (r • ((fderiv ℝ (scaledStereographicEmbedding v) (P z)).comp P)).prod Q := h.fderiv
  rw [hF]
  rfl

private theorem polarTubeSliceMap_fderiv_inl {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) (i : I) :
    fderiv ℝ (polarTubeSliceMap v e f r) z (Pi.single (.inl i) 1) =
      (r • polarTubeAngularDirection v e z i, 0) := by
  have hL : (firstCoordinateProjection (J := J)) (Pi.single (.inl i) 1) = Pi.single i 1 := by
    ext k
    simp [firstCoordinateProjection, Pi.single_apply]
  have hR : (secondCoordinateProjection (J := J)) (Pi.single (.inl i) 1) = 0 := by
    ext k
    simp [secondCoordinateProjection]
  rw [polarTubeSliceMap_fderiv hv, hL, hR, map_zero]
  rfl

private theorem polarTubeSliceMap_fderiv_inr {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) (j : J) :
    fderiv ℝ (polarTubeSliceMap v e f r) z (Pi.single (.inr j) 1) = (0, f (Pi.single j 1)) := by
  have hL : (firstCoordinateProjection (I := I)) (Pi.single (.inr j) 1) = 0 := by
    ext k
    simp [firstCoordinateProjection]
  have hR : (secondCoordinateProjection (I := I)) (Pi.single (.inr j) 1) = Pi.single j 1 := by
    ext k
    simp [secondCoordinateProjection, Pi.single_apply]
  rw [polarTubeSliceMap_fderiv hv, hL, hR, map_zero, map_zero, smul_zero]

/-- The pullback has the thin-slice block form whenever the ambient
normal and tangent directions are orthogonal on the zero section. -/
theorem polarTubeSlicePullbackMetric_eq_thinTubeSliceMetric
    (g : AmbientMetric (E := E) (T := T)) (hg : ContDiff ℝ ∞ (polarTubeAmbientMetricEvaluation g))
    (hSymm : ∀ p u w, g p u w = g p w u)
    (hOrthogonal : ∀ (y : T) (a : E) (b : T), g (0, y) (a, 0) (0, b) = 0)
    {v : E} (hv : ‖v‖ = 1) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (r : ℝ) (z : Slice (I := I) (J := J)) :
    polarTubeSlicePullbackMetric g v e f r z =
      thinTubeSliceMetric (polarTubeAngularBlock g v e f) (polarTubeMixedBlock g v e f) (polarTubeTangentBlock g v e f) r z := by
  have hMixed (i : I) (j : J) : polarTubeMixedCoefficient g v e f i j (r, z) = r * polarTubeMixedBlock g v e f r z i j := by
    apply smoothRadialQuotient_factor _ (polarTubeMixedCoefficient_contDiff g hg hv e f i j) _ _ _
    intro q
    simpa only [polarTubeMixedCoefficient, polarTubeSliceMap, zero_smul] using
      hOrthogonal (f (secondCoordinateProjection q)) (polarTubeAngularDirection v e q i) (f (Pi.single j 1))
  have hAngular (i : I) : fderiv ℝ (polarTubeSliceMap v e f r) z (Pi.single (.inl i) 1) =
      r • (polarTubeAngularDirection v e z i, (0 : T)) := by
    rw [polarTubeSliceMap_fderiv_inl hv]
    simp
  ext (i | i) (j | j)
  · simp only [polarTubeSlicePullbackMetric, Matrix.of_apply, hAngular, map_smul, smul_apply, smul_eq_mul,
      thinTubeSliceMetric, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, polarTubeAngularBlock]
    ring
  · simp only [polarTubeSlicePullbackMetric, Matrix.of_apply, hAngular, polarTubeSliceMap_fderiv_inr hv,
      map_smul, smul_apply, smul_eq_mul, thinTubeSliceMetric, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply]
    change r * polarTubeMixedCoefficient g v e f i j (r, z) = _
    rw [hMixed]
    ring
  · simp only [polarTubeSlicePullbackMetric, Matrix.of_apply, hAngular, polarTubeSliceMap_fderiv_inr hv,
      map_smul, smul_eq_mul, thinTubeSliceMetric, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.transpose_apply]
    rw [hSymm _ (0, f (Pi.single i 1)) (polarTubeAngularDirection v e z j, 0)]
    change r * polarTubeMixedCoefficient g v e f j i (r, z) = _
    rw [hMixed]
    ring
  · simp only [polarTubeSlicePullbackMetric, Matrix.of_apply, polarTubeSliceMap_fderiv_inr hv,
      thinTubeSliceMetric, Matrix.fromBlocks_apply₂₂, polarTubeTangentBlock]

/-- The tangent block at the core of the tube. -/
def polarTubeCoreMetric (g : AmbientMetric (E := E) (T := T)) (f : (J → ℝ) →L[ℝ] T) (z : J → ℝ) : Matrix J J ℝ :=
  Matrix.of fun i j => g (0, f z) (0, f (Pi.single i 1)) (0, f (Pi.single j 1))

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem polarTubeTangentBlock_zero (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) (z : Slice (I := I) (J := J)) :
    polarTubeTangentBlock g v e f 0 z = polarTubeCoreMetric g f (secondCoordinateProjection z) := by
  simp only [polarTubeTangentBlock, polarTubeCoreMetric, polarTubeSliceMap, zero_smul]

omit [Fintype J] [DecidableEq J] in
/-- In orthonormal normal coordinates, the limiting angular block is
the round stereographic metric. -/
theorem polarTubeAngularBlock_zero_round (g : AmbientMetric (E := E) (T := T))
    (hNormal : ∀ (y : T) (a b : E), g (0, y) (a, 0) (b, 0) = ⟪a, b⟫_ℝ)
    {v : E} (hv : ‖v‖ = 1) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (z : Slice (I := I) (J := J)) :
    polarTubeAngularBlock g v e f 0 z = conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) := by
  let x := firstCoordinateProjection z
  have hNorm : ‖e x‖^2 = ∑ k, (x k)^2 := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp only [dotProduct, pow_two]
  ext i j
  simp only [polarTubeAngularBlock, Matrix.of_apply, polarTubeSliceMap, zero_smul, hNormal, polarTubeAngularDirection,
    scaledStereographicEmbedding_fderiv_inner hv, he, conformalCoordinateMetric, roundStereographicScale,
    Matrix.smul_apply, smul_eq_mul]
  change (4 / (‖e x‖^2 + 1)^2) * ((Pi.single i 1 : I → ℝ) ⬝ᵥ Pi.single j 1) =
    (4 / (1 + ∑ k, (x k)^2)^2) * (1 : Matrix I I ℝ) i j
  rw [hNorm, dotProduct_single_one, Matrix.one_apply, add_comm (∑ k, (x k)^2)]
  simp [Pi.single_apply, eq_comm]

/-- The intrinsic scalar curvature of the actual polar pullback on thin
slices has a positive inverse-square lower bound on compact coordinate regions. -/
theorem polarTubeSlicePullbackMetric_eventually_scalarCurvature_gt_inv_sq
    (g : AmbientMetric (E := E) (T := T)) (hg : ContDiff ℝ ∞ (polarTubeAmbientMetricEvaluation g))
    (hSymm : ∀ p u w, g p u w = g p w u)
    (hOrthogonal : ∀ (y : T) (a : E) (b : T), g (0, y) (a, 0) (0, b) = 0)
    (hNormal : ∀ (y : T) (a b : E), g (0, y) (a, 0) (b, 0) = ⟪a, b⟫_ℝ)
    {v : E} (hv : ‖v‖ = 1) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (hDim : 1 < Fintype.card I)
    {K : Set (Slice (I := I) (J := J))} (hK : IsCompact K)
    (hDet : ∀ q ∈ K, IsUnit (polarTubeCoreMetric g f (secondCoordinateProjection q)).det) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in 𝓝 0, ∀ q ∈ K, r ≠ 0 →
      β / r^2 < coordinateScalarCurvature (polarTubeSlicePullbackMetric g v e f r)
        (coordinateChristoffel (polarTubeSlicePullbackMetric g v e f r)) q := by
  obtain ⟨hA, hC, hB⟩ := polarTubeSliceBlocks_contDiff g hg hv e f
  obtain ⟨β, hβ, hLower⟩ := thinTubeRoundSliceScalarCurvature_exists_positive_lower_bound
    (polarTubeAngularBlock g v e f) (polarTubeMixedBlock g v e f) (polarTubeTangentBlock g v e f)
    (polarTubeCoreMetric g f) hK hDim
    (polarTubeAngularBlock_zero_round g hNormal hv e f he) (polarTubeTangentBlock_zero g v e f)
    (fun _ _ i j => (hA i j).contDiffAt.of_le (by simp))
    (fun _ _ i j => (hC i j).contDiffAt.of_le (by simp))
    (fun _ _ i j => (hB i j).contDiffAt.of_le (by simp)) hDet
  refine ⟨β, hβ, ?_⟩
  exact hLower.mono fun r hR q hq hr => by
    rw [show polarTubeSlicePullbackMetric g v e f r = thinTubeSliceMetric (polarTubeAngularBlock g v e f)
      (polarTubeMixedBlock g v e f) (polarTubeTangentBlock g v e f) r from
        funext (polarTubeSlicePullbackMetric_eq_thinTubeSliceMetric g hg hSymm hOrthogonal hv e f r)]
    exact hR q hq hr

end

end Uniruledness.AbelianCover
