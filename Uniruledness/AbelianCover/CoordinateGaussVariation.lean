import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Uniruledness.AbelianCover.CoordinateMetricAlongCurve

/-! The differential identity in the Gauss lemma for geodesic variations. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private abbrev V := I → ℝ

/-- Covariant differentiation of one parameter direction along another. -/
def coordinateVariationCovariantDerivative (g : V (I := I) → Matrix I I ℝ)
    (F : P → V (I := I)) (p a b : P) : V (I := I) :=
  fderiv ℝ (fderiv ℝ F) p a b +
    coordinateConnectionMatrix (coordinateChristoffel g (F p)) (fderiv ℝ F p a) *ᵥ (fderiv ℝ F p b)

/-- The metric pairing of the two parameter directions of a variation. -/
def coordinateVariationMetricPair (g : V (I := I) → Matrix I I ℝ)
    (F : P → V (I := I)) (p a b : P) : ℝ :=
  fderiv ℝ F p a ⬝ᵥ (g (F p) *ᵥ fderiv ℝ F p b)

omit [DecidableEq I] in
private theorem coordinateConnectionMatrix_mulVec_comm (Γ : I → I → I → ℝ)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (u w : V (I := I)) :
    coordinateConnectionMatrix Γ u *ᵥ w = coordinateConnectionMatrix Γ w *ᵥ u := by
  funext k
  simp only [Matrix.mulVec, dotProduct, coordinateConnectionMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hΓ k j i]
  ring

/-- The covariant mixed derivatives of a variation are symmetric. -/
theorem coordinateVariationCovariantDerivative_symm (g : V (I := I) → Matrix I I ℝ)
    (F : P → V (I := I)) (p a b : P) (hF : ContDiffAt ℝ 2 F p)
    (hSymm : ∀ᶠ x in 𝓝 (F p), ∀ i j, g x i j = g x j i) :
    coordinateVariationCovariantDerivative g F p a b = coordinateVariationCovariantDerivative g F p b a := by
  have hS := hF.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_rfl])
  unfold coordinateVariationCovariantDerivative
  rw [hS a b, coordinateConnectionMatrix_mulVec_comm _ (coordinateChristoffel_lower_indices_symm g (F p) hSymm)]

/-- Differentiate a variation's metric pairing in a parameter direction. -/
theorem coordinateVariationMetricPair_hasDerivAt (g : V (I := I) → Matrix I I ℝ)
    (F : P → V (I := I)) (p a b c : P) (hF : ContDiffAt ℝ 2 F p)
    (hg : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (F p))
    (hDet : IsUnit (g (F p)).det) (hSymm : ∀ᶠ x in 𝓝 (F p), ∀ i j, g x i j = g x j i) :
    HasDerivAt (fun s : ℝ => coordinateVariationMetricPair g F (p + s • a) b c)
      (coordinateVariationCovariantDerivative g F p a b ⬝ᵥ (g (F p) *ᵥ fderiv ℝ F p c) +
        fderiv ℝ F p b ⬝ᵥ (g (F p) *ᵥ coordinateVariationCovariantDerivative g F p a c)) 0 := by
  let l (s : ℝ) := p + s • a
  have hL : HasDerivAt l a 0 := by
    simpa only [l, id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p)
  have hl₀ : l 0 = p := by simp [l]
  have hDiff : HasFDerivAt F (fderiv ℝ F p) (l 0) := hl₀.symm ▸ (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hφ : HasDerivAt (F ∘ l) (fderiv ℝ F p a) 0 := hDiff.comp_hasDerivAt 0 hL
  have hDeriv : DifferentiableAt ℝ (fderiv ℝ F) p := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDeriv' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (l 0) := hl₀.symm ▸ hDeriv.hasFDerivAt
  have hD : HasDerivAt (fderiv ℝ F ∘ l) (fderiv ℝ (fderiv ℝ F) p a) 0 := hDeriv'.comp_hasDerivAt 0 hL
  have hV (d : P) : HasDerivAt (fun s => fderiv ℝ F (l s) d) (fderiv ℝ (fderiv ℝ F) p a d) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using hD.clm_apply (hasDerivAt_const (0 : ℝ) d)
  have h := coordinateMetricPairAlong_covariant_hasDerivAt g (F ∘ l) (fun s => fderiv ℝ F (l s) b)
    (fun s => fderiv ℝ F (l s) c) 0 (fderiv ℝ F p a) _ _ hφ (hV b) (hV c)
    (by simpa only [Function.comp_apply, hl₀] using hg)
    (by simpa only [Function.comp_apply, hl₀] using hDet)
    (by simpa only [Function.comp_apply, hl₀] using hSymm)
  simpa only [Function.comp_apply, hl₀, coordinateVariationMetricPair, coordinateVariationCovariantDerivative, l] using h

omit [DecidableEq I] in
private theorem coordinateMetricPair_symm (G : Matrix I I ℝ) (hG : ∀ i j, G i j = G j i) (u w : V (I := I)) :
    u ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ (G *ᵥ u) := by
  have hT : Gᵀ = G := by ext i j; exact hG j i
  calc
    _ = (u ᵥ* G) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
    _ = (u ᵥ* Gᵀ) ⬝ᵥ w := by rw [hT]
    _ = _ := by rw [Matrix.vecMul_transpose, dotProduct_comm]

/-- The Gauss lemma at a point of a geodesic variation. If the radial
direction is geodesic and its speed is constant across the variation,
its pairing with the variation direction has zero radial derivative. -/
theorem coordinateGaussVariation_hasDerivAt_zero (g : V (I := I) → Matrix I I ℝ)
    (F : P → V (I := I)) (p radial tangent : P) (hF : ContDiffAt ℝ 2 F p)
    (hg : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (F p))
    (hDet : IsUnit (g (F p)).det) (hSymm : ∀ᶠ x in 𝓝 (F p), ∀ i j, g x i j = g x j i)
    (hGeodesic : coordinateVariationCovariantDerivative g F p radial radial = 0)
    (hSpeed : (fun s : ℝ => coordinateVariationMetricPair g F (p + s • tangent) radial radial) =ᶠ[𝓝 0]
      fun _ => coordinateVariationMetricPair g F p radial radial) :
    HasDerivAt (fun s : ℝ => coordinateVariationMetricPair g F (p + s • radial) radial tangent) 0 0 := by
  have h := coordinateVariationMetricPair_hasDerivAt g F p tangent radial radial hF hg hDet hSymm
  have h₀ := (hasDerivAt_const (0 : ℝ) (coordinateVariationMetricPair g F p radial radial)).congr_of_eventuallyEq hSpeed
  have hD := h.deriv.symm.trans h₀.deriv
  have hSwap := coordinateMetricPair_symm (g (F p)) hSymm.self_of_nhds
    (coordinateVariationCovariantDerivative g F p tangent radial) (fderiv ℝ F p radial)
  rw [hSwap] at hD
  have hCross : fderiv ℝ F p radial ⬝ᵥ (g (F p) *ᵥ coordinateVariationCovariantDerivative g F p tangent radial) = 0 := by
    linarith only [hD]
  have hResult := coordinateVariationMetricPair_hasDerivAt g F p radial radial tangent hF hg hDet hSymm
  rw [hGeodesic, coordinateVariationCovariantDerivative_symm g F p radial tangent hF hSymm,
    zero_dotProduct, zero_add, hCross] at hResult
  exact hResult

private theorem radialPair_hasDerivAt {H : ℝ × P → ℝ} {t d : ℝ} {p : P}
    (h : HasDerivAt (fun s : ℝ => H ((t, p) + s • ((1 : ℝ), (0 : P)))) d 0) :
    HasDerivAt (fun s : ℝ => H (s, p)) d t := by
  have hTranslate (s : ℝ) : (t, p) + (s - t) • ((1 : ℝ), (0 : P)) = (s, p) := by
    ext <;> simp [smul_eq_mul] <;> ring
  have hShift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hComp := h.comp_of_eq t hShift (sub_self t).symm
  simpa only [Function.comp_def, hTranslate, mul_one] using hComp

set_option maxHeartbeats 2400000 in
/-- The Gauss lemma for a twice continuously differentiable family of
geodesics. Equal initial speeds and initial normality give constant
radial speed and orthogonality to every variation direction. -/
theorem coordinateGaussVariation_on_interval (g : V (I := I) → Matrix I I ℝ)
    (F : ℝ × P → V (I := I)) {l r t₀ κ : ℝ} (ht₀ : t₀ ∈ Set.Ioo l r)
    {U : Set P} (hU : IsOpen U)
    (hF : ∀ t ∈ Set.Ioo l r, ∀ p ∈ U, ContDiffAt ℝ 2 F (t, p))
    (hg : ∀ t ∈ Set.Ioo l r, ∀ p ∈ U, ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (F (t, p)))
    (hDet : ∀ t ∈ Set.Ioo l r, ∀ p ∈ U, IsUnit (g (F (t, p))).det)
    (hSymm : ∀ t ∈ Set.Ioo l r, ∀ p ∈ U, ∀ᶠ x in 𝓝 (F (t, p)), ∀ i j, g x i j = g x j i)
    (hGeodesic : ∀ t ∈ Set.Ioo l r, ∀ p ∈ U,
      coordinateVariationCovariantDerivative g F (t, p) (1, 0) (1, 0) = 0)
    (hInitialSpeed : ∀ p ∈ U, coordinateVariationMetricPair g F (t₀, p) (1, 0) (1, 0) = κ)
    (hInitialOrthogonal : ∀ p ∈ U, ∀ w : P, coordinateVariationMetricPair g F (t₀, p) (1, 0) (0, w) = 0) :
    ∀ t ∈ Set.Ioo l r, ∀ p ∈ U, coordinateVariationMetricPair g F (t, p) (1, 0) (1, 0) = κ ∧
      ∀ w : P, coordinateVariationMetricPair g F (t, p) (1, 0) (0, w) = 0 := by
  let a : ℝ × P := (1, 0)
  let S (q : ℝ × P) := coordinateVariationMetricPair g F q a a
  have hE (t : ℝ) (ht : t ∈ Set.Ioo l r) (p : P) (hp : p ∈ U) :
      HasDerivAt (fun s => S (s, p)) 0 t := by
    have h := coordinateVariationMetricPair_hasDerivAt g F (t, p) a a a
      (hF t ht p hp) (hg t ht p hp) (hDet t ht p hp) (hSymm t ht p hp)
    have hG : coordinateVariationCovariantDerivative g F (t, p) a a = 0 := hGeodesic t ht p hp
    rw [hG, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h
    exact radialPair_hasDerivAt h
  have hSpeed (t : ℝ) (ht : t ∈ Set.Ioo l r) (p : P) (hp : p ∈ U) : S (t, p) = κ := by
    have hEq : Set.EqOn (fun s => S (s, p)) (fun _ => κ) (Set.Ioo l r) :=
      isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l r).isPreconnected
        (fun s hs => (hE s hs p hp).differentiableAt.differentiableWithinAt) (differentiableOn_const κ)
        (fun s hs => by rw [(hE s hs p hp).deriv, deriv_const]) ht₀ (hInitialSpeed p hp)
    exact hEq ht
  intro t ht p hp
  refine ⟨hSpeed t ht p hp, fun w => ?_⟩
  let H (q : ℝ × P) := coordinateVariationMetricPair g F q a (0, w)
  have hDerivative (s : ℝ) (hs : s ∈ Set.Ioo l r) : HasDerivAt (fun u => H (u, p)) 0 s := by
    have hLine : ContinuousAt (fun u : ℝ => p + u • w) 0 := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hap : (fun u : ℝ => p + u • w) 0 ∈ U := by simpa using hp
    have hNear : ∀ᶠ u : ℝ in 𝓝 0, p + u • w ∈ U := hLine.eventually (hU.eventually_mem hap)
    have hConst : (fun u : ℝ => coordinateVariationMetricPair g F ((s, p) + u • ((0 : ℝ), w)) a a) =ᶠ[𝓝 0]
        fun _ => coordinateVariationMetricPair g F (s, p) a a := by
      filter_upwards [hNear] with u hu
      have hPair : (s, p) + u • ((0 : ℝ), w) = (s, p + u • w) := by ext <;> simp
      rw [hPair]
      exact (hSpeed s hs _ hu).trans (hSpeed s hs p hp).symm
    have h := coordinateGaussVariation_hasDerivAt_zero g F (s, p) a (0, w) (hF s hs p hp) (hg s hs p hp)
      (hDet s hs p hp) (hSymm s hs p hp) (hGeodesic s hs p hp) hConst
    exact radialPair_hasDerivAt h
  have hEq : Set.EqOn (fun s => H (s, p)) (fun _ => (0 : ℝ)) (Set.Ioo l r) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l r).isPreconnected
      (fun s hs => (hDerivative s hs).differentiableAt.differentiableWithinAt) (differentiableOn_const 0)
      (fun s hs => by rw [(hDerivative s hs).deriv, deriv_const]) ht₀ (hInitialOrthogonal p hp w)
  exact hEq ht

end

end Uniruledness.AbelianCover
