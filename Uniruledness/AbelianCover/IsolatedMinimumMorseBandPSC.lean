import Uniruledness.AbelianCover.RoundStartMorseBandPSC
import Uniruledness.AbelianCover.PositiveScalarCurvatureDisjointOpenCover
import Uniruledness.AbelianCover.RegularLevelLocalMaps
import Uniruledness.AbelianCover.OpenSubsetRiemannianMetric
import Uniruledness.AbelianCover.RealModelTangentMaps
import Uniruledness.AbelianCover.SmoothSphereNormalization

/-! Crossing an isolated local minimum adds a round sphere
component and transports PSC on the exterior regular band. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 1700 in
/-- PSC passes across an isolated Morse minimum. The new
component carries its round metric and the existing
components are identified by exterior regular flow. -/
theorem psc_of_isolated_minimum_morse_band
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    {d : ℕ} (hd : 1 < d) (hDim : Fintype.card I = d + 1)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) {p : M}
    (hap : a < f p) (hpb : f p < b) (hK : IsCompact (f ⁻¹' Icc l u))
    (hOnly : ∀ x, f x ∈ Icc l u → x ≠ p → mfderiv (Model (I → ℝ)) R f x ≠ 0)
    (e : OpenPartialHomeomorph M (Euc (d + 1))) (hp : p ∈ e.source) (h₀ : e p = 0)
    (he : ContMDiffOn (Model (I → ℝ)) (Model (Euc (d + 1))) ∞ e e.source)
    (hei : ContMDiffOn (Model (Euc (d + 1))) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = f p + ‖e x‖ ^ 2)
    {r : ℝ} (hr : 0 < r) (hBall : closedBall (0 : Euc (d + 1)) r ⊆ e.target)
    (hUpper : u < f p + r ^ 2)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  let E := Euc (d + 1)
  let : Fact (finrank ℝ E = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  rintro ⟨G, hG⟩
  let K := e.symm '' closedBall (0 : E) r
  have hKChart : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono hBall)
  let O : Opens M := ⟨Kᶜ, hKChart.isClosed.isOpen_compl⟩
  have hKSource : K ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (hBall hz)
  have hpK : p ∈ K := ⟨0, mem_closedBall_self hr.le, h₀ ▸ e.left_inv hp⟩
  have hCoverK (x : M) (hx : x ∈ e.source) (hxu : f x ≤ u) : x ∈ K := by
    have hSq : ‖e x‖ ^ 2 ≤ r ^ 2 := by linarith [hHeight x hx]
    exact ⟨e x, mem_closedBall_zero_iff.mpr (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hr.le hSq),
      e.left_inv hx⟩
  let f₀ := f ∘ (Subtype.val : O → M)
  have hf₀ : ContMDiff (Model (I → ℝ)) R ∞ f₀ := hf.comp contMDiff_subtype_val
  have hCompact₀ : IsCompact (f₀ ⁻¹' Icc l u) := by
    apply (Topology.IsEmbedding.subtypeVal (p := (· ∈ (O : Set M)))).isCompact_iff.mpr
    have hSet : (Subtype.val : O → M) '' (f₀ ⁻¹' Icc l u) = f ⁻¹' Icc l u ∩ e.sourceᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, fun hz => y.property (hCoverK y.val hz hy.2)⟩
      · rintro ⟨hx, hn⟩
        exact ⟨⟨x, fun hxK => hn (hKSource hxK)⟩, hx, rfl⟩
    have he : IsCompact ((Subtype.val : O → M) '' (f₀ ⁻¹' Icc l u)) :=
      hSet.symm ▸ hK.inter_right e.open_source.isClosed_compl
    exact he
  have hIncl : ContMDiff (Model (I → ℝ)) (Model (I → ℝ)) ∞ (Subtype.val : O → M) :=
    contMDiff_subtype_val
  have hReg₀ (x : O) (hx : f₀ x ∈ Icc l u) : mfderiv (Model (I → ℝ)) R f₀ x ≠ 0 := by
    have heq : mfderiv (Model (I → ℝ)) R f₀ x =
        (mfderiv (Model (I → ℝ)) R f x.val).comp
          (mfderiv (Model (I → ℝ)) (Model (I → ℝ)) (Subtype.val : O → M) x) :=
      mfderiv_comp x ((hf x.val).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
        ((hIncl x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    let D₀ : (I → ℝ) →L[ℝ] ℝ := mfderiv (Model (I → ℝ)) R f₀ x
    let D : (I → ℝ) →L[ℝ] ℝ := mfderiv (Model (I → ℝ)) R f x.val
    let L : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model (I → ℝ)) (Model (I → ℝ)) (Subtype.val : O → M) x
    have hL : L = ContinuousLinearMap.id ℝ (I → ℝ) := mfderiv_openSubset_val O x
    have hComp : D₀ = D.comp L := heq
    have hD : D₀ = D := hComp.trans (by rw [hL, ContinuousLinearMap.comp_id])
    exact fun h => hOnly x.val hx (fun he => x.property (he.symm ▸ hpK)) (hD.symm.trans h)
  obtain ⟨A₀⟩ := exists_regularLevelAtlas f₀ a d hDim hf₀ (fun x hx => hReg₀ x (hx.symm ▸ Ioo_subset_Icc_self ha))
  obtain ⟨B₀⟩ := exists_regularLevelAtlas f₀ b d hDim hf₀ (fun x hx => hReg₀ x (hx.symm ▸ Ioo_subset_Icc_self hb))
  let := A₀.chartedSpace
  let := A₀.isManifold
  let := B₀.chartedSpace
  let := B₀.isManifold
  let lowerOutside : Opens {x : M // f x = a} := ⟨Subtype.val ⁻¹' O, O.isOpen.preimage continuous_subtype_val⟩
  let upperOutside : Opens {x : M // f x = b} := ⟨Subtype.val ⁻¹' O, O.isOpen.preimage continuous_subtype_val⟩
  let upperSphere : Opens {x : M // f x = b} :=
    ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val⟩
  let DL := A.openAmbientDiffeomorph O A₀
  let DU := B.openAmbientDiffeomorph O B₀
  let G₀ := openSubsetRiemannianMetric lowerOutside G
  have hG₀ (x : lowerOutside) : positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ x)
      (chartAt (Fin d → ℝ) x x) :=
    openSubsetRiemannianMetric_positiveSmoothAt lowerOutside G x (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
      (chartAt (Fin d → ℝ) x x) ((chartAt _ x).map_source (mem_chart_source _ _)) (hG x.val)
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (I → ℝ) M
  let : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (I → ℝ) O
  let : SigmaCompactSpace O := inferInstance
  obtain ⟨F₀⟩ := exists_compactRegularBand_levelDiffeomorph f₀ hf₀ ha hb hCompact₀ hReg₀ A₀ B₀
  let transport := DU.symm.trans (F₀.symm.trans DL)
  let Gout := diffeomorphPullbackRiemannianMetric transport G₀
  have hOut (x : upperOutside) : positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix Gout x)
      (chartAt (Fin d → ℝ) x x) :=
    diffeomorphPullbackRiemannianMetric_positive transport G₀ x (hG₀ (transport x))
  let s := Real.sqrt (b - f p)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hpb)
  have hsr : s ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le, by linarith [hb.2, hUpper]⟩
  have hsSq : s ^ 2 = b - f p := Real.sq_sqrt (sub_nonneg.mpr hpb.le)
  have hNorm (x : upperSphere) : ‖e x.val.val‖ = s := by
    have hs' : ‖e x.val.val‖ ^ 2 = b - f p := by
      linarith [hHeight x.val.val x.property, x.val.property]
    simpa only [Real.sqrt_sq (norm_nonneg (e x.val.val))] using congrArg Real.sqrt hs'
  let S := sphere (0 : E) 1
  let z₀ : S := ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by
    rw [EuclideanSpace.single, PiLp.norm_single]
    norm_num)⟩
  let a₁ (z : S) : upperSphere := by
    have hZ : s • z.val ∈ e.target := hBall (mem_closedBall_zero_iff.mpr (by
      rwa [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp z.property, mul_one]))
    refine ⟨⟨e.symm (s • z.val), ?_⟩, e.map_target hZ⟩
    rw [hHeight _ (e.map_target hZ), e.right_inv hZ, norm_smul, Real.norm_of_nonneg hs.le,
      mem_sphere_zero_iff_norm.mp z.property, mul_one, hsSq]
    ring
  let b₁ (x : upperSphere) : S := sphereNormalize z₀ (e x.val.val)
  have hNZ (x : upperSphere) : e x.val.val ≠ 0 := norm_pos_iff.mp ((hNorm x).symm ▸ hs)
  have hb₁ (x : upperSphere) : (b₁ x).val = s⁻¹ • e x.val.val := by
    simp [b₁, sphereNormalize, hNZ x, hNorm x]
  have hA₁ : ContMDiff (𝓡 d) (Model (Fin d → ℝ)) ∞ a₁ := by
    apply (ContMDiff.subtypeVal_comp_iff upperSphere a₁).mp
    apply (B.contMDiff_into_iff (𝓡 d) (Subtype.val ∘ a₁)).mpr
    have hConst : ContMDiff (𝓡 d) R ∞ (fun _ : S => s) := contMDiff_const
    have hScaled : ContMDiff (𝓡 d) (Model E) ∞ (fun z : S => s • z.val) :=
      hConst.smul (contMDiff_coe_sphere (n := d))
    exact hei.comp_contMDiff hScaled (fun z => hBall (mem_closedBall_zero_iff.mpr (by
        rwa [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp z.property, mul_one])))
  have hEmbed : ContMDiff (Model (Fin d → ℝ)) (Model (I → ℝ)) ∞
      (fun x : upperSphere => x.val.val) := B.contMDiff_subtype_val.comp contMDiff_subtype_val
  have hB₁ : ContMDiff (Model (Fin d → ℝ)) (𝓡 d) ∞ b₁ := by
    intro x
    have hEAt := (he.contMDiffAt (e.open_source.mem_nhds x.property)).comp x (hEmbed x)
    exact (sphereNormalize_contMDiffAt (m := d) z₀ (hNZ x)).comp x hEAt
  let D₀ : upperSphere ≃ₘ^∞⟮Model (Fin d → ℝ), 𝓡 d⟯ S :=
    { toFun := b₁
      invFun := a₁
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        change e.symm (s • (b₁ x).val) = x.val.val
        rw [hb₁, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, e.left_inv x.property]
      right_inv := fun z => by
        apply Subtype.ext
        rw [hb₁]
        change s⁻¹ • e (e.symm (s • z.val)) = z.val
        rw [e.right_inv (hBall (mem_closedBall_zero_iff.mpr (by
          rwa [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp z.property, mul_one]))),
          smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      contMDiff_toFun := hB₁
      contMDiff_invFun := hA₁ }
  obtain ⟨Ground, hRound⟩ := exists_positiveRiemannianMetric_of_roundSphere_diffeomorph hd D₀
  have hDisj : Disjoint (upperOutside : Set {x : M // f x = b}) upperSphere := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx (hCoverK x.val hy (x.property.trans_le hb.2.le))
  have hCover : (upperOutside : Set {x : M // f x = b}) ∪ upperSphere = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ e.source
    · exact Or.inr hx
    · exact Or.inl (fun he => hx (hKSource he))
  exact exists_positiveRiemannianMetric_of_disjoint_open_cover upperOutside upperSphere hDisj hCover
    Gout Ground hOut hRound

/-- An exact positive quadratic chart at a local minimum. -/
def HasMinimumMorseChart (f : M → ℝ) (p : M) (d : ℕ) : Prop :=
  ∃ e : OpenPartialHomeomorph M (Euc (d + 1)),
    p ∈ e.source ∧ e p = 0 ∧
    ContMDiffOn (Model (I → ℝ)) (Model (Euc (d + 1))) ∞ e e.source ∧
    ContMDiffOn (Model (Euc (d + 1))) (Model (I → ℝ)) ∞ e.symm e.target ∧
    ∀ x ∈ e.source, f x = f p + ‖e x‖ ^ 2

/-- A positive quadratic chart gives local PSC crossings
at an isolated minimum. -/
theorem HasMinimumMorseChart.exists_isolated_psc_crossings {f : M → ℝ}
    (hf : ContMDiff (Model (I → ℝ)) R ∞ f) {p : M} {d : ℕ} (hd : 1 < d)
    (hDim : Fintype.card I = d + 1) (hMin : HasMinimumMorseChart (I := I) f p d) :
    ∃ r > 0, ∀ {t l u : ℝ}, 0 < t → u < f p + r →
      f p - t ∈ Ioo l u → f p + t ∈ Ioo l u →
      IsCompact (f ⁻¹' Icc l u) →
      (∀ x, f x ∈ Icc l u → x ≠ p → mfderiv (Model (I → ℝ)) R f x ≠ 0) →
      ∀ (A : RegularLevelAtlas (I := I) f (f p - t) d)
        (B : RegularLevelAtlas (I := I) f (f p + t) d),
        A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  obtain ⟨e, hp, h₀, he, hei, hHeight⟩ := hMin
  have hZero : (0 : Euc (d + 1)) ∈ e.target := h₀ ▸ e.map_source hp
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hZero)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hCap : closedBall (0 : Euc (d + 1)) r ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hBall
  refine ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩
  intro t l u ht hU ha hb hK hOnly A B
  exact psc_of_isolated_minimum_morse_band f hf hd hDim ha hb
    (sub_lt_self _ ht) (lt_add_of_pos_right _ ht) hK hOnly e hp h₀ he hei hHeight hr hCap hU A B

/-- PSC propagates through a compact Morse band with
admissible saddles and local minima. At a minimum, a new
round component is added to the level. -/
theorem psc_of_compact_morseBand_allowing_minima
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    {d : ℕ} (hd : 1 < d) (hDim : Fintype.card I = d + 1) {l u a b : ℝ}
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | f x ∈ Icc l u ∧ mfderiv (Model (I → ℝ)) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | f x ∈ Icc l u ∧ mfderiv (Model (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, f x ∈ Icc l u → mfderiv (Model (I → ℝ)) R f x = 0 →
      HasPSCMorseChart (I := I) f x d ∨ HasMinimumMorseChart (I := I) f x d)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a < b)
    (hRa : ∀ p, f p = a → mfderiv (Model (I → ℝ)) R f p ≠ 0)
    (hRb : ∀ p, f p = b → mfderiv (Model (I → ℝ)) R f p ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  apply psc_of_compact_morseBand_of_isolated_crossings f hf hDim hK hDistinct hFinite ?_
    ha hb hab hRa hRb A B
  intro p hp hc
  rcases hMorse p hp hc with h | h
  · exact h.exists_isolated_psc_crossings hf
  · exact h.exists_isolated_psc_crossings hf hd hDim

end

end Uniruledness.AbelianCover
