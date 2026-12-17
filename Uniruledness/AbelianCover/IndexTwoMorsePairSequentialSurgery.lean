import Uniruledness.AbelianCover.AdjacentIndexTwoSurgeryPair
import Uniruledness.AbelianCover.IndexTwoMorsePairFramedCover
import Uniruledness.AbelianCover.OrientedCircleSurgeryCap
import Uniruledness.AbelianCover.PositiveJacobianInterior

/-! The regular levels of the actual common Morse crossing are also
related by two successive framed circle surgeries. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev W := Euc 6
private abbrev V := Euc 5
private abbrev Q := sphere (0 : V) 1
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M] [NormalSpace M] [SigmaCompactSpace M]

/-- The actual common crossing is two successive operations on the
two actual lower framed tubes, with the original cap coordinates
on the actual upper level. -/
def HasIndexTwoMorsePairSequentialSurgery (f : M → ℝ) (p : Bool → M) (c : ℝ) (maxHalfWidth : ℝ := 1) : Prop :=
  ∃ (t : ℝ) (ht : 0 < t) (_ : t < maxHalfWidth) (A : RegularLevelAtlas (I := I) f (c - t) 6)
    (B : RegularLevelAtlas (I := I) f (c + t) 6),
    let X := {x // f x = c - t}
    let Y := {x // f x = c + t}
    letI := A.chartedSpace
    letI := B.chartedSpace
    letI := A.isManifold
    letI := B.isManifold
    letI := realLinearChartedSpace (M := X) levCoordinates
    letI := realLinearChartedSpace (M := Y) levCoordinates
    letI := realLinearChartedSpace_isManifold (M := X) (n := ∞) levCoordinates
    letI := realLinearChartedSpace_isManifold (M := Y) (n := ∞) levCoordinates
    (PositiveJacobianAtlas (J (I → ℝ)) M →
      PositiveJacobianAtlas (J W) X ∧ PositiveJacobianAtlas (J W) Y) ∧
    ∃ (T : Bool → FramedInteriorCircleTube (J W) X 5)
      (e₀ : Bool → OpenPartialHomeomorph M (ℂ × V)),
      Disjoint (T false).tube.target (T true).tube.target ∧
      (∀ i, p i ∈ (e₀ i).source ∧ e₀ i (p i) = 0 ∧
        (∀ x ∈ (e₀ i).source, f x = c + quadraticMorseFunction (e₀ i x)) ∧
        (∀ z ∈ (T i).tube.source, ((T i).tube z).val =
          (e₀ i).symm (negativeQuadraticMorseLevel t ht z).val)) ∧
      ∃ (a b : ℝ) (ha : 0 < a) (hab : a < b),
        (∀ i, b < (T i).radius) ∧
        ∃ (ρ : X → ℝ) (hρ : Continuous ρ),
          (∀ p v, ‖v‖ ≤ b → ρ ((T false).tube (p, v)) = ‖v‖) ∧
          (ρ ⁻¹' Iio b = (T false).tube '' (univ ×ˢ ball (0 : V) b)) ∧
          let K := circleSurgeryCap 4 b
          letI := circleSurgeryCapEuclideanChartedSpace 4 b
          letI := circleSurgeryCap_isManifold 4 b
          let U₁ : Opens X := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
          ∃ (e₁ : OpenPartialHomeomorph U₁ K) (he₁ : ContMDiffOn (J W) (J W) ∞ e₁ e₁.source)
            (hei₁ : ContMDiffOn (J W) (J W) ∞ e₁.symm e₁.target),
            letI := openOverlapChartedSpace (E := W) e₁
            letI := openOverlapGlue_isManifold e₁ he₁ hei₁
            CompactSpace (OpenOverlapGlue e₁) ∧ T2Space (OpenOverlapGlue e₁) ∧
            e₁.source = {x | ρ x.val < b} ∧ e₁.target = {y | a < ‖y.val.1‖} ∧
            (∀ x y, x ∈ e₁.source ∧ e₁ x = y ↔ FramedCircleAnnulusRel (T false) a b x.val y.val) ∧
            (PositiveJacobianAtlas (J (I → ℝ)) M →
              let chart₀ := openOverlapChartedSpace (E := W) e₁
              ∃ cap : ChartedSpace W K,
                letI := cap
                let chart := openOverlapChartedSpace (E := W) e₁
                letI := chart
                ∃ (_ : IsManifold (J W) ∞ K) (_ : IsManifold (J W) ∞ (OpenOverlapGlue e₁)),
                  PositiveJacobianAtlas (J W) (OpenOverlapGlue e₁) ∧
                  ∃ D : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (J W) (J W)
                    (OpenOverlapGlue e₁) _ chart₀ (OpenOverlapGlue e₁) _ chart ∞,
                    ∀ z, D z = z) ∧
            ∃ (T' : FramedInteriorCircleTube (J W) (OpenOverlapGlue e₁) 5)
              (σ : OpenOverlapGlue e₁ → ℝ) (hσ : Continuous σ)
              (hRetain : ∀ y : K, σ (openOverlapGlueInr e₁ y) = b),
              T'.radius = (T true).radius ∧
              (∀ p v, ‖v‖ ≤ b → σ (T'.tube (p, v)) = ‖v‖) ∧
              (σ ⁻¹' Iio b = T'.tube '' (univ ×ˢ ball (0 : V) b)) ∧
              (∀ z ∈ (T true).tube.source, ∃ x : U₁,
                x.val = (T true).tube z ∧ T'.tube z = openOverlapGlueInl e₁ x) ∧
              let U₂ : Opens (OpenOverlapGlue e₁) := ⟨{x | a < σ x}, isOpen_lt continuous_const hσ⟩
              ∃ (e₂ : OpenPartialHomeomorph U₂ K) (he₂ : ContMDiffOn (J W) (J W) ∞ e₂ e₂.source)
                (hei₂ : ContMDiffOn (J W) (J W) ∞ e₂.symm e₂.target),
                letI := openOverlapChartedSpace (E := W) e₂
                letI := openOverlapGlue_isManifold e₂ he₂ hei₂
                e₂.source = {x | σ x.val < b} ∧ e₂.target = {y | a < ‖y.val.1‖} ∧
                (∀ x y, x ∈ e₂.source ∧ e₂ x = y ↔ FramedCircleAnnulusRel T' a b x.val y.val) ∧
                ∃ D : OpenOverlapGlue e₂ ≃ₘ^∞⟮J W, J W⟯ Y,
                  (∀ y : K, let z : U₂ := ⟨openOverlapGlueInr e₁ y, by
                      change a < σ (openOverlapGlueInr e₁ y)
                      rw [hRetain]
                      exact hab⟩;
                    (D (openOverlapGlueInl e₂ z)).val =
                      (e₀ false).symm (positiveQuadraticMorseLevel t ht y.val).val) ∧
                  ∀ y : K, (D (openOverlapGlueInr e₂ y)).val =
                    (e₀ true).symm (positiveQuadraticMorseLevel t ht y.val).val

set_option maxHeartbeats 24000000 in
set_option synthInstance.maxHeartbeats 300000 in
omit [NormalSpace M] [SigmaCompactSpace M] in
/-- Realize the actual common level crossing by surgery on the
first actual attaching circle followed by surgery on the transferred
second tube. The regular upper level records both actual cap charts. -/
theorem HasIndexTwoMorsePairFramedCover.exists_sequentialSurgery
    {f : M → ℝ} {p : Bool → M} {c maxHalfWidth : ℝ}
    (h : HasIndexTwoMorsePairFramedCover (I := I) f p c maxHalfWidth)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) :
    HasIndexTwoMorsePairSequentialSurgery (I := I) f p c maxHalfWidth := by
  obtain ⟨t, ht, htMax, A, B, hPos, T, e₀, hDisj, hActual, a, b, ha, hab, hRad, ρ, hρ, hCut, S, hS₁, hS₂⟩ := h
  let X := {x // f x = c - t}
  let Y := {x // f x = c + t}
  let := A.chartedSpace
  let := B.chartedSpace
  let := A.isManifold
  let := B.isManifold
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) levCoordinates
  let : CompactSpace X := isCompact_iff_compactSpace.mp (by
    simpa only [Icc_self] using hCompact (c - t) (c - t))
  let q₀ : Q := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let K := circleSurgeryCap 4 b
  let := circleSurgeryCapEuclideanChartedSpace 4 b
  let := circleSurgeryCap_isManifold 4 b
  obtain ⟨e₁, he₁, hei₁, hC₁, hT₁, hES₁, hET₁, hGraph₁, T', σ, hσ, hR', hRad', hCut', hCoords, _, hKeep,
    e₂, he₂, hei₂, _, _, hES₂, hET₂, hGraph₂, S', _, hFirst, hSecond⟩ :=
    exists_sequential_framedCircleSurgeries_pairCover (T false) (T true) hDisj q₀ ha hab
      (hRad false) (hRad true) (ρ false) (ρ true) (hρ false) (hρ true)
      (hCut false).1 (hCut true).1 ((hCut false).2.1 b le_rfl) (hCut true).2.1 (hCut true).2.2
  let := openOverlapChartedSpace (E := W) e₁
  let := openOverlapGlue_isManifold e₁ he₁ hei₁
  let := openOverlapChartedSpace (E := W) e₂
  let := openOverlapGlue_isManifold e₂ he₂ hei₂
  let U := circlePairSurgeryExterior a (hρ false) (hρ true)
  let : Nonempty K := ⟨⟨(0, q₀), show ‖(0 : ℂ)‖ < b from by simpa using ha.trans hab⟩⟩
  let : Nonempty U := by
    let d := (a + b) / 2
    have hd₁ : a < d := by dsimp [d]; linarith
    have hd₂ : d < b := by dsimp [d]; linarith
    have hd₀ := ha.trans hd₁
    let z : Circle × V := (1, d • q₀.val)
    have hNorm : ‖z.2‖ = d := by
      change ‖d • q₀.val‖ = d
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd₀, mem_sphere_zero_iff_norm.mp q₀.property, mul_one]
    have hz : z ∈ (T false).tube.source := by
      rw [(T false).tube_source]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hd₂.trans (hRad false)))⟩
    let x := (T false).tube z
    have hOff : x ∉ (T true).tube.target :=
      fun hx => Set.disjoint_left.mp hDisj ((T false).tube.map_source hz) hx
    have h₁ : ρ false x = d := ((hCut false).1 z.1 z.2 (hNorm.trans_le hd₂.le)).trans hNorm
    have h₂ : ρ true x = b := (hCut true).2.2 hOff
    exact ⟨⟨x, h₁.symm ▸ hd₁, h₂.symm ▸ hab⟩⟩
  obtain ⟨D, _, hD₁, hD₂⟩ := S'.exists_diffeomorph S
  refine ⟨t, ht, htMax, A, B, hPos, T, e₀, hDisj, hActual, a, b, ha, hab, hRad, ρ false, hρ false,
    (hCut false).1, (hCut false).2.1 b le_rfl, e₁, he₁, hei₁, hC₁, hT₁, hES₁, hET₁, hGraph₁,
    fun hO => exists_oriented_circleSurgery_glue_atlas (by decide : 0 < 4)
      (positiveJacobianAtlas_opens (hPos hO).1 _) ha hab q₀ e₁ hET₁ he₁ hei₁, T', σ, hσ, hKeep, hR', hRad', hCut', hCoords,
    e₂, he₂, hei₂, hES₂, hET₂, hGraph₂, D, ?_, ?_⟩
  · intro y
    dsimp only
    rw [← hFirst y, hD₁]
    exact hS₁ y
  · intro y
    rw [← hSecond, hD₂]
    exact hS₂ y

set_option maxHeartbeats 22000000 in
/-- Coalesce two adjacent index-two critical values and realize the
resulting Morse crossing by the two actual sequential framed circle
surgeries. The other critical values and all Hessians are preserved. -/
theorem exists_sequential_level_surgery_of_adjacent_index_two_pair [ConnectedSpace M]
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7)
    {p q : {x : M // mfderiv (J (I → ℝ)) R f x = 0}}
    (hpq : f p.val < f q.val)
    (hAdjacent : ∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, f x.val ∉ Ioo (f p.val) (f q.val))
    (hpIndex : morseCriticalIndex (I := I) f p.val = 2)
    (hqIndex : morseCriticalIndex (I := I) f q.val = 2) :
    ∃ g : M → ℝ, ContMDiff (J (I → ℝ)) R ∞ g ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = f p.val ∧
      {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} ∧
      (∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, x ≠ q → g x.val = f x.val) ∧
      (∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0},
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
      HasIndexTwoMorsePairSequentialSurgery (I := I) g (fun i : Bool => if i then q.val else p.val)
        (f p.val) := by
  obtain ⟨g, hg, hCg, hgP, hgQ, hgCrit, hgOther, hgHess, hS⟩ :=
    exists_common_level_surgery_of_adjacent_index_two_pair f hf hCompact hFin hInj hMorse
      hDim hpq hAdjacent hpIndex hqIndex
  exact ⟨g, hg, hCg, hgP, hgQ, hgCrit, hgOther, hgHess, hS.exists_framedPairCover.exists_sequentialSurgery hCg⟩

end

end Uniruledness.AbelianCover
