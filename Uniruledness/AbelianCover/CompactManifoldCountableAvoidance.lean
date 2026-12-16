import Uniruledness.AbelianCover.CompactManifoldEuclideanRetraction
import Uniruledness.AbelianCover.ParametricTransverseIntersections
import Mathlib.Geometry.Manifold.SmoothApprox

/-! A continuous map from a compact region in coordinates can
be approximated by a map avoiding countably many smooth
images of sufficiently small dimensions. The homotopy stays
in prescribed open regions on two compact subsets. -/

namespace Uniruledness.AbelianCover

open Function MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D F M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 9500000 in
/-- Approximate a map on a compact coordinate domain by a
smooth map avoiding all the prescribed lower-dimensional
images. The homotopy respects both open image constraints. -/
theorem exists_smooth_homotopy_avoiding_countable_images
    (f : C(D, M)) {K L : Set D} (hK : IsCompact K) (hL : IsCompact L)
    {G H : Set M} (hG : IsOpen G) (hH : IsOpen H) (hKG : MapsTo f K G) (hLH : MapsTo f L H)
    {ι : Type} [Countable ι] (n : ι → ℕ) (B : ∀ i, Opens (Euc (n i)))
    (j : ∀ i, B i → M) (hj : ∀ i, ContMDiff (Model (Euc (n i))) (Model F) ∞ (j i))
    (hDim : ∀ i, finrank ℝ D + n i < finrank ℝ F) :
    ∃ (g : D → M) (A : C(↥unitInterval × K, M)),
      ContMDiffOn (Model D) (Model F) ∞ g K ∧
      (∀ x : K, ∀ i y, g x.val ≠ j i y) ∧
      (∀ x : K, A (0, x) = f x.val ∧ A (1, x) = g x.val) ∧
      (∀ t x, A (t, x) ∈ G) ∧ ∀ t (x : K), x.val ∈ L → A (t, x) ∈ H := by
  obtain ⟨m, e, V, r, _, _, hV, hImage, hr, hRet, hSub⟩ :=
    exists_euclidean_submersive_retraction_of_compact_manifold (F := F) (M := M)
  let E := Euc m
  let z := e.comp f
  let P (q : D × E) := z q.1 + q.2
  have hP : Continuous P := (z.continuous.comp continuous_fst).add continuous_snd
  have hTube (S : Set D) (hS : IsCompact S) (J : Set M) (hJ : IsOpen J) (hSJ : MapsTo f S J) :
      ∃ (O : Set D) (ρ : ℝ), IsOpen O ∧ S ⊆ O ∧ 0 < ρ ∧
        ∀ x ∈ O, ∀ p ∈ ball (0 : E) ρ, z x + p ∈ V ∩ r ⁻¹' J := by
    let W := V ∩ r ⁻¹' J
    have hW : IsOpen W := hr.continuousOn.isOpen_inter_preimage hV hJ
    have hS0 : S ×ˢ ({0} : Set E) ⊆ P ⁻¹' W := by
      rintro ⟨x, p⟩ ⟨hx, hp⟩
      have hp' : p = 0 := hp
      subst p
      change z x + 0 ∈ W
      rw [add_zero]
      refine ⟨hImage (mem_range_self (f x)), ?_⟩
      change r (e (f x)) ∈ J
      rw [hRet]
      exact hSJ hx
    obtain ⟨O, C, hO, hC, hSO, h0, hOC⟩ :=
      generalized_tube_lemma hS isCompact_singleton (hW.preimage hP) hS0
    obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (hC.mem_nhds (h0 (mem_singleton _)))
    refine ⟨O, ρ, hO, hSO, hρ, ?_⟩
    intro x hx p hp
    have hPair : (x, p) ∈ O ×ˢ C := ⟨hx, hBall hp⟩
    exact hOC hPair
  obtain ⟨O, ρ, hO, hKO, hρ, hTubeG⟩ := hTube K hK G hG hKG
  obtain ⟨O', η, _, hLO, hη, hTubeH⟩ := hTube L hL H hH hLH
  let δ := min ρ η / 2
  have hδ : 0 < δ := half_pos (lt_min hρ hη)
  let U := ball (0 : E) δ
  obtain ⟨q, hq, hNear, _⟩ := z.continuous.exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const (y := δ)) (fun _ => hδ)
  have hLen (x : D) {a : E} (ha : a ∈ U) : ‖q x + a - z x‖ < min ρ η := by
    have hx : ‖q x - z x‖ < δ := by simpa only [dist_eq_norm] using hNear x
    have ha' : ‖a‖ < δ := mem_ball_zero_iff.mp ha
    rw [show q x + a - z x = (q x - z x) + a by abel]
    exact (norm_add_le _ _).trans_lt (by dsimp [δ] at hx ha'; linarith)
  let X : Opens D := ⟨O, hO⟩
  let T (a : E) (x : X) := r (q x.val + a)
  have hTU (a : E) (ha : a ∈ U) (x : X) : q x.val + a ∈ V := by
    let p := q x.val + a - z x.val
    have hp : p ∈ ball (0 : E) ρ := mem_ball_zero_iff.mpr ((hLen x.val ha).trans_le (min_le_left _ _))
    have h := (hTubeG x.val x.property p hp).1
    rwa [show z x.val + p = q x.val + a by dsimp [p]; abel] at h
  have hT : ContMDiffOn ((Model E).prod (Model D)) (Model F) ∞ (uncurry T) (U ×ˢ (univ : Set X)) := by
    refine hr.comp (((hq.contMDiff.comp contMDiff_subtype_val).comp contMDiff_snd).add
      contMDiff_fst).contMDiffOn (fun z hz => ?_)
    exact hTU z.1 hz.1 z.2
  have hTSub (a : E) (ha : a ∈ U) (x : X) :
      Surjective (mfderiv (Model E) (Model F) (fun b => T b x) a) := by
    have hAdd : ContMDiff (Model E) (Model E) ∞ (fun b : E => q x.val + b) :=
      contMDiff_const.add contMDiff_id
    have hId : mfderiv (Model E) (Model E) (fun b : E => q x.val + b) a =
        ContinuousLinearMap.id ℝ E := by
      have hDer : fderiv ℝ (fun b : E => b) a = ContinuousLinearMap.id ℝ E := fderiv_id
      rw [mfderiv_eq_fderiv, fderiv_const_add, hDer]
      ext v
      rfl
    change Surjective (mfderiv (Model E) (Model F) (r ∘ fun b : E => q x.val + b) a)
    rw [mfderiv_comp a ((hr.contMDiffAt (hV.mem_nhds (hTU a ha x))).mdifferentiableAt (by simp))
      ((hAdd a).mdifferentiableAt (by simp)), hId]
    exact (hSub _ (hTU a ha x)).comp surjective_id
  let Bad (i : ι) := {a ∈ U | ∃ (x : X) (y : B i), T a x = j i y}
  have hBad (i : ι) : volume (Bad i) = 0 := by
    apply measure_intersection_parameters_eq_zero_of_finrank_lt volume T isOpen_ball hT (j i) (hj i)
      (fun a x _ ha _ => hTSub a ha x)
    simpa [Euc] using hDim i
  obtain ⟨a, ha, hAvoid⟩ : ∃ a ∈ U, a ∉ ⋃ i, Bad i := by
    by_contra! h
    have hμ : 0 < volume U := isOpen_ball.measure_pos volume ⟨0, mem_ball_self hδ⟩
    exact hμ.not_ge ((measure_iUnion_null hBad) ▸ measure_mono h)
  let g (x : D) := r (q x + a)
  let Lerp (s : ↥unitInterval × K) := z s.2.val + s.1.val • (q s.2.val + a - z s.2.val)
  have hLerp : Continuous Lerp :=
    (z.continuous.comp (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((((hq.continuous.comp (continuous_subtype_val.comp continuous_snd)).add continuous_const).sub
          (z.continuous.comp (continuous_subtype_val.comp continuous_snd)))))
  have hMargin (t : ↥unitInterval) (x : K) :
      ‖t.val • (q x.val + a - z x.val)‖ < min ρ η := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (hLen x.val ha)
  have hInG (s : ↥unitInterval × K) : Lerp s ∈ V ∩ r ⁻¹' G :=
    hTubeG s.2.val (hKO s.2.property) _ (mem_ball_zero_iff.mpr
      ((hMargin s.1 s.2).trans_le (min_le_left _ _)))
  let A : C(↥unitInterval × K, M) :=
    ⟨r ∘ Lerp, hr.continuousOn.comp_continuous hLerp (fun s => (hInG s).1)⟩
  refine ⟨g, A, ?_, ?_, ?_, fun t x => (hInG (t, x)).2, ?_⟩
  · exact hr.comp (hq.contMDiff.add contMDiff_const).contMDiffOn
      (fun x hx => hTU a ha ⟨x, hKO hx⟩)
  · intro x i y heq
    exact hAvoid (mem_iUnion.mpr ⟨i, ha, ⟨x.val, hKO x.property⟩, y, heq⟩)
  · intro x
    constructor
    · change r (z x.val + (0 : ℝ) • _) = f x.val
      rw [zero_smul, add_zero]
      exact hRet _
    · change r (z x.val + (1 : ℝ) • (q x.val + a - z x.val)) = g x.val
      rw [one_smul, show z x.val + (q x.val + a - z x.val) = q x.val + a by abel]
  · intro t x hx
    exact (hTubeH x.val (hLO hx) _ (mem_ball_zero_iff.mpr
      ((hMargin t x).trans_le (min_le_right _ _)))).2

end

end Uniruledness.AbelianCover
