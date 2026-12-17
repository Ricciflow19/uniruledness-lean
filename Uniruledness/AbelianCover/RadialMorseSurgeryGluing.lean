import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.NativeSurgeryHandleCoordinateModel
import Uniruledness.AbelianCover.SurgeryRadialDiffeomorph
import Uniruledness.AbelianCover.MorseSurgeryTransition

/-! Recognize the upper Morse level in the rescaled normal surgery coordinates. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

universe u

variable {I J E V U P : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]
  [TopologicalSpace U] [ChartedSpace (I ⊕ Fin n → ℝ) U] [IsManifold 𝓘(ℝ, I ⊕ Fin n → ℝ) ∞ U]
  [TopologicalSpace P] [ChartedSpace (J → ℝ) P] [IsManifold 𝓘(ℝ, J → ℝ) ∞ P]

private abbrev Sphere (V : Type u) [NormedAddCommGroup V] := sphere (0 : V) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev SurgeryModel (I : Type u) [Fintype I] (n : ℕ) := Model (I ⊕ Fin n → ℝ)
private abbrev UpperModel (J : Type u) [Fintype J] := Model (J → ℝ)

set_option maxHeartbeats 6300000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- Attaching the rescaled PSC handle to the exterior gives the upper
Morse level when both embeddings realize the same attachment annulus. -/
theorem exists_radialMorseSurgeryGlue_diffeomorph
    (eDisk : (I → ℝ) ≃L[ℝ] E) {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (φ : ℝ → ℝ) (hφ : ∀ s > 0, 0 < φ s) (hMono : StrictMonoOn φ (Ioi 0))
    (G : E ≃ₘ^∞⟮Model E, Model E⟯ E) (hG₀ : G 0 = 0)
    (hGRay : ∀ (s : ℝ) (p : Sphere E), 0 < s → G (s • (p : E)) = φ s • (p : E))
    (e : OpenPartialHomeomorph U (nativeSurgeryHandleOpen (E := E) (V := V) b))
    (hET : e.target = {y | a < ‖y.1.1‖})
    (ρ : P → ℝ)
    (j : U → P) (hj : Injective j)
    (hjD : IsLocalDiffeomorph (SurgeryModel I n) (UpperModel J) ∞ j)
    (hjRange : range j = {x | morseSurgeryRadius t (φ a) < ρ x})
    (H : OpenPartialHomeomorph (E × Sphere V) P)
    (hHS : H.source = ball (0 : E) (φ b) ×ˢ univ)
    (hHT : H.target = {x | ρ x < morseSurgeryRadius t (φ b)})
    (hH : ContMDiffOn ((Model E).prod (𝓡 n)) (UpperModel J) ∞ H H.source)
    (hHi : ContMDiffOn (UpperModel J) ((Model E).prod (𝓡 n)) ∞ H.symm H.target)
    (hRadH : ∀ z ∈ H.source, ρ (H z) = morseSurgeryRadius t ‖z.1‖)
    (hAnn : ∀ x ∈ e.source, ∃ (s : ℝ) (p : Sphere E) (q : Sphere V),
      s ∈ Ioo a b ∧ (e x).1 = (s • (p : E), q) ∧ j x = H (φ s • (p : E), q)) :
    let K := nativeSurgeryHandleOpen (E := E) (V := V) b
    letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
    letI : ChartedSpace (I ⊕ Fin n → ℝ) K := realLinearChartedSpace (M := K) (nativeSurgeryHandleBasis eDisk n).symm
    ∀ (he : ContMDiffOn (SurgeryModel I n) (SurgeryModel I n) ∞ e e.source)
      (hei : ContMDiffOn (SurgeryModel I n) (SurgeryModel I n) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := I ⊕ Fin n → ℝ) e
      ∃ D : OpenOverlapGlue e ≃ₘ^∞⟮SurgeryModel I n, UpperModel J⟯ P,
        (∀ x, D (openOverlapGlueInl e x) = j x) ∧
        ∀ y : K, D (openOverlapGlueInr e y) = H (G y.1.1, y.1.2) := by
  let K := nativeSurgeryHandleOpen (E := E) (V := V) b
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
  let L := (nativeSurgeryHandleBasis eDisk n).symm
  let : ChartedSpace (I ⊕ Fin n → ℝ) K := realLinearChartedSpace (M := K) L
  let : IsManifold (SurgeryModel I n) ∞ K := realLinearChartedSpace_isManifold (M := K) (n := ∞) L
  intro K₀ he hei
  have hMono' := morseSurgeryRadius_strictMonoOn t
  have hA := hφ a ha
  have hB := hφ b (ha.trans hab)
  have hAB : φ a < φ b := hMono ha (ha.trans hab) hab
  have hGRay' (s : ℝ) (v : E) (hs : 0 < s) (hv : ‖v‖ = 1) :
      G (s • v) = φ s • v := hGRay s ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ hs
  have hImage : G '' ball (0 : E) b = ball (0 : E) (φ b) :=
    radialDiffeomorph_image_ball G φ hφ hMono hG₀ hGRay' (ha.trans hab)
  let F := G.prodCongr (Diffeomorph.refl (𝓡 n) (Sphere V) ∞)
  have hF (z : E × Sphere V) : F z = (G z.1, z.2) := rfl
  let k (y : K) := H (F y.1)
  have hIn (y : K) : F y.1 ∈ H.source := by
    rw [hHS, hF, ← hImage]
    exact ⟨mem_image_of_mem _ (mem_ball_zero_iff.mpr y.2), mem_univ _⟩
  have hk : Injective k := fun x y h => Subtype.ext (F.injective (H.injOn (hIn x) (hIn y) h))
  have hkRange : range k = H.target := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact H.map_source (hIn y)
    · intro hz
      have hw := H.map_target hz
      rw [hHS] at hw
      obtain ⟨v, hv, hEq⟩ := (hImage.symm ▸ hw.1 : (H.symm z).1 ∈ G '' ball (0 : E) b)
      let y : K := ⟨(v, (H.symm z).2), mem_ball_zero_iff.mp hv⟩
      refine ⟨y, ?_⟩
      change H (F y.1) = z
      rw [hF]
      have hPair : (G y.1.1, y.1.2) = H.symm z := Prod.ext hEq rfl
      rw [hPair, H.right_inv hz]
  have hkD : IsLocalDiffeomorph (SurgeryModel I n) (UpperModel J) ∞ k := by
    let Q := F.toPartialDiffeomorph.trans
      ({ toPartialEquiv := H.toPartialEquiv, open_source := H.open_source, open_target := H.open_target,
         contMDiffOn_toFun := hH, contMDiffOn_invFun := hHi } :
        PartialDiffeomorph ((Model E).prod (𝓡 n)) (UpperModel J) (E × Sphere V) P ∞)
    have hLoc : IsLocalDiffeomorph (Model (E × Euc n)) (UpperModel J) ∞ k := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact isLocalDiffeomorph_openPartialHomeomorph_on_opens Q.toOpenPartialHomeomorph
        Q.contMDiffOn_toFun Q.contMDiffOn_invFun K (fun y hy => ⟨mem_univ _, hIn ⟨y, hy⟩⟩)
    exact isLocalDiffeomorph_realLinearChartedSpace_source (N := P) (P := K) L k hLoc
  have hGlue (x : U) (hx : x ∈ e.source) : j x = k (e x) := by
    obtain ⟨s, p, q, hs, hy, hJ⟩ := hAnn x hx
    change j x = H (F (e x).1)
    rw [hF, hy, hGRay s p (ha.trans hs.1)]
    exact hJ
  have hRel (x : U) (y : K) : j x = k y ↔ x ∈ e.source ∧ e x = y := by
    constructor
    · intro h
      have hy : morseSurgeryRadius t (φ a) < ρ (k y) := by
        rw [← h]
        change j x ∈ {x | morseSurgeryRadius t (φ a) < ρ x}
        rw [← hjRange]
        exact mem_range_self x
      have hRad := hRadH (F y.1) (hIn y)
      change ρ (k y) = _ at hRad
      rw [hRad, hF] at hy
      have hG : φ a < ‖G y.1.1‖ := by
        by_contra! hle
        exact hy.not_ge (hMono'.monotoneOn (norm_nonneg _) hA.le hle)
      have hYa : a < ‖y.1.1‖ := by
        by_contra! hle
        by_cases hZero : y.1.1 = 0
        · rw [hZero, hG₀, norm_zero] at hG
          exact hA.not_gt hG
        · rw [radialMap_norm_of_ray G φ hφ hGRay' y.1.1 hZero] at hG
          exact hG.not_ge (hMono.monotoneOn (norm_pos_iff.mpr hZero) ha hle)
      have hyT : y ∈ e.target := hET.symm ▸ (show y ∈ {y | a < ‖y.1.1‖} from hYa)
      have hxE := e.map_target hyT
      have hEq := hGlue (e.symm y) hxE
      rw [e.right_inv hyT] at hEq
      rw [hj (h.trans hEq.symm)]
      exact ⟨hxE, e.right_inv hyT⟩
    · rintro ⟨hx, rfl⟩
      exact hGlue x hx
  obtain ⟨D, hDLeft, hDRight⟩ :=
    exists_openOverlapGlue_diffeomorph_of_open_cover e he hei j k hj hk hjD hkD hRel (by
      intro z
      rw [hjRange, hkRange, hHT]
      by_cases hz : morseSurgeryRadius t (φ a) < ρ z
      · exact Or.inl hz
      · exact Or.inr ((le_of_not_gt hz).trans_lt (hMono' hA.le hB.le hAB)))
  exact ⟨D, hDLeft, fun y => (hDRight y).trans (congrArg H (hF y.1))⟩

end

end Uniruledness.AbelianCover
