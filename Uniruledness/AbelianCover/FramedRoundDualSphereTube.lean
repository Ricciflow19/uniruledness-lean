import Uniruledness.AbelianCover.SmoothFramedRoundDualSphere
import Uniruledness.AbelianCover.InteriorFramedSphereTube

/-! The marked framed dual sphere has an actual smooth normal
tube in the surgery result. -/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology.Homotopy

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev H (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι J : Type} [Finite ι] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [TopologicalSpace Y] [T2Space M] [SimplyConnectedSpace M]
  [LocallyPathConnectedSpace M] [T2Space Y] [CompactSpace Y] [Nonempty Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (H n) ∞ M]
  [ChartedSpace (Euc (n + 2)) Y] [IsManifold (H n) ∞ Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

private abbrev Coord := EuclideanSpace ℝ J
private abbrev S₂ := sphere (0 : Euc 3) 1
local instance framedRoundDualTubeDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- The framed marked dual sphere admits a genuine smooth framed
normal tube, retaining its cap-plane formula and unique belt
intersection on the zero section. -/
theorem exists_framed_round_dual_sphere_tube
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hOdd : HasUnframedTangentSphere (V := Euc (n + 2)) (W := M) J)
    (hDim : finrank ℝ (Euc (n + 2)) = Fintype.card J)
    (hJ : 3 ≤ Fintype.card J) (u : sphere (0 : Coord (J := J)) 1)
    (hn : 3 ≤ n) (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (i : ι) (q : Sphere n) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ (R : ℝ) (T : OpenPartialHomeomorph (S₂ × Euc n) Y) (p : S₂),
      0 < R ∧ T.source = univ ×ˢ ball (0 : Euc n) R ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Euc n)) (H n) ∞ T T.source ∧
      ContMDiffOn (H n) ((𝓡 2).prod 𝓘(ℝ, Euc n)) ∞ T.symm T.target ∧
      (let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
       T (E ((0 : ℂ) : OnePoint ℂ), 0) = S.beltSphere (ha.trans hab) i q ∧
       (∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
        T (E (z : OnePoint ℂ), 0) = S.capNormalDisk i q
          ⟨(r / (5 / 2) : ℝ) • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (ha.trans har) (by norm_num : 0 < (5 / 2 : ℝ)))]
            exact (show r / (5 / 2 : ℝ) * ‖z‖ < r by nlinarith [ha.trans har]).trans hrb)⟩) ∧
       ∀ j z v, T (z, 0) = S.beltSphere (ha.trans hab) j v →
        j = i ∧ z = E ((0 : ℂ) : OnePoint ℂ) ∧ v = q) := by
  obtain ⟨m, e, F, p, v, he, _, heImm, hv, hSpan, hSm, hEmb, hImm, hZero, hLocal, hUnique⟩ :=
    S.exists_smooth_round_framed_dual_sphere hOdd hDim hJ u hn ha hab hRad hDisj hRadius hBelow hOff i q har hrb
  have hCard : Fintype.card (Fin (n + 2)) = Fintype.card J := by
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hDim
  let reindex : Fin (n + 2) ≃ J := Fintype.equivOfCardEq hCard
  let v' : C(S₂, Fin (n + 2) → Euc m) := ⟨fun z k => v z (reindex k),
    continuous_pi fun k => (continuous_apply (reindex k)).comp v.continuous⟩
  have hV (z : S₂) : Orthonormal ℝ (v' z) := (hv z).comp reindex reindex.injective
  let G (z : Y) := (mvfderiv (H n) e z).toLinearMap
  have hG : Continuous (fun w : TangentBundle (H n) Y => G w.proj w.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Euc m)).continuous.comp
      (he.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)))
  have hSpan' (z : S₂) : Submodule.span ℝ (range (v' z)) = (G (F z)).range := by
    change Submodule.span ℝ (range (v z ∘ reindex)) = _
    rw [range_comp, Equiv.range_eq_univ, image_univ]
    exact hSpan z
  have hInside (z : S₂) : F z ∈ (H n).interior Y := by
    change extChartAt (H n) (F z) (F z) ∈ _root_.interior (range (H n))
    rw [ModelWithCorners.range_eq_univ, interior_univ]
    exact mem_univ _
  obtain ⟨R, hR, T, hSrc, hCore, _, hT, hTi⟩ :=
    interiorSphereEmbedding_exists_framed_normal_tube (H n) hn
      (by rw [finrank_euclideanSpace_fin]; omega) p F hInside hSm hEmb.injective hImm
      G hG heImm v' hV hSpan'
  refine ⟨R, T, p, hR, hSrc, hT, hTi, ?_, ?_, ?_⟩
  · rw [hCore]
    exact hZero
  · intro z hz
    rw [hCore]
    exact hLocal z hz
  · intro j z w h
    rw [hCore] at h
    exact hUnique j z w h

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
