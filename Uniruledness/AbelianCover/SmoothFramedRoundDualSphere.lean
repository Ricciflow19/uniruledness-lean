import Uniruledness.AbelianCover.FramedContinuousDualSphere
import Uniruledness.AbelianCover.GluedDualSphereHomotopy
import Uniruledness.AbelianCover.SmoothRoundDualSphere
import Uniruledness.AbelianCover.ProjectionSphereFreeHomotopy

/-! The marked dual sphere can be smoothed without changing its
full tangent framing class. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology TopologicalSpace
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
local instance framedRoundDualDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The marked smooth round dual two-sphere of a circle surgery
over a simply connected non-spin source can be chosen with a
continuous orthonormal frame of its ambient tangent ranges. -/
theorem exists_smooth_round_framed_dual_sphere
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
    ∃ (m : ℕ) (e : Y → Euc m) (F : C(S₂, Y)) (p : S₂) (v : C(S₂, J → Euc m)),
      ContMDiff (H n) 𝓘(ℝ, Euc m) ∞ e ∧ IsClosedEmbedding e ∧
      (∀ x, Injective (mfderiv (H n) 𝓘(ℝ, Euc m) e x)) ∧
      (∀ z, Orthonormal ℝ (v z)) ∧
      (∀ z, Submodule.span ℝ (range (v z)) = (mvfderiv (H n) e (F z)).toLinearMap.range) ∧
      ContMDiff (𝓡 2) (H n) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ z, Injective (mfderiv (𝓡 2) (H n) F z)) ∧
      (let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
       F (E ((0 : ℂ) : OnePoint ℂ)) = S.beltSphere (ha.trans hab) i q ∧
       (∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
        F (E (z : OnePoint ℂ)) = S.capNormalDisk i q
          ⟨(r / (5 / 2) : ℝ) • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (ha.trans har) (by norm_num : 0 < (5 / 2 : ℝ)))]
            exact (show r / (5 / 2 : ℝ) * ‖z‖ < r by nlinarith [ha.trans har]).trans hrb)⟩) ∧
       ∀ j z v, F z = S.beltSphere (ha.trans hab) j v →
        j = i ∧ z = E ((0 : ℂ) : OnePoint ℂ) ∧ v = q) := by
  obtain ⟨m, e, F, v, he, heEmb, heImm, hv, hSpan, hCap, _, hUnique⟩ :=
    S.exists_framed_continuous_dual_sphere hOdd hDim hJ u hn ha hab hRad hDisj hRadius hBelow hOff i q har hrb
  obtain ⟨g, hg, hEmb, hImm, hEq, hAvoid, hBelt, hHom⟩ :=
    S.exists_smooth_outer_disk_of_marked_dual_sphere hn (ha.trans hab) i q (ha.trans har) hrb F hCap hUnique
  obtain ⟨G, hGEmb, hLeft, hRight, hZero, hRightFull, hUniqueG⟩ :=
    S.exists_embedded_dual_sphere_of_outer_disk_with_full_right_mark (ha.trans hab) i q (ha.trans har) hrb
      F hCap g hg hEmb hEq hAvoid hBelt
  have hFG := S.glued_dual_sphere_homotopic i q (ha.trans har) hrb F G hCap g hg hLeft hRightFull hHom
  obtain ⟨P, hP⟩ := exists_based_tangent_projection_of_immersion (J := J) hDim e he heImm (F OnePoint.infty)
  obtain ⟨w, hw, hSpanG⟩ := projectionSphereFrame_of_homotopic P hFG v hv
    (fun z => (hSpan z).trans (hP _).symm)
  obtain ⟨R, p, hSm, hRemb, hRimm, hZeroR, hLocal, hUniqueR, hMark⟩ :=
    S.exists_smooth_round_dual_sphere_of_glued_mark (ha.trans hab) i q (ha.trans har) hrb
      G hGEmb g hg hImm hLeft hRight hZero hUniqueG
  let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
  let wR : C(S₂, J → Euc m) := w.comp ⟨E.symm, E.symm.continuous⟩
  refine ⟨m, e, R, p, wR, he, heEmb, heImm, fun z => hw (E.symm z), ?_,
    hSm, hRemb, hRimm, hZeroR, hLocal, hUniqueR⟩
  intro z
  have hRG : R z = G (E.symm z) := by
    have h := hMark (E.symm z)
    rw [E.apply_symm_apply] at h
    exact h
  change Submodule.span ℝ (range (w (E.symm z))) = _
  rw [hRG]
  exact (hSpanG _).trans (hP _)

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
