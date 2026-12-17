import Uniruledness.AbelianCover.ProductPrimitivePartitionCorrections

/-!
# Global primitives assembled from normalized local product primitives
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [Fintype J]

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((a i).symm.trans (a j)) x

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}

local notation "P" => holomorphicProductCharts c d
private abbrev Form₁ := (E × F) [⋀^Fin 1]→L[ℝ] ℝ

set_option maxHeartbeats 26000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalized local primitives glue to a global primitive using a
smooth finite partition subordinate to the right factor charts. -/
theorem productClosedTwoForm_exact_of_normalizedPrimitives
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
    (hc : ∀ i k x, x ∈ ((c i).symm.trans (c k)).source → AnalyticAt ℂ ((c i).symm.trans (c k)) x)
    (hd : ∀ j l y, y ∈ ((d j).symm.trans (d l)).source → AnalyticAt ℂ ((d j).symm.trans (d l)) y)
    (η : closedChartTwoForms P (A P)) (o : M)
    (α : ∀ j, NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o))
    (ρ : J → N → ℝ) (hSupp : ∀ k, tsupport (ρ k) ⊆ (d k).source)
    (hSum : ∀ q, ∑ k, ρ k q = 1)
    (hρ : ∀ j k, ContDiffOn ℝ ∞ (fun y => ρ k ((d j).symm y)) (d j).target) :
    η ∈ exactChartTwoForms P (A P) := by
  classical
  obtain ⟨g⟩ := exists_normalizedProductOverlapPotentials hs hc hd α
  let G (a : I × J) (z : E × F) :=
    productPrimitivePartitionCorrection g ρ a.2 ((P a).symm z)
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let D (a : I × J) (z : E × F) := L (fderiv ℝ (G a) z)
  let β (a : I × J) (z : E × F) := (α a.2).form a.1 z - D a z
  have hG (a : I × J) : ContDiffOn ℝ ∞ (G a) (P a).target :=
    productPrimitivePartitionCorrection_contDiffOn g ρ hSupp hρ a.1 a.2
  have hD (a : I × J) : ContDiffOn ℝ ∞ (D a) (P a).target := by
    intro z hz
    have h := ((hG a).contDiffAt ((P a).open_target.mem_nhds hz)).fderiv_right
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    exact (L.contDiff.contDiffAt.comp z h).contDiffWithinAt
  refine ⟨⟨β, ⟨fun a => ((α a.2).smooth a.1).sub (hD a), ?_⟩⟩, ?_⟩
  · rintro ⟨i, j⟩ ⟨l, k⟩ z hz
    let C := (c i).symm.trans (c l)
    let U := (d j).symm.trans (d k)
    let T := (P (i, j)).symm.trans (P (l, k))
    let V := productRightCoordinateMap U (E := E)
    let H := ((fderiv ℂ C z.1).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)
    let R := (ContinuousLinearMap.id ℝ E).prodMap ((fderiv ℂ U z.2).restrictScalars ℝ)
    let Q := (fderiv ℂ T z).restrictScalars ℝ
    let W (w : E × F) := g.potential j k ((c i).symm w.1, w.2)
    have hX : z.1 ∈ C.source := ⟨hz.1.1, hz.2.1⟩
    have hY : z.2 ∈ U.source := ⟨hz.1.2, hz.2.2⟩
    have hT : z ∈ T.source := hz
    have hTo : T z ∈ (P (l, k)).target := (P (l, k)).map_source hz.2
    have hRealD : HasFDerivAt T Q z :=
      (holomorphicProductCharts_transition_analyticAt c d hc hd _ _ _ hz).differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hReal : fderiv ℝ T z = Q := hRealD.fderiv
    have hBlock := (productTransition_hasFDerivAt (c := c) (d := d) i l j k z
      (hc i l z.1 hX) (hd j k z.2 hY)).fderiv
    have hQ : Q = H.comp R := by
      rw [← hReal, hBlock]
      apply ContinuousLinearMap.ext
      intro w
      rfl
    have hAc : (α k).form i (V z) = ((α k).form l (T z)).compContinuousLinearMap H :=
      (α k).compatible i l z.1 hX (U z.2) ((d k).map_source hY.2)
    have hRight : productRightCoordinateFormPullback U ((α k).form i) z =
        ((α k).form l (T z)).compContinuousLinearMap Q := by
      change ((α k).form i (V z)).compContinuousLinearMap (fderiv ℝ V z) = _
      rw [hAc, (productRightCoordinateMap_hasFDerivAt (hd j k z.2 hY)).fderiv, hQ]
      rfl
    have hWForm : L (fderiv ℝ W z) =
        (α j).form i z - ((α k).form l (T z)).compContinuousLinearMap Q := by
      have h := g.differential j k i z (show z ∈ (c i).target ×ˢ U.source from ⟨hX.1, hY⟩)
      change L (fderiv ℝ W z) = _ at h
      exact h.trans (congrArg ((α j).form i z - ·) hRight)
    have hNear : G (i, j) =ᶠ[𝓝 z] (G (l, k) ∘ T) + W := by
      filter_upwards [T.open_source.eventually_mem hT] with w hw
      let p := (P (i, j)).symm w
      have hInv : (P (l, k)).symm (T w) = p := (P (l, k)).left_inv hw.2
      have hJ : p.2 ∈ (d j).source := (d j).map_target hw.1.2
      have hK : p.2 ∈ (d k).source := hw.2.2
      have hVal := productPrimitivePartitionCorrection_sub g ρ hs hd hSupp hSum j k p.1 p.2 hJ hK
      have hy : d j p.2 = w.2 := (d j).right_inv hw.1.2
      change productPrimitivePartitionCorrection g ρ j p =
        productPrimitivePartitionCorrection g ρ k ((P (l, k)).symm (T w)) +
          g.potential j k (p.1, w.2)
      rw [hInv]
      rw [hy] at hVal
      linarith
    have hGK := ((hG (l, k)).contDiffAt ((P (l, k)).open_target.mem_nhds hTo)).differentiableAt (by simp)
    have hWD := ((g.smooth j k i).contDiffAt (((c i).open_target.prod U.open_source).mem_nhds
      (show z ∈ (c i).target ×ˢ U.source from ⟨hX.1, hY⟩))).differentiableAt (by simp)
    have hGrad := hNear.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_add (hGK.comp z hRealD.differentiableAt) hWD,
      fderiv_comp z hGK hRealD.differentiableAt, hReal] at hGrad
    have hForm : D (i, j) z = (D (l, k) (T z)).compContinuousLinearMap Q + L (fderiv ℝ W z) := by
      change L (fderiv ℝ (G (i, j)) z) = _
      rw [hGrad, L.map_add]
      rfl
    let LQ : Form₁ (E := E) (F := F) →ₗ[ℝ] Form₁ (E := E) (F := F) :=
      compContinuousLinearMapₗ Q
    have hSub : ((α k).form l (T z) - D (l, k) (T z)).compContinuousLinearMap Q =
        ((α k).form l (T z)).compContinuousLinearMap Q - (D (l, k) (T z)).compContinuousLinearMap Q :=
      LQ.map_sub _ _
    change (α j).form i z - D (i, j) z =
      ((α k).form l (T z) - D (l, k) (T z)).compContinuousLinearMap Q
    rw [hSub, hForm, hWForm]
    abel
  · intro a z hz
    have hα := (((α a.2).smooth a.1).contDiffAt ((P a).open_target.mem_nhds hz)).differentiableAt (by simp)
    have hDz := ((hD a).contDiffAt ((P a).open_target.mem_nhds hz)).differentiableAt (by simp)
    have hβ : β a = (α a.2).form a.1 + (-1 : ℝ) • D a := by
      funext w
      change (α a.2).form a.1 w - D a w = (α a.2).form a.1 w + (-1 : ℝ) • D a w
      exact (sub_eq_add_neg _ _).trans (congrArg ((α a.2).form a.1 w + ·) (neg_one_smul ℝ (D a w)).symm)
    have hGrad : extDeriv (D a) z = 0 := coordinateDifferential_closed
      (((hG a).contDiffAt ((P a).open_target.mem_nhds hz)).of_le (by simp))
    change η.val a z = extDeriv (β a) z
    rw [hβ, extDeriv_add hα (hDz.const_smul (-1 : ℝ)), extDeriv_smul, hGrad, smul_zero, add_zero]
    exact ((α a.2).exactness a.1 z hz).symm

end

end Uniruledness.AbelianCover
