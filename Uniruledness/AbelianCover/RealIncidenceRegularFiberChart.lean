import Uniruledness.AbelianCover.RealIncidenceTransversality
import Uniruledness.AbelianCover.SmoothRegularFiberChart

/-!
# Smooth incidence charts preserving the interpolation parameter
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev J (d : Fin 4) := {j : Fin 4 // j ≠ d}
private abbrev R (d : Fin 4) := J d → ℝ
private abbrev S (d : Fin 4) := U × R d
private abbrev E (d : Fin 4) := ℝ × S d

/-- The combined level map records both interpolation parameter and incidence equations. -/
def realIncidenceLevelMap (i : MaximalChart) (d : Fin 4) (p : E d) : ℝ × R d :=
  (p.1, realIncidenceLocalEquation i d p.1 p.2)

private def realIncidenceLocalDomain (i : MaximalChart) (d : Fin 4) : Set (E d) :=
  {p | realToricBranchVector i p.2.1 d ≠ 0 ∧
    realHomogeneousCubicDeformation p.1 (realProjectiveChartVector d p.2.2) d ≠ 0}

private theorem realChartVector_contDiff (d : Fin 4) : ContDiff ℝ ∞ (realProjectiveChartVector d) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hk : k = d
  · simpa [realProjectiveChartVector, hk] using (contDiff_const : ContDiff ℝ ∞ (fun _ : R d => (1 : ℝ)))
  · simp only [realProjectiveChartVector, dite_eq_right hk]
    exact (ContinuousLinearMap.proj (⟨k, hk⟩ : J d) : (R d) →L[ℝ] ℝ).contDiff

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem homogeneousIncidence_contDiff (d : Fin 4) :
    ContDiff ℝ ∞ (fun p : E d => realHomogeneousCubicDeformation p.1 (realProjectiveChartVector d p.2.2)) := by
  let g (p : E d) : ℝ × (Fin 4 → ℝ) := (p.1, realProjectiveChartVector d p.2.2)
  let h (p : ℝ × (Fin 4 → ℝ)) : Fin 4 → ℝ := realHomogeneousCubicDeformation p.1 p.2
  have hP : ContDiff ℝ ∞ ((Prod.snd : S d → R d) ∘ (Prod.snd : E d → S d)) := contDiff_snd.comp contDiff_snd
  have hQ : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((realChartVector_contDiff d).comp hP)
  have hC : ContDiff ℝ ∞ h := realHomogeneousCubicDeformation_contDiff (I := Fin 4)
  have hD : ContDiff ℝ ∞ (h ∘ g) := hC.comp hQ
  exact hD

private theorem realIncidenceLocalDomain_isOpen (i : MaximalChart) (d : Fin 4) :
    IsOpen (realIncidenceLocalDomain i d) := by
  change IsOpen ({p : E d | realToricBranchVector i p.2.1 d ≠ 0} ∩
    {p : E d | realHomogeneousCubicDeformation p.1 (realProjectiveChartVector d p.2.2) d ≠ 0})
  apply IsOpen.inter
  · exact isOpen_ne_fun (((continuous_apply d).comp (realToricBranchVector_contDiff i).continuous).comp
      (continuous_fst.comp continuous_snd)) continuous_const
  · exact isOpen_ne_fun ((continuous_apply d).comp (homogeneousIncidence_contDiff d).continuous) continuous_const

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem realIncidenceLevelMap_contDiffOn (i : MaximalChart) (d : Fin 4) :
    ContDiffOn ℝ ∞ (realIncidenceLevelMap i d) (realIncidenceLocalDomain i d) := by
  intro p hp
  have hB : ContDiffAt ℝ ∞ (fun p : E d => realToricBranchRatios i d p.2.1) p :=
    (realToricBranchRatios_contDiffAt i d p.2.1 hp.1).comp p (contDiff_fst.comp contDiff_snd).contDiffAt
  have hA : ContDiffAt ℝ ∞ (fun p : E d => realProjectiveAffineCubic d p.1 p.2.2) p := by
    apply contDiffAt_pi.mpr
    intro j
    have hC (k : Fin 4) : ContDiffAt ℝ ∞ (fun v : E d => realHomogeneousCubicDeformation v.1 (realProjectiveChartVector d v.2.2) k) p :=
      (ContinuousLinearMap.proj k : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p (homogeneousIncidence_contDiff d).contDiffAt
    exact (hC j.val).div (hC d) hp.2
  exact (contDiff_fst.contDiffAt.prodMk (hA.sub hB)).contDiffWithinAt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
/-- The augmented parameter-and-equation map has a surjective derivative
at every point of the actual real incidence equation. -/
theorem realIncidenceLevelMap_fderiv_surjective (i : MaximalChart) (d : Fin 4)
    (t : ℝ) (ht : t ∈ Icc 0 1) (z : U) (u : R d) (hd : realToricBranchVector i z d ≠ 0)
    (hSol : realProjectiveAffineCubic d t u = realToricBranchRatios i d z) :
    Surjective (fderiv ℝ (realIncidenceLevelMap i d) (t, z, u)) := by
  let p : E d := (t, z, u)
  let H (p : E d) := realIncidenceLocalEquation i d p.1 p.2
  let D := fderiv ℝ H p
  let A := fderiv ℝ (realIncidenceLocalEquation i d t) (z, u)
  have hH : HasFDerivAt H D p :=
    ((realIncidenceLocalEquation_contDiffAt i d t ht z u hd).differentiableAt (by simp)).hasFDerivAt
  let K : S d →L[ℝ] E d := (0 : S d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (S d))
  have hK : HasFDerivAt (fun w : S d => (t, w)) K (z, u) :=
    (hasFDerivAt_const (c := t) (z, u)).prodMk (hasFDerivAt_id (z, u))
  have hComp := hH.comp (z, u) hK
  have hEq : D.comp K = A := by
    change HasFDerivAt (realIncidenceLocalEquation i d t) (D.comp K) (z, u) at hComp
    exact hComp.fderiv.symm
  have hDG : HasFDerivAt (realIncidenceLevelMap i d)
      ((ContinuousLinearMap.fst ℝ ℝ (S d)).prod D) p :=
    (ContinuousLinearMap.fst ℝ ℝ (S d)).hasFDerivAt.prodMk hH
  change Surjective (fderiv ℝ (realIncidenceLevelMap i d) p)
  rw [hDG.fderiv]
  rintro ⟨a, b⟩
  obtain ⟨w, hw⟩ := realIncidenceLocalEquation_spatial_fderiv_surjective i d t ht z u hd hSol (b - D (a, 0))
  have hw' : D (0, w) = b - D (a, 0) := by
    have h := DFunLike.congr_fun hEq w
    change D (0, w) = A w at h
    exact h.trans hw
  refine ⟨(a, w), Prod.ext rfl ?_⟩
  change D (a, w) = b
  rw [show (a, w) = (a, 0) + (0, w) from Prod.ext (by simp) (by simp), map_add, hw']
  abel

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8000000 in
/-- Every real incidence point has a smooth ambient chart whose first four
coordinates are exactly the parameter and the three incidence equations. -/
theorem realIncidenceLevelMap_exists_regularFiberChart (i : MaximalChart) (d : Fin 4)
    (t : ℝ) (ht : t ∈ Icc 0 1) (z : U) (u : R d) (hd : realToricBranchVector i z d ≠ 0)
    (hSol : realProjectiveAffineCubic d t u = realToricBranchRatios i d z) :
    let D := fderiv ℝ (realIncidenceLevelMap i d) (t, z, u)
    ∃ e : OpenPartialHomeomorph (E d) ((ℝ × R d) × D.ker),
      (t, z, u) ∈ e.source ∧ e (t, z, u) = ((t, 0), 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, (e p).1 = realIncidenceLevelMap i d p) ∧
      ∀ p ∈ e.source, realToricBranchVector i p.2.1 d ≠ 0 := by
  have hU : (t, z, u) ∈ realIncidenceLocalDomain i d :=
    ⟨hd, realProjectiveAffineCubic_pivot_ne_zero d t ht u⟩
  obtain ⟨e, hE, hSub, hPoint, hf, hg, hProj⟩ := exists_smooth_regularFiberChart (realIncidenceLevelMap i d)
    (realIncidenceLocalDomain_isOpen i d) hU (realIncidenceLevelMap_contDiffOn i d)
    (realIncidenceLevelMap_fderiv_surjective i d t ht z u hd hSol)
  refine ⟨e, hE, ?_, hf, hg, hProj, fun p hp => (hSub hp).1⟩
  rw [hPoint]
  change ((t, realProjectiveAffineCubic d t u - realToricBranchRatios i d z), 0) = _
  rw [hSol, sub_self]

end

end Uniruledness.AbelianCover
