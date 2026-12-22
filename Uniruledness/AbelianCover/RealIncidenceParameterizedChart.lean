import Uniruledness.AbelianCover.RealIncidenceRegularFiberChart

/-! The real incidence fiber charts use a fixed three-dimensional real kernel model. -/

namespace Uniruledness.AbelianCover

open Set Topology Function Module Uniruledness.AppendixA
open scoped ContDiff

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev R (d : Fin 4) := {j : Fin 4 // j ≠ d} → ℝ
private abbrev E (d : Fin 4) := ℝ × (U × R d)

private theorem radicalCoordinate_finrank (d : Fin 4) : Module.finrank ℝ (R d) = 3 := by
  rw [Module.finrank_fintype_fun_eq_card ℝ]
  fin_cases d <;> decide

/-- Since the spatial incidence differential is onto, the augmented
level-map kernel has dimension three at every solution. -/
theorem realIncidenceLevelMap_kernel_finrank (i : MaximalChart) (d : Fin 4)
    (t : ℝ) (ht : t ∈ Icc 0 1) (z : U) (u : R d) (hd : realToricBranchVector i z d ≠ 0)
    (hSol : realProjectiveAffineCubic d t u = realToricBranchRatios i d z) :
    Module.finrank ℝ (fderiv ℝ (realIncidenceLevelMap i d) (t, z, u)).ker = 3 := by
  let D := fderiv ℝ (realIncidenceLevelMap i d) (t, z, u)
  have hOnto := realIncidenceLevelMap_fderiv_surjective i d t ht z u hd hSol
  have hRank := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hOnto, finrank_top, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, radicalCoordinate_finrank] at hRank
  have hU : Module.finrank ℝ U = 3 := by simp [U]
  rw [hU, Module.finrank_self] at hRank
  change Module.finrank ℝ D.ker = 3
  omega

/-- The parameter and three equations, together with three free real coordinates,
provide smooth affine charts at all real incidence points. -/
theorem realIncidenceLevelMap_exists_parameterizedChart (i : MaximalChart) (d : Fin 4)
    (t : ℝ) (ht : t ∈ Icc 0 1) (z : U) (u : R d) (hd : realToricBranchVector i z d ≠ 0)
    (hSol : realProjectiveAffineCubic d t u = realToricBranchRatios i d z) :
    ∃ e : OpenPartialHomeomorph (E d) ((ℝ × R d) × U),
      (t, z, u) ∈ e.source ∧ e (t, z, u) = ((t, 0), 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, (e p).1 = realIncidenceLevelMap i d p) ∧
      ∀ p ∈ e.source, realToricBranchVector i p.2.1 d ≠ 0 := by
  let D := fderiv ℝ (realIncidenceLevelMap i d) (t, z, u)
  obtain ⟨c, hc, hCenter, hcSmooth, hcInv, hcProj, hcPivot⟩ :=
    realIncidenceLevelMap_exists_regularFiberChart i d t ht z u hd hSol
  let L : D.ker ≃L[ℝ] U := ContinuousLinearEquiv.ofFinrankEq (by
    rw [realIncidenceLevelMap_kernel_finrank i d t ht z u hd hSol]
    simp)
  let A := (ContinuousLinearEquiv.refl ℝ (ℝ × R d)).prodCongr L
  let e := c.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hSource : e.source = c.source := by simp [e]
  refine ⟨e, hSource.symm ▸ hc, ?_, ?_, ?_, ?_, ?_⟩
  · change A (c (t, z, u)) = ((t, 0), 0)
    rw [hCenter]
    exact Prod.ext rfl (map_zero L)
  · change ContDiffOn ℝ ∞ (fun p => A (c p)) e.source
    rw [hSource]
    exact A.contDiff.comp_contDiffOn hcSmooth
  · have hTarget (p : (ℝ × R d) × U) (hp : p ∈ e.target) : A.symm p ∈ c.target := hp.2
    change ContDiffOn ℝ ∞ (fun p => c.symm (A.symm p)) e.target
    exact hcInv.comp A.symm.contDiff.contDiffOn hTarget
  · intro p hp
    exact hcProj p (hSource ▸ hp)
  · intro p hp
    exact hcPivot p (hSource ▸ hp)

end

end Uniruledness.AbelianCover
