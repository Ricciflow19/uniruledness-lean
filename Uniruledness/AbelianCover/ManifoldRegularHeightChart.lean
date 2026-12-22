import Uniruledness.AbelianCover.RegularHeightChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A regular real-valued function is one coordinate on a smooth manifold. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev V (I : Type*) := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev HeightModel (d : ℕ) := 𝓘(ℝ, ℝ × V (Fin d))

omit [DecidableEq I] in
private theorem finrank_scalarKernel (L : V I →L[ℝ] ℝ) (hL : L ≠ 0)
    {d : ℕ} (hDim : Fintype.card I = d + 1) : Module.finrank ℝ L.ker = d := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hL
  have hv' : L v ≠ 0 := hv
  have hSurj : Surjective L := by
    intro t
    refine ⟨(t / L v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv']
  have hRange : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hRank := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [hRange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hDim] at hRank
  omega

set_option maxHeartbeats 4300000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- A regular height on a native smooth manifold admits a smooth
local product chart with the original height as first coordinate. -/
theorem exists_manifoldRegularHeightChart (f : M → ℝ) (p : M)
    (hf : ContMDiff (Model I) 𝓘(ℝ, ℝ) ∞ f)
    (hRegular : mfderiv (Model I) 𝓘(ℝ, ℝ) f p ≠ 0)
    {d : ℕ} (hDim : Fintype.card I = d + 1) :
    ∃ e : OpenPartialHomeomorph M (ℝ × V (Fin d)),
      p ∈ e.source ∧ e p = (f p, 0) ∧
      ContMDiffOn (Model I) (HeightModel d) ∞ e e.source ∧
      ContMDiffOn (HeightModel d) (Model I) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, (e x).1 = f x := by
  let c := chartAt (V I) p
  let z := c p
  let g := f ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source (V I) p
  have hz : z ∈ c.target := c.map_source hp
  have hz' : c.symm z = p := c.left_inv hp
  have hg : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)
  let A : V I →L[ℝ] V I := mfderiv (Model I) (Model I) c.symm z
  let C₀ : PartialDiffeomorph (Model I) (Model I) M (V I) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hA : A.IsInvertible :=
    (C₀.symm.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv (by simp)
  let D : V I →L[ℝ] ℝ := mfderiv (Model I) 𝓘(ℝ, ℝ) f p
  have hD : fderiv ℝ g z = D.comp A := by
    have hc : MDifferentiableAt (Model I) (Model I) c.symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hz
    have hF : MDifferentiableAt (Model I) 𝓘(ℝ, ℝ) f (c.symm z) := (hf _).mdifferentiableAt (by simp)
    refine (mfderiv_eq_fderiv (f := g) (x := z)).symm.trans ?_
    have h := mfderiv_comp z hF hc
    change _ = (mfderiv (Model I) 𝓘(ℝ, ℝ) f (c.symm z) : V I →L[ℝ] ℝ).comp A at h
    rw [hz'] at h
    exact h
  have hL : fderiv ℝ g z ≠ 0 := by
    rw [hD]
    obtain ⟨B, hB⟩ := hA
    intro h
    have hD₀ : D ≠ 0 := hRegular
    apply hD₀
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := B.surjective x
    have hy : D (A y) = 0 := congrArg (fun C : V I →L[ℝ] ℝ => C y) h
    simpa only [← hB, ContinuousLinearEquiv.coe_coe, zero_apply] using hy
  let L := fderiv ℝ g z
  obtain ⟨e, he, he₀, hSub, hSm, hInv, hHeight⟩ := exists_regularHeightChart g c.open_target z hz hg hL
  have hk : Module.finrank ℝ L.ker = Module.finrank ℝ (V (Fin d)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact finrank_scalarKernel L hL hDim
  obtain ⟨K⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hk
  let J := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr K
  let t := J.toHomeomorph.trans (Homeomorph.addRight (f p, 0))
  let C := (c.trans e).transHomeomorph t
  have hT : ContDiff ℝ ∞ (t : ℝ × L.ker → ℝ × V (Fin d)) := J.contDiff.add contDiff_const
  have hTi : ContDiff ℝ ∞ (t.symm : ℝ × V (Fin d) → ℝ × L.ker) :=
    J.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨C, ⟨hp, he⟩, ?_, ?_, ?_, ?_⟩
  · change t (e z) = (f p, 0)
    rw [he₀]
    change J 0 + (f p, 0) = (f p, 0)
    rw [map_zero, zero_add]
  · exact hT.contMDiff.comp_contMDiffOn (hSm.contMDiffOn.comp
      (contMDiffOn_chart.mono inter_subset_left) (fun _ h => h.2))
  · exact (contMDiffOn_chart_symm.comp (hInv.contMDiffOn.mono inter_subset_left) (fun _ h => h.2)).comp
      hTi.contMDiff.contMDiffOn (fun _ h => h)
  · intro x hx
    change (e (c x)).1 + f p = f x
    rw [hHeight (c x) hx.2]
    change f (c.symm (c x)) - f (c.symm z) + f p = f x
    rw [c.left_inv hx.1, hz', sub_add_cancel]

end

end Uniruledness.AbelianCover
