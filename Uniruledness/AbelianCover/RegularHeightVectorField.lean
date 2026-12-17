import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! A smooth vector field that advances a regular height at unit speed. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev T (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] := TangentSpace (M := M) (Model E)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- At a regular point, a suitably normalized constant coordinate
vector gives a smooth local lift of the unit vector in the height line. -/
theorem exists_local_unitHeightVectorField (f : M → ℝ) (hf : ContMDiff (Model E) 𝓘(ℝ, ℝ) ∞ f)
    (p : M) (hRegular : mfderiv (Model E) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ W : ∀ x : M, T E x,
      ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
        (fun y => TotalSpace.mk' E y (W y)) U ∧
      ∀ y ∈ U, mfderiv (Model E) 𝓘(ℝ, ℝ) f y (W y) = (1 : ℝ) := by
  let : IsManifold (Model E) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model E) ∞ M)
  let c := chartAt E p
  let g := f ∘ c.symm
  let tr := trivializationAt E (T E (M := M)) p
  have hp : p ∈ c.source := mem_chart_source E p
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hRegular
  have hv' : (mfderiv (Model E) 𝓘(ℝ, ℝ) f p) v ≠ 0 := hv
  let w := tr.continuousLinearMapAt ℝ p v
  let α (y : M) : ℝ := fderiv ℝ g (c y) w
  have hTriv (y : M) (hy : y ∈ c.source) :
      (tr.symmL ℝ y : E →L[ℝ] E) = mfderiv (Model E) (Model E) c.symm (c y) := by
    rw [show tr.symmL ℝ y = _ from TangentBundle.symmL_trivializationAt hy]
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    rfl
  have hDer (y : M) (hy : y ∈ c.source) (u : E) :
      fderiv ℝ g (c y) u = mfderiv (Model E) 𝓘(ℝ, ℝ) f y (tr.symmL ℝ y u) := by
    have hC : MDifferentiableAt (Model E) (Model E) c.symm (c y) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (c.map_source hy)
    have hF : MDifferentiableAt (Model E) 𝓘(ℝ, ℝ) f (c.symm (c y)) :=
      (hf _).mdifferentiableAt (by simp)
    have h := (mfderiv_eq_fderiv (f := g) (x := c y)).symm.trans (mfderiv_comp (c y) hF hC)
    have hEval := congrArg (fun L : E →L[ℝ] ℝ => L u) h
    change fderiv ℝ g (c y) u =
      mfderiv (Model E) 𝓘(ℝ, ℝ) f (c.symm (c y)) (mfderiv (Model E) (Model E) c.symm (c y) u) at hEval
    rw [c.left_inv hy, ← hTriv y hy] at hEval
    exact hEval
  have hα₀ : α p ≠ 0 := by
    change fderiv ℝ g (c p) (tr.continuousLinearMapAt ℝ p v) ≠ 0
    rw [hDer p hp, tr.symmL_continuousLinearMapAt hp]
    exact hv'
  have hg : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)
  have hgD := hg.fderiv_of_isOpen (m := ∞) c.open_target (by simp)
  have hαAt (y : M) (hy : y ∈ c.source) : ContMDiffAt (Model E) 𝓘(ℝ, ℝ) ∞ α y := by
    have hgAt := hgD.contDiffAt (c.open_target.mem_nhds (c.map_source hy))
    have hC := (contMDiffOn_chart (I := Model E) (n := ∞) (x := p)).contMDiffAt (c.open_source.mem_nhds hy)
    exact ((hgAt.clm_apply (contDiffAt_const (c := w))).contMDiffAt).comp y hC
  let U := {y | y ∈ c.source ∧ α y ≠ 0}
  have hU : U ∈ 𝓝 p :=
    (c.open_source.eventually_mem hp).and ((hαAt p hp).continuousAt.eventually_ne hα₀)
  let W (y : M) : T E y := tr.symmL ℝ y ((α y)⁻¹ • w)
  refine ⟨U, hU, W, ?_, ?_⟩
  · intro y hy
    have hY : y ∈ c.source := hy.1
    have hAt : ContMDiffAt (Model E) (Model E) ∞ (fun z => (α z)⁻¹ • w) y :=
      ((hαAt y hY).inv₀ hy.2).smul contMDiffAt_const
    apply ContMDiffAt.contMDiffWithinAt
    apply (Bundle.Trivialization.contMDiffAt_section_iff (s := W) tr hY).mpr
    apply hAt.congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hY] with z hz
    change (tr ⟨z, W z⟩).2 = _
    rw [← tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hz]
    exact tr.continuousLinearMapAt_symmL hz _
  · intro y hy
    have h := hDer y hy.1 w
    change _ = mfderiv (Model E) 𝓘(ℝ, ℝ) f y (tr.symmL ℝ y w) at h
    let D : T E y →L[ℝ] ℝ := mfderiv (Model E) 𝓘(ℝ, ℝ) f y
    change α y = D (tr.symmL ℝ y w) at h
    change D (tr.symmL ℝ y ((α y)⁻¹ • w)) = 1
    rw [map_smul, map_smul, ← h, smul_eq_mul]
    exact inv_mul_cancel₀ hy.2

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- A regular smooth height admits a global smooth lift of its unit
coordinate vector on a sigma-compact manifold. -/
theorem exists_unitHeightVectorField (f : M → ℝ) (hf : ContMDiff (Model E) 𝓘(ℝ, ℝ) ∞ f)
    (hRegular : ∀ p, mfderiv (Model E) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ W : ∀ x : M, T E x,
      ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y)) ∧
      ∀ y, mfderiv (Model E) 𝓘(ℝ, ℝ) f y (W y) = (1 : ℝ) := by
  let S (x : M) : Set (T E x) := (mfderiv (Model E) 𝓘(ℝ, ℝ) f x : T E x →L[ℝ] ℝ) ⁻¹' {(1 : ℝ)}
  have hS (x : M) : Convex ℝ (S x) := (convex_singleton (1 : ℝ)).linear_preimage
    (mfderiv (Model E) 𝓘(ℝ, ℝ) f x).toLinearMap
  let : IsManifold (Model E) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model E) ∞ M)
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := Model E) (n := ⊤)
    (F_fiber := E) (T E (M := M)) S hS (fun x => exists_local_unitHeightVectorField f hf x (hRegular x))
  exact ⟨W, W.contMDiff, hW⟩

end

end Uniruledness.AbelianCover
