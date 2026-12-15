import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The smooth inverse function theorem in real boundaryless manifold charts. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth map with invertible native derivative is a local
diffeomorphism at a point of an open smooth domain. -/
theorem isLocalDiffeomorphAt_of_smooth_invertible (f : M → N) (p : M)
    {U : Set M} (hU : IsOpen U) (hp : p ∈ U) (hf : ContMDiffOn (Model E) (Model F) ∞ f U)
    (hInv : (mfderiv (Model E) (Model F) f p).IsInvertible) :
    IsLocalDiffeomorphAt (Model E) (Model F) ∞ f p := by
  let c := chartAt E p
  let k := chartAt F (f p)
  let q := c p
  have hcp : p ∈ c.source := mem_chart_source _ _
  have hq : q ∈ c.target := c.map_source hcp
  have hqp : c.symm q = p := c.left_inv hcp
  have hkp : f p ∈ k.source := mem_chart_source _ _
  let O := U ∩ f ⁻¹' k.source
  let W := c.target ∩ c.symm ⁻¹' O
  have hO : IsOpen O := hf.continuousOn.isOpen_inter_preimage hU k.open_source
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hO
  have hpO : p ∈ O := ⟨hp, hkp⟩
  have hqW : q ∈ W := by
    refine ⟨hq, ?_⟩
    change c.symm q ∈ O
    rwa [hqp]
  let g := k ∘ f ∘ c.symm
  have hcInv : ContMDiffOn (Model E) (Model E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hkFwd : ContMDiffOn (Model F) (Model F) ∞ k k.source := contMDiffOn_chart
  have hg : ContDiffOn ℝ ∞ g W := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hkFwd.comp (hf.comp (hcInv.mono inter_subset_left) (fun x hx => hx.2.1)) (fun x hx => hx.2.2)
  let c' : PartialDiffeomorph (Model E) (Model E) M E ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := hcInv }
  let k' : PartialDiffeomorph (Model F) (Model F) N F ∞ :=
    { toPartialEquiv := k.toPartialEquiv
      open_source := k.open_source
      open_target := k.open_target
      contMDiffOn_toFun := hkFwd
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  obtain ⟨L₀, hL⟩ := hInv
  obtain ⟨C₀, hC⟩ := (c'.symm.isLocalDiffeomorphAt _ _ _ hq).isInvertible_mfderiv (by simp)
  obtain ⟨K₀, hK⟩ := (k'.isLocalDiffeomorphAt _ _ _ hkp).isInvertible_mfderiv (by simp)
  let L : E ≃L[ℝ] F := L₀
  let C : E ≃L[ℝ] E := C₀
  let K : F ≃L[ℝ] F := K₀
  have hC' : HasMFDerivAt (Model E) (Model E) c.symm q (C : E →L[ℝ] E) :=
    hC.symm ▸ ((hcInv.contMDiffAt (c.open_target.mem_nhds hq)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hK' : HasMFDerivAt (Model F) (Model F) k (f p) (K : F →L[ℝ] F) :=
    hK.symm ▸ ((hkFwd.contMDiffAt (k.open_source.mem_nhds hkp)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hL' : HasMFDerivAt (Model E) (Model F) f p (L : E →L[ℝ] F) :=
    hL.symm ▸ ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hFC := HasMFDerivAt.comp q
    (show HasMFDerivAt (Model E) (Model F) f (c.symm q) (L : E →L[ℝ] F) from hqp.symm ▸ hL') hC'
  have hK'' : HasMFDerivAt (Model F) (Model F) k ((f ∘ c.symm) q) (K : F →L[ℝ] F) := by
    change HasMFDerivAt (Model F) (Model F) k (f (c.symm q)) (K : F →L[ℝ] F)
    rwa [hqp]
  have hTot := HasMFDerivAt.comp q hK'' hFC
  let Q := (C.trans L).trans K
  have hQ : HasFDerivAt g (Q : E →L[ℝ] F) q := hasMFDerivAt_iff_hasFDerivAt.mp hTot
  obtain ⟨e, he, hE, hEs, hEi⟩ := exists_normed_openLocalDiffeomorph g q Q
    ((hW.eventually_mem hqW).mono fun x hx => hg.contDiffAt (hW.mem_nhds hx)) hQ
  let e' : PartialDiffeomorph (Model E) (Model F) E F ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hEs.contMDiffOn
      contMDiffOn_invFun := hEi.contMDiffOn }
  let r := c'.trans e' |>.trans k'.symm
  let s := r.toOpenPartialHomeomorph.restrOpen O hO
  let R : PartialDiffeomorph (Model E) (Model F) M N ∞ :=
    { toPartialEquiv := s.toPartialEquiv
      open_source := s.open_source
      open_target := s.open_target
      contMDiffOn_toFun := r.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := r.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨R, ?_, ?_⟩
  · refine ⟨⟨⟨hcp, he⟩, ?_⟩, hpO⟩
    change e (c p) ∈ k.target
    rw [hE]
    change k (f (c.symm (c p))) ∈ k.target
    rw [c.left_inv hcp]
    exact k.map_source hkp
  · intro x hx
    have hxC : x ∈ c.source := hx.1.1.1
    have hxK : f x ∈ k.source := hx.2.2
    change f x = k.symm (e (c x))
    rw [hE]
    change f x = k.symm (k (f (c.symm (c x))))
    rw [c.left_inv hxC, k.left_inv hxK]

end

end Uniruledness.AbelianCover
