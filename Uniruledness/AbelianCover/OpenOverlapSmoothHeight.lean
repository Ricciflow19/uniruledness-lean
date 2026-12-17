import Uniruledness.AbelianCover.OpenOverlapContinuousMap
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism

/-! Smooth height functions on two pieces give a smooth height on
the gluing, with critical points detected in either open piece. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]

private abbrev J (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := 𝓘(ℝ, ℝ)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiffAt_of_localDiffeomorph_piece
    {P : Type u} [TopologicalSpace P] [ChartedSpace E P]
    {i : M → P} {f : M → ℝ} {F : P → ℝ}
    (hEq : ∀ x, F (i x) = f x) (x : M)
    (hi : IsLocalDiffeomorphAt (J E) (J E) ∞ i x) (hf : ContMDiffAt (J E) R ∞ f x) :
    ContMDiffAt (J E) R ∞ F (i x) := by
  obtain ⟨D, hd, hD⟩ := hi
  have hX : i x = D x := hD hd
  have hT : i x ∈ D.target := hX.symm ▸ D.map_source hd
  have hDx : D.symm (i x) = x := hX.symm ▸ D.left_inv hd
  have hNear : F =ᶠ[𝓝 (i x)] f ∘ D.symm := by
    filter_upwards [D.open_target.eventually_mem hT] with z hz
    have hEqZ : i (D.symm z) = z := (hD (D.map_target hz)).trans (D.right_inv hz)
    exact (congrArg F hEqZ.symm).trans (hEq (D.symm z))
  have hD' : ContMDiffAt (J E) (J E) ∞ D.symm (i x) :=
    D.contMDiffOn_invFun.contMDiffAt (D.open_target.mem_nhds hT)
  exact (((hDx.symm ▸ hf).comp (i x) hD')).congr_of_eventuallyEq hNear

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A local diffeomorphism pulls a smooth height's critical points
back exactly. -/
theorem smoothHeight_critical_iff_in_localDiffeomorph_piece
    {G P : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [ChartedSpace G P] [IsManifold (J G) ∞ P]
    {i : M → P} {f : M → ℝ} {F : P → ℝ}
    (hEq : ∀ x, F (i x) = f x) (hi : IsLocalDiffeomorph (J E) (J G) ∞ i)
    (hF : ContMDiff (J G) R ∞ F) (x : M) :
    mfderiv (J G) R F (i x) = 0 ↔ mfderiv (J E) R f x = 0 := by
  let A := hi.mfderivToContinuousLinearEquiv (by simp) x
  have hDer : mfderiv (J E) R f x = (mfderiv (J G) R F (i x)).comp A.toContinuousLinearMap := by
    have hComp : F ∘ i = f := funext hEq
    rw [← hComp, mfderiv_comp x (hF.mdifferentiable (by simp) _) (hi.contMDiff.mdifferentiable (by simp) _)]
    rfl
  constructor
  · intro h
    rw [hDer, h]
    rfl
  · intro h
    ext v
    have hV := DFunLike.congr_fun (hDer.symm.trans h) (A.symm v)
    change mfderiv (J G) R F (i x) (A (A.symm v)) = 0 at hV
    simpa only [A.apply_symm_apply, zero_apply] using hV

set_option maxHeartbeats 6600000 in
/-- Glue smooth heights agreeing on their overlap, preserving the
critical point test in each open piece. -/
theorem openOverlapGlue_exists_smoothHeight (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (J E) (J E) ∞ e e.source) (hei : ContMDiffOn (J E) (J E) ∞ e.symm e.target)
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J E) R ∞ f) (hg : ContMDiff (J E) R ∞ g)
    (hEq : ∀ x ∈ e.source, f x = g (e x)) :
    letI := openOverlapChartedSpace (E := E) e
    letI := openOverlapGlue_isManifold e he hei
    ∃ F : OpenOverlapGlue e → ℝ, ContMDiff (J E) R ∞ F ∧
      (∀ x, F (openOverlapGlueInl e x) = f x) ∧ (∀ y, F (openOverlapGlueInr e y) = g y) ∧
      {z | mfderiv (J E) R F z = 0} =
        openOverlapGlueInl e '' {x | mfderiv (J E) R f x = 0} ∪
        openOverlapGlueInr e '' {y | mfderiv (J E) R g y = 0} := by
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold e he hei
  obtain ⟨F, hF, hG⟩ := openOverlapGlue_exists_continuousMap e ⟨f, hf.continuous⟩ ⟨g, hg.continuous⟩ hEq
  obtain ⟨hL, hR⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hSmooth : ContMDiff (J E) R ∞ F := by
    intro z
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact contMDiffAt_of_localDiffeomorph_piece hF x (hL x) (hf x)
    · exact contMDiffAt_of_localDiffeomorph_piece hG y (hR y) (hg y)
  have hCritL := smoothHeight_critical_iff_in_localDiffeomorph_piece hF hL hSmooth
  have hCritR := smoothHeight_critical_iff_in_localDiffeomorph_piece hG hR hSmooth
  refine ⟨F, hSmooth, hF, hG, ?_⟩
  ext z
  constructor
  · intro hz
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, (hCritL x).mp hz, rfl⟩
    · exact Or.inr ⟨y, (hCritR y).mp hz, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact (hCritL x).mpr hx
    · exact (hCritR y).mpr hy

end

end Uniruledness.AbelianCover
