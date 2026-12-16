import Uniruledness.AbelianCover.CompactSmoothDiffeomorphFamily
import Uniruledness.AbelianCover.CompactManifoldEuclideanRetraction
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
/-! Small Euclidean translations followed by a smooth retraction
give ambient diffeomorphisms whose point evaluations are
submersions in the translation parameter. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F M : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact smooth manifold admits a family of small ambient
diffeomorphisms starting at the identity. Each point evaluation
has surjective derivative in the parameter. -/
theorem exists_compact_manifold_submersive_diffeomorph_family :
    ∃ n : ℕ,
      let E := EuclideanSpace ℝ (Fin n)
      ∃ (U : Set E) (S : OpenPartialHomeomorph (M × E) (M × E)),
        IsOpen U ∧ (0 : E) ∈ U ∧
        S.source = (univ : Set M) ×ˢ U ∧ S.target = (univ : Set M) ×ˢ U ∧
        ContMDiffOn ((Model F).prod (Model E)) ((Model F).prod (Model E)) ∞ S S.source ∧
        ContMDiffOn ((Model F).prod (Model E)) ((Model F).prod (Model E)) ∞ S.symm S.target ∧
        (∀ x : M, S (x, 0) = (x, 0)) ∧
        (∀ z ∈ S.source, (S z).2 = z.2) ∧
        ∀ (x : M) (a : E), a ∈ U →
          Surjective (mfderiv (Model E) (Model F) (fun b => (S (x, b)).1) a) := by
  obtain ⟨n, j, V, r, he, _, hV, hImage, hr, hRet, hSub⟩ :=
    exists_euclidean_submersive_retraction_of_compact_manifold (F := F) (M := M)
  let E := EuclideanSpace ℝ (Fin n)
  let A (z : M × E) := j z.1 + z.2
  let K := A ⁻¹' V
  let G := r ∘ A
  have hA : ContMDiff ((Model F).prod (Model E)) (Model E) ∞ A :=
    (he.comp contMDiff_fst).add contMDiff_snd
  have hK : IsOpen K := hV.preimage hA.continuous
  have hK0 (x : M) : (x, (0 : E)) ∈ K := by
    change j x + 0 ∈ V
    rw [add_zero]
    exact hImage (mem_range_self x)
  have hG : ContMDiffOn ((Model F).prod (Model E)) (Model F) ∞ G K :=
    hr.comp hA.contMDiffOn (fun _ hx => hx)
  have hG0 (x : M) : G (x, 0) = x := by
    change r (j x + 0) = x
    rw [add_zero]
    exact hRet x
  obtain ⟨U, S, hU, hU0, hSource, hTarget, hSK, hS, hSi, hEq⟩ :=
    exists_compact_smooth_diffeomorph_family G hK hK0 hG hG0
  have hIn (x : M) {a : E} (ha : a ∈ U) : (x, a) ∈ S.source :=
    hSource.symm ▸ ⟨mem_univ _, ha⟩
  refine ⟨n, U, S, hU, hU0, hSource, hTarget, hS, hSi, ?_, ?_, ?_⟩
  · exact fun x => (hEq _ (hIn x hU0)).trans (Prod.ext (hG0 x) rfl)
  · intro z hz
    have h := congrArg (Prod.snd : M × E → E) (hEq z hz)
    exact h
  · intro x a ha
    have hAt : j x + a ∈ V := hSK (hIn x ha)
    have hTranslate : ContMDiff (Model E) (Model E) ∞ (fun b : E => j x + b) :=
      contMDiff_const.add contMDiff_id
    have hTrDer : mfderiv (Model E) (Model E) (fun b : E => j x + b) a =
        ContinuousLinearMap.id ℝ E := by
      have hId : fderiv ℝ (fun b : E => b) a = ContinuousLinearMap.id ℝ E := fderiv_id
      rw [mfderiv_eq_fderiv, fderiv_const_add, hId]
      ext u
      rfl
    have hEval : (fun b => (S (x, b)).1) =ᶠ[𝓝 a] (r ∘ fun b : E => j x + b) :=
      (hU.eventually_mem ha).mono fun b hb => congrArg (Prod.fst : M × E → M) (hEq _ (hIn x hb))
    rw [hEval.mfderiv_eq, mfderiv_comp a ((hr.contMDiffAt (hV.mem_nhds hAt)).mdifferentiableAt (by simp))
      ((hTranslate a).mdifferentiableAt (by simp)), hTrDer]
    exact (tangentSpaceCast (Model F) (r (j x + a)) (S (x, a)).1).surjective.comp
      ((hSub _ hAt).comp surjective_id)

end

end Uniruledness.AbelianCover
