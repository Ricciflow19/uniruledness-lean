import Uniruledness.AbelianCover.MorseBandNormalGenerators
import Uniruledness.AbelianCover.RelatorSlidesInTrivialPresentation

/-! A lower band inducing a fundamental-group isomorphism can be
passed through without using its critical points as relators. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M]

private abbrev J (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

omit [LocallyPathConnectedSpace M] in
/-- A traced attaching class can be pulled back along the lower
sublevel inclusion, retaining its original critical point and chart. -/
theorem IsLiftedMorseAttachingCircleClass.of_sublevel_map
    (f : M → ℝ) {a t : ℝ} (hat : a ≤ t) {o : f ⁻¹' Iic a}
    {p : M} {w : FundamentalGroup (f ⁻¹' Iic a) o}
    (h : IsLiftedMorseAttachingCircleClass (I := I) f (heightSublevelInclusion f hat o) p
      (FundamentalGroup.map (heightSublevelInclusion f hat) o w)) :
    IsLiftedMorseAttachingCircleClass (I := I) f o p w := by
  obtain ⟨δ, hδ, hT, hTrace⟩ := h
  refine ⟨δ, hδ, hat.trans hT, ?_⟩
  have hComp := DFunLike.congr_fun (fundamentalGroup_sublevelInclusion_comp f hat hT o) w
  change
    FundamentalGroup.map (heightSublevelInclusion f hT) (heightSublevelInclusion f hat o)
      (FundamentalGroup.map (heightSublevelInclusion f hat) o w) =
    FundamentalGroup.map (heightSublevelInclusion f (hat.trans hT)) o w at hComp
  exact hComp ▸ hTrace

set_option maxHeartbeats 8700000 in
/-- Lift the normally generating attaching classes from a later
Morse band over a lower sublevel isomorphism. Every relation is
traced to a critical point of the later band. -/
theorem exists_traced_normal_relations_from_later_morse_band
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J I) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J I) R f x = 0})
    (hMorse : ∀ x, mfderiv (J I) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {d : ℕ} (hDim : Fintype.card I = d + 1)
    {a t b : ℝ} (hat : a ≤ t) (htb : t < b)
    (hRt : ∀ x, f x = t → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    (hIdx : ∀ x, f x ∈ Icc t b → mfderiv (J I) R f x = 0 → 2 ≤ morseCriticalIndex (I := I) f x)
    (hPath : IsPathConnected (f ⁻¹' Iic t)) (hSC : SimplyConnectedSpace (f ⁻¹' Iic b))
    (o : f ⁻¹' Iic a) (hIso : Bijective (FundamentalGroup.map (heightSublevelInclusion f hat) o)) :
    ∃ S : Set (FundamentalGroup (f ⁻¹' Iic a) o), S.Finite ∧ Subgroup.normalClosure S = ⊤ ∧
      S.ncard ≤ {x | f x ∈ Icc t b ∧ mfderiv (J I) R f x = 0 ∧ morseCriticalIndex (I := I) f x = 2}.ncard ∧
      (∀ x, f x ∈ Icc t b → mfderiv (J I) R f x = 0 → morseCriticalIndex (I := I) f x = 2 →
        ∃ w ∈ S, IsLiftedMorseAttachingCircleClass (I := I) f o x w) ∧
      (∀ w ∈ S, ∃ x, f x ∈ Icc t b ∧ mfderiv (J I) R f x = 0 ∧ morseCriticalIndex (I := I) f x = 2 ∧
        IsLiftedMorseAttachingCircleClass (I := I) f o x w) ∧
      ∀ w : FundamentalGroup (f ⁻¹' Iic a) o, Relation.ReflTransGen (RelatorSlide S) 1 w := by
  let : SimplyConnectedSpace (f ⁻¹' Iic b) := hSC
  let j := heightSublevelInclusion f hat
  let F := FundamentalGroup.map j o
  let E := (MulEquiv.ofBijective F hIso).symm
  have hE (w : FundamentalGroup (f ⁻¹' Iic t) (j o)) : F (E w) = w := E.symm_apply_apply w
  obtain ⟨S, hS, _, hKer, hCount, hEach, hTrace⟩ := morseBand_sublevel_inclusion_traced_normalGenerators
    f hf hCompact hFin hInj hMorse hDim htb hRt hRb hIdx hPath (j o)
  have hTop : Subgroup.normalClosure S = ⊤ := by
    rw [← hKer]
    exact eq_top_iff.mpr fun _ _ => Subsingleton.elim _ _
  have hNormal : Subgroup.normalClosure (E '' S) = ⊤ := by
    change Subgroup.normalClosure (E.toMonoidHom '' S) = ⊤
    rw [← Subgroup.map_normalClosure S E.toMonoidHom E.surjective, hTop,
      Subgroup.map_top_of_surjective _ E.surjective]
  have trace (w : FundamentalGroup (f ⁻¹' Iic t) (j o)) (x : M)
      (hTr : IsLiftedMorseAttachingCircleClass (I := I) f (j o) x w) :
      IsLiftedMorseAttachingCircleClass (I := I) f o x (E w) :=
    IsLiftedMorseAttachingCircleClass.of_sublevel_map f hat ((hE w).symm ▸ hTr)
  refine ⟨E '' S, hS.image E, hNormal, (ncard_image_of_injective S E.injective).trans_le hCount, ?_, ?_, ?_⟩
  · intro x hx hCrit hIndex
    obtain ⟨w, hw, hTr⟩ := hEach x hx hCrit hIndex
    exact ⟨E w, mem_image_of_mem E hw, trace w x hTr⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hCrit, hIndex, hTr⟩ := hTrace w hw
    exact ⟨x, hx, hCrit, hIndex, trace w x hTr⟩
  · intro w
    have hw : w ∈ Subgroup.normalClosure (E '' S) := hNormal.symm ▸ Subgroup.mem_top w
    simpa only [one_mul] using exists_relator_slide_sequence_of_mem_normalClosure hw 1

end

end Uniruledness.AbelianCover
