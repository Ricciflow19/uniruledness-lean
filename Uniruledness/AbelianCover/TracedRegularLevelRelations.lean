import Uniruledness.AbelianCover.NormalizationMorseCoreNormalGenerators

/-! Transport the traced attaching-circle relations to a
regular level that maps isomorphically to its sublevel. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- A set of normally generating relations on a regular
level, with lifts from the individual index-two crossings. -/
def HasTracedNormalRelationsAtRegularLevel (f : M → ℝ) (a b : ℝ) (o : {x : M // f x = a}) : Prop :=
    let T := {x | f x ∈ Icc a b ∧ mfderiv (J ι) R f x = 0 ∧ morseCriticalIndex («I» := ι) f x = 2}
    let j := heightLevelSublevelInclusion f a
    let F := FundamentalGroup.map j o
    ∃ W : Set (FundamentalGroup {x : M // f x = a} o),
      W.Finite ∧ W.ncard ≤ T.ncard ∧ Subgroup.normalClosure W = ⊤ ∧
      (∀ p ∈ T, ∃ g ∈ W, IsLiftedMorseAttachingCircleClass («I» := ι) f (j o) p (F g)) ∧
      (∀ g ∈ W, ∃ p ∈ T, IsLiftedMorseAttachingCircleClass («I» := ι) f (j o) p (F g)) ∧
      ∀ g : FundamentalGroup {x : M // f x = a} o, Relation.ReflTransGen (RelatorSlide W) 1 g

/-- A level that maps isomorphically onto the sublevel
fundamental group inherits its normal relations, with
each relation traced to the corresponding attaching circle. -/
theorem exists_traced_normal_relations_at_regular_level
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J ι) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J ι) R f x = 0})
    (hMorse : ∀ x, mfderiv (J ι) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f x) 0).det)
    {d : ℕ} (hDim : Fintype.card ι = d + 1) {a b : ℝ} (hab : a < b)
    (hRa : ∀ x, f x = a → mfderiv (J ι) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J ι) R f x ≠ 0)
    (hIdx : ∀ x, f x ∈ Icc a b → mfderiv (J ι) R f x = 0 → 2 ≤ morseCriticalIndex («I» := ι) f x)
    (hPath : IsPathConnected (f ⁻¹' Iic a)) (hSC : SimplyConnectedSpace (f ⁻¹' Iic b))
    (o : {x : M // f x = a})
    (hIso : Bijective (FundamentalGroup.map (heightLevelSublevelInclusion f a) o)) :
    HasTracedNormalRelationsAtRegularLevel (ι := ι) f a b o := by
  unfold HasTracedNormalRelationsAtRegularLevel
  intro T j F
  let : SimplyConnectedSpace (f ⁻¹' Iic b) := hSC
  obtain ⟨S, hS, _, hKer, hCount, hEach, hTrace⟩ :=
    morseBand_sublevel_inclusion_traced_normalGenerators f hf hCompact hFinite hInj hMorse hDim
      hab hRa hRb hIdx hPath (j o)
  have hTop : Subgroup.normalClosure S = ⊤ := by
    rw [← hKer]
    exact eq_top_iff.mpr fun _ _ => Subsingleton.elim _ _
  let E := (MulEquiv.ofBijective F hIso).symm
  have hE (z : FundamentalGroup (f ⁻¹' Iic a) (j o)) : F (E z) = z := E.symm_apply_apply z
  have hNormal : Subgroup.normalClosure (E '' S) = ⊤ := by
    change Subgroup.normalClosure (E.toMonoidHom '' S) = ⊤
    rw [← Subgroup.map_normalClosure S E.toMonoidHom E.surjective, hTop,
      Subgroup.map_top_of_surjective _ E.surjective]
  refine ⟨E '' S, hS.image E, (ncard_image_of_injective S E.injective).trans_le hCount, hNormal, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, hZ⟩ := hEach p hp.1 hp.2.1 hp.2.2
    refine ⟨E z, mem_image_of_mem E hz, ?_⟩
    rwa [hE]
  · rintro g ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hpCrit, hpTwo, hZ⟩ := hTrace z hz
    refine ⟨p, ⟨hp, hpCrit, hpTwo⟩, ?_⟩
    rwa [hE]
  · intro g
    have hMem : g ∈ Subgroup.normalClosure (E '' S) := hNormal.symm ▸ Subgroup.mem_top g
    simpa only [one_mul] using exists_relator_slide_sequence_of_mem_normalClosure hMem 1

end

end Uniruledness.AbelianCover
