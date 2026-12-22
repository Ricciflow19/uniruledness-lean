import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover

/-! Regard a single exact annulus gluing as a one-member family
surgery cover, keeping its original exterior and cap maps. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M] [ChartedSpace (Euc (n + 2)) Y]

/-- An exact single cap annulus gluing, identified diffeomorphically
with a marked level, gives its one-member framed family cover. -/
theorem exists_single_framedCircleSurgeryCover_of_gluing
    (T : FramedInteriorCircleTube (J n) M (n + 1)) {a b : ℝ} (ρ : M → ℝ) (hρ : Continuous ρ) :
    let U₀ : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    letI := circleSurgeryCapEuclideanChartedSpace n b
    ∀ (e : OpenPartialHomeomorph U₀ (circleSurgeryCap n b))
      (he : ContMDiffOn (J n) (J n) ∞ e e.source) (hei : ContMDiffOn (J n) (J n) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := Euc (n + 2)) e
      ∀ D : OpenOverlapGlue e ≃ₘ^∞⟮J n, J n⟯ Y,
      (∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel T a b x.val y.val) →
      Nonempty (FramedCircleFamilySurgeryCover (fun _ : Unit => T) a b
        (circleFamilySurgeryExterior a (fun _ : Unit => hρ)) Y) := by
  intro U₀
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  intro e he hei
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  intro D hGraph
  let U := circleFamilySurgeryExterior a (fun _ : Unit => hρ)
  have hU (x : M) : x ∈ U₀ ↔ x ∈ U := by
    change a < ρ x ↔ ∀ _ : Unit, a < ρ x
    exact ⟨fun h _ => h, fun h => h ()⟩
  let F := diffeomorphRestrictOpens (Diffeomorph.refl (J n) M ∞) U U₀ hU
  let l := openOverlapGlueInl e
  let r := openOverlapGlueInr e
  obtain ⟨hL, hR⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  let S : FramedCircleFamilySurgeryCover (fun _ : Unit => T) a b U Y :=
    { exterior := fun x => D (l (F x))
      cap := fun _ y => D (r y)
      exterior_injective := D.injective.comp ((openOverlapGlueInl_isOpenEmbedding e).injective.comp F.injective)
      cap_injective := fun _ => D.injective.comp (openOverlapGlueInr_isOpenEmbedding e).injective
      exterior_local := fun x => ((F.isLocalDiffeomorph x).comp _ _ (hL (F x))).comp _ _ (D.isLocalDiffeomorph _)
      cap_local := fun _ y => (hR y).comp _ _ (D.isLocalDiffeomorph _)
      overlap := by
        intro _ x y
        change D (l (F x)) = D (r y) ↔ _
        exact (show D (l (F x)) = D (r y) ↔ l (F x) = r y from
          ⟨fun h => D.injective h, fun h => congrArg (fun z => D z) h⟩).trans ((openOverlapGlueInl_eq_inr_iff e (F x) y).trans (hGraph (F x) y))
      disjoint_caps := fun k l h => (h (Subsingleton.elim k l)).elim
      cover := by
        intro y
        obtain ⟨z, rfl⟩ := D.surjective y
        rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · obtain ⟨w, rfl⟩ := F.surjective x
          exact Or.inl (mem_range_self w)
        · exact Or.inr (mem_iUnion.mpr ⟨(), mem_range_self x⟩) }
  exact ⟨S⟩

end

end Uniruledness.AbelianCover
