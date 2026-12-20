import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover

/-! Reindexing a finite framed family preserves its actual common
exterior and the chosen maps of all caps. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι ι' : Type} [Finite ι] [Finite ι'] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]

/-- Reindex a family of actual attaching circles along a finite
equivalence, preserving the exterior and all cap maps. -/
theorem FramedCircleFamilySurgeryCover.exists_reindex
    {A : ι → FramedInteriorCircleTube (J n) M (n + 1)}
    {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (E : ι' ≃ ι) :
    ∃ T : FramedCircleFamilySurgeryCover (fun j => A (E j)) a b
      (circleFamilySurgeryExterior a (fun j => hρ (E j))) Y,
      (∀ (x : circleFamilySurgeryExterior a hρ) (z : circleFamilySurgeryExterior a (fun j => hρ (E j))),
        x.val = z.val → S.exterior x = T.exterior z) ∧
      ∀ j y, T.cap j y = S.cap (E j) y := by
  let U := circleFamilySurgeryExterior a hρ
  let V := circleFamilySurgeryExterior a (fun j => hρ (E j))
  have hUV : ∀ x : M, x ∈ U ↔ x ∈ V := by
    intro x
    change (∀ i, a < ρ i x) ↔ ∀ j, a < ρ (E j) x
    exact ⟨fun h j => h (E j), fun h i => (E.apply_symm_apply i) ▸ h (E.symm i)⟩
  let D := diffeomorphRestrictOpens (Diffeomorph.refl (J n) M ∞) V U hUV
  let T : FramedCircleFamilySurgeryCover (fun j => A (E j)) a b V Y :=
    { exterior := S.exterior ∘ D
      cap := fun j => S.cap (E j)
      exterior_injective := S.exterior_injective.comp D.injective
      cap_injective := fun j => S.cap_injective (E j)
      exterior_local := fun x => (D.isLocalDiffeomorph x).comp _ _ (S.exterior_local _)
      cap_local := fun j => S.cap_local (E j)
      overlap := fun j x y => S.overlap (E j) (D x) y
      disjoint_caps := fun j k h => S.disjoint_caps (fun he => h (E.injective he))
      cover := by
        intro y
        rcases S.cover y with ⟨x, rfl⟩ | hy
        · exact Or.inl ⟨D.symm x, congrArg S.exterior (D.apply_symm_apply x)⟩
        · obtain ⟨j, z, rfl⟩ := mem_iUnion.mp hy
          exact Or.inr (mem_iUnion.mpr ⟨E.symm j, z, by rw [E.apply_symm_apply]⟩) }
  exact ⟨T, fun x z hz => congrArg S.exterior (Subtype.ext hz : x = D z), fun _ _ => rfl⟩

/-- Adding a separate distinguished index using Option leaves the
retained index set canonically equivalent to the original family. -/
def retainedSomeEquiv (I : Type) : {j : Option I // j ≠ none} ≃ I where
  toFun j := by
    rcases j with ⟨j, hj⟩
    cases j with
    | none => exact (hj rfl).elim
    | some i => exact i
  invFun i := ⟨some i, by simp⟩
  left_inv := by
    rintro ⟨j, hj⟩
    cases j with
    | none => exact (hj rfl).elim
    | some i => rfl
  right_inv := fun _ => rfl

end

end Uniruledness.AbelianCover
