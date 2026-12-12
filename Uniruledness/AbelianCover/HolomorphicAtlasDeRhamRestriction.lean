import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# Restricting real cohomology representatives to a family of charts
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- A closed two-form restricts to its coefficients in a specified
family of charts. -/
def closedChartTwoForms_restrict (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E)
    (s : J → I) (α : closedChartTwoForms c A) :
    closedChartTwoForms (c ∘ s) (fun i j => A (s i) (s j)) :=
  ⟨fun i => α.val (s i), ⟨⟨fun i => smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible α) (s i),
     fun i j x hx => smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible α) (s i) (s j) x hx⟩,
     fun i x hx => closedChartTwoForms_closed α (s i) x hx⟩⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to a family of charts is well defined on classes since
a global primitive restricts to a primitive in those charts. -/
def atlasDeRhamTwo_restrict (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E)
    (s : J → I) : AtlasDeRhamTwo c A → AtlasDeRhamTwo (c ∘ s) (fun i j => A (s i) (s j)) := by
  intro α
  refine Quotient.liftOn α (fun a => Submodule.Quotient.mk (closedChartTwoForms_restrict c A s a)) ?_
  intro a b h
  have hExact : a - b ∈ exactChartTwoForms c A :=
    (Submodule.quotientRel_def (R := ℝ) (exactChartTwoForms c A) (x := a) (y := b)).mp h
  obtain ⟨θ, hθ⟩ := hExact
  apply (atlasDeRhamTwo_classes_eq_iff (c ∘ s) (fun i j => A (s i) (s j)) _ _).mpr
  refine ⟨⟨fun i => θ.val (s i), ⟨?_, ?_⟩⟩, ?_⟩
  · exact fun i => smoothCompatibleChartForms_smooth θ.property (s i)
  · exact fun i j x hx => smoothCompatibleChartForms_pullback θ.property (s i) (s j) x hx
  · exact fun i x hx => hθ (s i) x hx

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting to the chosen chart family is linear on de Rham classes. -/
def atlasDeRhamTwo_restrictLinear (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E)
    (s : J → I) : AtlasDeRhamTwo c A →ₗ[ℝ] AtlasDeRhamTwo (c ∘ s) (fun i j => A (s i) (s j)) where
  toFun := atlasDeRhamTwo_restrict c A s
  map_add' a b := by
    refine Quotient.inductionOn a fun α => Quotient.inductionOn b fun β => ?_
    rfl
  map_smul' r a := by
    refine Quotient.inductionOn a fun α => ?_
    rfl

end

end Uniruledness.AbelianCover
