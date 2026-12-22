import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! Products and ambient realizations of smooth transitions
between open subsets. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E F G H M M' N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace E M] [ChartedSpace F M'] [ChartedSpace G N] [ChartedSpace H N']

private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- The product of smooth open transitions in their product models. -/
def PartialDiffeomorph.prodMap
    {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    [ChartedSpace X M] [ChartedSpace X' M'] [ChartedSpace Y N] [ChartedSpace Y' N']
    {I : ModelWithCorners ℝ E X} {I' : ModelWithCorners ℝ F X'}
    {K : ModelWithCorners ℝ G Y} {K' : ModelWithCorners ℝ H Y'}
    (A : PartialDiffeomorph I I' M M' ∞) (B : PartialDiffeomorph K K' N N' ∞) :
    PartialDiffeomorph (I.prod K) (I'.prod K') (M × N) (M' × N') ∞ :=
  let D := A.toOpenPartialHomeomorph.prod B.toOpenPartialHomeomorph
  { toPartialEquiv := D.toPartialEquiv
    open_source := D.open_source
    open_target := D.open_target
    contMDiffOn_toFun := A.contMDiffOn_toFun.prodMap B.contMDiffOn_toFun
    contMDiffOn_invFun := A.contMDiffOn_invFun.prodMap B.contMDiffOn_invFun }

set_option maxHeartbeats 5600000 in
omit [ChartedSpace E M] [ChartedSpace F M'] in
/-- A diffeomorphism between open subsets is a smooth ambient
transition with precisely those source and target sets. -/
theorem exists_partialDiffeomorph_of_opens_diffeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace X M] [ChartedSpace Y M']
    {I : ModelWithCorners ℝ E X} {J' : ModelWithCorners ℝ F Y}
    [IsManifold I ∞ M] [IsManifold J' ∞ M']
    (U : Opens M) (V : Opens M') (hU : Nonempty U) (hV : Nonempty V)
    (D : U ≃ₘ^∞⟮I, J'⟯ V) :
    ∃ e : PartialDiffeomorph I J' M M' ∞, e.source = U ∧ e.target = V ∧
      ∀ x : U, e x.val = (D x).val := by
  let A := opensInclusion_partialDiffeomorph (I := I) U hU
  let B := opensInclusion_partialDiffeomorph (I := J') V hV
  let e := (A.symm.trans D.toPartialDiffeomorph).trans B
  have hAT : A.target = (U : Set M) := Opens.openPartialHomeomorphSubtypeCoe_target U hU
  have hBT : B.target = (V : Set M') := Opens.openPartialHomeomorphSubtypeCoe_target V hV
  refine ⟨e, ?_, ?_, ?_⟩
  · ext x
    change ((x ∈ A.target ∧ A.symm x ∈ (univ : Set U)) ∧
      D (A.symm x) ∈ (univ : Set V)) ↔ x ∈ (U : Set M)
    simp [hAT]
  · ext y
    change (y ∈ B.target ∧ B.symm y ∈ (univ : Set V) ∧
      D.symm (B.symm y) ∈ (univ : Set U)) ↔ y ∈ (V : Set M')
    simp [hBT]
  · intro x
    have hx : A.symm x.val = x := A.left_inv (mem_univ x)
    change (D (A.symm x.val)).val = (D x).val
    rw [hx]

end

end Uniruledness.AbelianCover
