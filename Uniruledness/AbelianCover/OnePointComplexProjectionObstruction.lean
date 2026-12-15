import Uniruledness.AbelianCover.UnitSquareOnePointComplex
import Uniruledness.AbelianCover.ProjectionSecondHomotopyObstruction

/-! The based second homotopy obstruction of a sphere detects whether
an orthonormal frame extends over its pulled-back projection ranges. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology unitInterval
open scoped OnePoint Topology.Homotopy

noncomputable section

variable {X : Type*} [TopologicalSpace X] {x₀ : X}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

private def cubeToSquare : C(Fin 2 → I, I × I) :=
  ⟨fun c => (c 0, c 1), (continuous_apply 0).prodMk (continuous_apply 1)⟩

/-- A sphere based at infinity determines a based second loop. -/
def onePointComplexGenLoop (g : C(OnePoint ℂ, X)) (hg : g ∞ = x₀) : GenLoop (Fin 2) X x₀ := by
  refine ⟨g.comp (unitSquareOnePointComplex.comp cubeToSquare), ?_⟩
  rintro c ⟨i, hi⟩
  change g (unitSquareOnePointComplex (c 0, c 1)) = x₀
  apply Eq.trans (congrArg g ((unitSquareOnePointComplex_eq_infty_iff _).mpr ?_)) hg
  fin_cases i
  · rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hi with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

private abbrev Coord := EuclideanSpace ℝ J
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))

local instance onePointComplexProjectionNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance onePointComplexProjectionNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

/-- The sphere has trivial projection obstruction exactly when its
pulled-back projection ranges have a continuous orthonormal frame
with the prescribed value at infinity. -/
theorem BasedEuclideanProjectionFamily.sphereSpinSign_eq_one_iff_frame
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) (g : C(OnePoint ℂ, X)) (hg : g ∞ = x₀) :
    D.secondHomotopySpinSign u hJ (Quotient.mk'' (onePointComplexGenLoop g hg)) = 1 ↔
      ∃ v : C(OnePoint ℂ, J → E), v ∞ = D.frame ∧
        (∀ z, Orthonormal ℝ (v z)) ∧
        ∀ z, Submodule.span ℝ (range (v z)) = (D.projector (g z)).toLinearMap.range := by
  let p := onePointComplexGenLoop g hg
  let P := D.square p
  have hP (s t : I) : P.projector (s, t) = D.projector (g (unitSquareOnePointComplex (s, t))) := rfl
  rw [D.secondHomotopySpinSign_eq_one_iff_relative_frame u hJ p]
  constructor
  · rintro ⟨F, hTop⟩
    have hAtInf (z : I × I) (h : unitSquareOnePointComplex z = ∞) : F.frame z = D.frame := by
      rcases z with ⟨s, t⟩
      rcases (unitSquareOnePointComplex_eq_infty_iff (s, t)).mp h with h | h | h | h
      · change s = 0 at h
        rw [h, F.bottom]
      · change s = 1 at h
        rw [h, hTop]
      · change t = 0 at h
        rw [h, F.left]
      · change t = 1 at h
        rw [h, F.right]
    have hf : Function.FactorsThrough F.frame unitSquareOnePointComplex := by
      intro x y h
      by_cases hx : unitSquareOnePointComplex x = ∞
      · exact (hAtInf x hx).trans (hAtInf y (h.symm.trans hx)).symm
      · rw [unitSquareOnePointComplex_eq_of_ne_infty h hx]
    let v := unitSquareOnePointComplex_isQuotientMap.lift F.frame hf
    have hv (z : I × I) : v (unitSquareOnePointComplex z) = F.frame z := by
      exact ContinuousMap.congr_fun (unitSquareOnePointComplex_isQuotientMap.lift_comp F.frame hf) z
    have h00 := (unitSquareOnePointComplex_eq_infty_iff (0, 0)).mpr (Or.inl rfl)
    refine ⟨v, (congrArg v h00).symm.trans ((hv (0, 0)).trans (F.bottom 0)), ?_, ?_⟩
    · intro z
      obtain ⟨y, rfl⟩ := unitSquareOnePointComplex_surjective z
      rw [hv]
      exact F.orthonormal y
    · intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := unitSquareOnePointComplex_surjective z
      rw [hv, F.span_eq]
      exact congrArg (fun L : E →L[ℝ] E => L.toLinearMap.range) (hP s t)
  · rintro ⟨v, hInf, hV, hSpan⟩
    let Q : ProjectionSquareFrame P D.frame :=
      { frame := v.comp unitSquareOnePointComplex
        orthonormal := fun z => hV (unitSquareOnePointComplex z)
        span_eq := fun z => by
          rcases z with ⟨s, t⟩
          change Submodule.span ℝ (range (v (unitSquareOnePointComplex (s, t)))) = (P.projector (s, t)).toLinearMap.range
          rw [hP]
          exact hSpan _
        bottom := fun t => by
          change v (unitSquareOnePointComplex (0, t)) = D.frame
          rw [(unitSquareOnePointComplex_eq_infty_iff _).mpr (Or.inl rfl), hInf]
        left := fun s => by
          change v (unitSquareOnePointComplex (s, 0)) = D.frame
          rw [(unitSquareOnePointComplex_eq_infty_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), hInf]
        right := fun s => by
          change v (unitSquareOnePointComplex (s, 1)) = D.frame
          rw [(unitSquareOnePointComplex_eq_infty_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))), hInf] }
    refine ⟨Q, fun t => ?_⟩
    change v (unitSquareOnePointComplex (1, t)) = D.frame
    rw [(unitSquareOnePointComplex_eq_infty_iff _).mpr (Or.inr (Or.inl rfl)), hInf]

end

end Uniruledness.AbelianCover
