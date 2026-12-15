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

private def genLoopOnSquare (p : GenLoop (Fin 2) X x₀) : C(I × I, X) :=
  (p : C(Fin 2 → I, X)).comp ⟨fun z => ![z.1, z.2], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩

private theorem genLoopOnSquare_eq_base (p : GenLoop (Fin 2) X x₀) (z : I × I)
    (hz : unitSquareOnePointComplex z = ∞) : genLoopOnSquare p z = x₀ := by
  rcases z with ⟨s, t⟩
  apply GenLoop.boundary p
  rcases (unitSquareOnePointComplex_eq_infty_iff (s, t)).mp hz with h | h | h | h
  · exact ⟨0, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨1, Or.inl h⟩
  · exact ⟨1, Or.inr h⟩

private theorem genLoopOnSquare_factors (p : GenLoop (Fin 2) X x₀) :
    Function.FactorsThrough (genLoopOnSquare p) unitSquareOnePointComplex := by
  intro x y h
  by_cases hx : unitSquareOnePointComplex x = ∞
  · exact (genLoopOnSquare_eq_base p x hx).trans
      (genLoopOnSquare_eq_base p y (h.symm.trans hx)).symm
  · rw [unitSquareOnePointComplex_eq_of_ne_infty h hx]

/-- A generalized based loop in two variables descends to the sphere
obtained by collapsing the boundary of the square. -/
def onePointComplexSphereOfGenLoop (p : GenLoop (Fin 2) X x₀) : C(OnePoint ℂ, X) :=
  unitSquareOnePointComplex_isQuotientMap.lift (genLoopOnSquare p) (genLoopOnSquare_factors p)

@[simp] theorem onePointComplexSphereOfGenLoop_apply_square (p : GenLoop (Fin 2) X x₀) (z : I × I) :
    onePointComplexSphereOfGenLoop p (unitSquareOnePointComplex z) = p ![z.1, z.2] :=
  ContinuousMap.congr_fun (unitSquareOnePointComplex_isQuotientMap.lift_comp
    (genLoopOnSquare p) (genLoopOnSquare_factors p)) z

@[simp] theorem onePointComplexSphereOfGenLoop_apply_infty (p : GenLoop (Fin 2) X x₀) :
    onePointComplexSphereOfGenLoop p ∞ = x₀ := by
  have h := (unitSquareOnePointComplex_eq_infty_iff (0, 0)).mpr (Or.inl rfl)
  rw [← h, onePointComplexSphereOfGenLoop_apply_square]
  exact GenLoop.boundary p _ ⟨0, Or.inl rfl⟩

@[simp] theorem onePointComplexGenLoop_sphereOfGenLoop (p : GenLoop (Fin 2) X x₀) :
    onePointComplexGenLoop (onePointComplexSphereOfGenLoop p) (onePointComplexSphereOfGenLoop_apply_infty p) = p := by
  apply Subtype.ext
  ext c
  change onePointComplexSphereOfGenLoop p (unitSquareOnePointComplex (c 0, c 1)) = p c
  rw [onePointComplexSphereOfGenLoop_apply_square]
  congr 1
  funext i
  fin_cases i <;> rfl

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

/-- A square representative with its entire boundary frame fixed gives
a sphere representative with the same orthonormal framing. -/
theorem BasedEuclideanProjectionFamily.exists_framed_sphere_of_relative_frame
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) (p : GenLoop (Fin 2) X x₀)
    (F : ProjectionSquareFrame (D.square p) D.frame) (hTop : ∀ t, F.frame (1, t) = D.frame) :
    let g := onePointComplexSphereOfGenLoop p
    ∃ v : C(OnePoint ℂ, J → E), v ∞ = D.frame ∧
      (∀ z, Orthonormal ℝ (v z)) ∧
      ∀ z, Submodule.span ℝ (range (v z)) = (D.projector (g z)).toLinearMap.range := by
  exact (D.sphereSpinSign_eq_one_iff_frame u hJ (onePointComplexSphereOfGenLoop p)
    (onePointComplexSphereOfGenLoop_apply_infty p)).mp (by
      rw [onePointComplexGenLoop_sphereOfGenLoop]
      exact (D.secondHomotopySpinSign_eq_one_iff_relative_frame u hJ p).mpr ⟨F, hTop⟩)

end

end Uniruledness.AbelianCover
