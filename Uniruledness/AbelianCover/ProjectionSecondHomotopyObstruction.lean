import Uniruledness.AbelianCover.ProjectionSquareHomotopy
import Uniruledness.AbelianCover.ProjectionSquareConcatenation
import Uniruledness.AbelianCover.RelativePiTwoObstruction

/-! The mod-two obstruction of a family of real projection ranges
is additive on based second homotopy classes. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology unitInterval
open scoped Topology.Homotopy

noncomputable section

variable {X : Type*} [TopologicalSpace X] {x₀ : X}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A continuous constant-rank family of idempotents with a fixed
orthonormal basis of the range at the basepoint. -/
structure BasedEuclideanProjectionFamily (X E : Type*) [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x₀ : X) (J : Type*) [Fintype J] where
  projector : C(X, E →L[ℝ] E)
  idempotent : ∀ z w, projector z (projector z w) = projector z w
  rank : ∀ z, Module.finrank ℝ (projector z).toLinearMap.range = Fintype.card J
  frame : J → E
  orthonormal : Orthonormal ℝ frame
  span_eq : Submodule.span ℝ (range frame) = (projector x₀).toLinearMap.range

private abbrev Coord := EuclideanSpace ℝ J
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))

local instance projectionSecondHomotopyNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance projectionSecondHomotopyNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

private def squareToCube : C(I × I, Fin 2 → I) := ⟨fun z => ![z.1, z.2], by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd⟩

private theorem squareToCube_bottom (t : I) : squareToCube (0, t) ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inl rfl⟩
private theorem squareToCube_top (t : I) : squareToCube (1, t) ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inr rfl⟩
private theorem squareToCube_left (s : I) : squareToCube (s, 0) ∈ Cube.boundary (Fin 2) :=
  ⟨1, Or.inl rfl⟩
private theorem squareToCube_right (s : I) : squareToCube (s, 1) ∈ Cube.boundary (Fin 2) :=
  ⟨1, Or.inr rfl⟩

/-- Pull a projection family back to a square representing a based
second homotopy class. -/
def BasedEuclideanProjectionFamily.square (D : BasedEuclideanProjectionFamily X E x₀ J)
    (p : GenLoop (Fin 2) X x₀) : BasedProjectionSquare (D.projector x₀) (Fintype.card J) where
  projector := D.projector.comp ((p : C(Fin 2 → I, X)).comp squareToCube)
  idempotent z w := D.idempotent (p (squareToCube z)) w
  rank z := D.rank (p (squareToCube z))
  bottom t := congrArg D.projector (GenLoop.boundary p _ (squareToCube_bottom t))
  top t := congrArg D.projector (GenLoop.boundary p _ (squareToCube_top t))
  left s := congrArg D.projector (GenLoop.boundary p _ (squareToCube_left s))
  right s := congrArg D.projector (GenLoop.boundary p _ (squareToCube_right s))

@[simp] theorem BasedEuclideanProjectionFamily.square_projector_apply
    (D : BasedEuclideanProjectionFamily X E x₀ J) (p : GenLoop (Fin 2) X x₀) (s t : I) :
    (D.square p).projector (s, t) = D.projector (p ![s, t]) := rfl

private def BasedEuclideanProjectionFamily.squareHomotopy (D : BasedEuclideanProjectionFamily X E x₀ J)
    {p q : GenLoop (Fin 2) X x₀}
    (H : (p : C(Fin 2 → I, X)).HomotopyRel (q : C(Fin 2 → I, X)) (Cube.boundary (Fin 2))) :
    BasedProjectionSquareHomotopy (D.square p) (D.square q) := by
  let k : C(I × I × I, I × (Fin 2 → I)) := ⟨fun z => (z.2.1, squareToCube (z.1, z.2.2)),
    (continuous_fst.comp continuous_snd).prodMk
      (squareToCube.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  refine ⟨D.projector.comp (H.toContinuousMap.comp k),
    (fun z w => D.idempotent (H (k z)) w), (fun z => D.rank (H (k z))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact congrArg D.projector (H.apply_zero (squareToCube (s, t)))
  · intro s t
    exact congrArg D.projector (H.apply_one (squareToCube (s, t)))
  all_goals
    intro a t
    apply congrArg D.projector
    first
    | exact (H.eq_fst a (squareToCube_bottom t)).trans (GenLoop.boundary p _ (squareToCube_bottom t))
    | exact (H.eq_fst a (squareToCube_top t)).trans (GenLoop.boundary p _ (squareToCube_top t))
    | exact (H.eq_fst t (squareToCube_left a)).trans (GenLoop.boundary p _ (squareToCube_left a))
    | exact (H.eq_fst t (squareToCube_right a)).trans (GenLoop.boundary p _ (squareToCube_right a))

omit [FiniteDimensional ℝ E] in
private theorem basedProjectionSquare_eq_of_projector {P₀ : E →L[ℝ] E} {r : ℕ}
    {P Q : BasedProjectionSquare P₀ r} (h : P.projector = Q.projector) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem squareToCube_update (s t v : I) :
    Function.update (squareToCube (s, t)) 1 v = squareToCube (s, v) := by
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [DecidableEq J] in
private theorem BasedEuclideanProjectionFamily.square_transAt (D : BasedEuclideanProjectionFamily X E x₀ J)
    (p q : GenLoop (Fin 2) X x₀) : D.square (GenLoop.transAt 1 p q) = (D.square p).concat (D.square q) := by
  apply basedProjectionSquare_eq_of_projector
  apply ContinuousMap.ext
  rintro ⟨s, t⟩
  rw [BasedProjectionSquare.concat_projector]
  change D.projector (GenLoop.transAt 1 p q (squareToCube (s, t))) = _
  rw [GenLoop.transAt, GenLoop.coe_copy]
  change D.projector (if t.val ≤ 1 / 2 then p _ else q _) = _
  split_ifs
  · rw [squareToCube_update]
    rfl
  · rw [squareToCube_update]
    rfl

private def BasedEuclideanProjectionFamily.chooseFrame (D : BasedEuclideanProjectionFamily X E x₀ J)
    (P : BasedProjectionSquare (D.projector x₀) (Fintype.card J)) : ProjectionSquareFrame P D.frame :=
  Classical.choice (projectionSquareFrame_exists P D.frame D.orthonormal D.span_eq)

private def BasedEuclideanProjectionFamily.squareSign (D : BasedEuclideanProjectionFamily X E x₀ J)
    (u : sphere (0 : Coord (J := J)) 1) (P : BasedProjectionSquare (D.projector x₀) (Fintype.card J)) :
    Multiplicative (ZMod 2) :=
  euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk (D.chooseFrame P).topLoop))

private theorem BasedEuclideanProjectionFamily.squareSign_eq {D : BasedEuclideanProjectionFamily X E x₀ J}
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J)
    {P : BasedProjectionSquare (D.projector x₀) (Fintype.card J)} (F : ProjectionSquareFrame P D.frame) :
    D.squareSign u P = euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk F.topLoop)) :=
  (D.chooseFrame P).topLoop_spinSign_eq F u hJ

private def BasedEuclideanProjectionFamily.signOnPiTwo
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) : HomotopyGroup (Fin 2) X x₀ → Multiplicative (ZMod 2) :=
  Quotient.lift (fun p => D.squareSign u (D.square p)) (fun _ _ ⟨H⟩ =>
    (D.squareHomotopy H).topLoop_spinSign_eq (D.chooseFrame _) (D.chooseFrame _) u hJ)

/-- The boundary Spin sign gives a homomorphism from the based
second homotopy group for a projection family of rank at least three. -/
def BasedEuclideanProjectionFamily.secondHomotopySpinSign
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) : HomotopyGroup (Fin 2) X x₀ →* Multiplicative (ZMod 2) where
  toFun := D.signOnPiTwo u hJ
  map_one' := by
    let P := D.square (GenLoop.const : GenLoop (Fin 2) X x₀)
    let F : ProjectionSquareFrame P D.frame :=
      ⟨ContinuousMap.const _ D.frame, fun _ => D.orthonormal, fun _ => D.span_eq,
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact (D.chooseFrame P).topLoop_spinSign_eq_one_iff_relative_frame u hJ |>.mpr ⟨F, fun _ => rfl⟩
  map_mul' p q := Quotient.inductionOn₂ p q fun a b => by
    have hMul := congrArg (D.signOnPiTwo u hJ) (HomotopyGroup.mul_spec (i := (1 : Fin 2)) (p := a) (q := b))
    refine hMul.trans ?_
    change D.squareSign u (D.square (GenLoop.transAt 1 b a)) =
      D.squareSign u (D.square a) * D.squareSign u (D.square b)
    rw [D.square_transAt b a, BasedEuclideanProjectionFamily.squareSign_eq u hJ
      ((D.chooseFrame (D.square b)).concat (D.chooseFrame (D.square a))),
      ProjectionSquareFrame.concat_topLoop_spinSign]
    rfl

/-- The additive form of the mod-two obstruction, ready for the
relative second-homotopy quotient. -/
def BasedEuclideanProjectionFamily.secondHomotopySpinObstruction
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) : Additive (HomotopyGroup (Fin 2) X x₀) →+ ZMod 2 :=
  (D.secondHomotopySpinSign u hJ).toAdditive

/-- A second homotopy class has zero projection obstruction exactly
when the base orthonormal frame extends over the square relative to
its whole boundary. -/
theorem BasedEuclideanProjectionFamily.secondHomotopySpinSign_eq_one_iff_relative_frame
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) (p : GenLoop (Fin 2) X x₀) :
    D.secondHomotopySpinSign u hJ (Quotient.mk'' p) = 1 ↔
      ∃ F : ProjectionSquareFrame (D.square p) D.frame, ∀ t, F.frame (1, t) = D.frame :=
  (D.chooseFrame (D.square p)).topLoop_spinSign_eq_one_iff_relative_frame u hJ

/-- A boundary class with odd projection obstruction makes every
relative second-homotopy class representable by a square with an
orthonormal frame fixed along its entire boundary. -/
theorem BasedEuclideanProjectionFamily.relativePiTwo_has_framed_representatives
    (D : BasedEuclideanProjectionFamily X E x₀ J) (u : sphere (0 : Coord (J := J)) 1)
    (hJ : 3 ≤ Fintype.card J) {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (f : C(Y, X)) (hf : f y₀ = x₀) :
    let inc : Additive (HomotopyGroup (Fin 2) Y y₀) →+ Additive (HomotopyGroup (Fin 2) X x₀) :=
      (homotopyGroupInducedMap (N := Fin 2) f hf).toAdditive
    (∃ a, D.secondHomotopySpinObstruction u hJ (inc a) = 1) →
      ∀ q : Additive (HomotopyGroup (Fin 2) X x₀) ⧸ inc.range,
        ∃ p : GenLoop (Fin 2) X x₀,
          QuotientAddGroup.mk' inc.range (Additive.ofMul (Quotient.mk'' p)) = q ∧
          ∃ F : ProjectionSquareFrame (D.square p) D.frame, ∀ t, F.frame (1, t) = D.frame := by
  intro inc hOdd q
  let ob := D.secondHomotopySpinObstruction u hJ
  obtain ⟨a, ha⟩ := relativeQuotient_has_zero_modTwo_representatives inc ob hOdd q
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.val.toMul
  have hA : Additive.ofMul (Quotient.mk'' p : HomotopyGroup (Fin 2) X x₀) = a.val :=
    congrArg Additive.ofMul hp
  refine ⟨p, ?_, (D.secondHomotopySpinSign_eq_one_iff_relative_frame u hJ p).mp ?_⟩
  · exact (congrArg (QuotientAddGroup.mk' inc.range) hA).trans ha
  · have hZero : ob (Additive.ofMul (Quotient.mk'' p : HomotopyGroup (Fin 2) X x₀)) = 0 :=
      hA.symm ▸ a.property
    exact hZero

end

end Uniruledness.AbelianCover
