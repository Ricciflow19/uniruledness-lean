import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.ToricCartierChernCocycles

/-!
# Logarithmic differentials of transition units on a scheme cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u v

noncomputable section

variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (A : X.Opensᵒᵖ ⥤ CommAlgCat.{u} K)
variable {I : Type v} [DecidableEq I] (U : I → X.Opens)

abbrev CechSectionUnit (J : Finset I) := (A.obj (op (J.inf U)))ˣ

/-- Restriction of a unit to a smaller intersection. -/
def cechSectionUnitRes {J T : Finset I} (h : J ⊆ T) :
    CechSectionUnit A U J →* CechSectionUnit A U T :=
  Units.map (A.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (h hi))).op).hom.toMonoidHom

/-- Transition units on the pair intersections with the multiplicative
cocycle equation on the triple intersections. -/
structure CechUnitTransitions where
  unit (i j : I) : CechSectionUnit A U {i, j}
  cocycle (i j k : I) :
    cechSectionUnitRes A U (T := {i, j, k}) (by simp) (unit i j) *
      cechSectionUnitRes A U (T := {i, j, k}) (by simp) (unit j k) =
    cechSectionUnitRes A U (T := {i, j, k}) (by simp) (unit i k)

variable {Index : Type} [DecidableEq Index] (V : Index → X.Opens)

private theorem cechRes_unitDLog {J T : Finset Index} (h : J ⊆ T) (x : CechSectionUnit A V J) :
    modulePresheafCechRes (A ⋙ cotangentModuleFunctor K) V h (unitDLog K x) =
      unitDLog K (cechSectionUnitRes A V h x) :=
  cotangentOfAlgHom_unitDLog K _ x

/-- The logarithmic derivative of a transition cocycle, read as an
ordinary relative differential on each overlap. -/
def cotangentCechUnitCochain (c : CechUnitTransitions A V) :
    ModulePresheafCechOne (A ⋙ cotangentModuleFunctor K) V :=
  fun i j => unitDLog K (c.unit i j)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
theorem cotangentCechUnitCochain_closed (c : CechUnitTransitions A V) :
    modulePresheafCechDifferentialOne (A ⋙ cotangentModuleFunctor K) V
      (cotangentCechUnitCochain A V c) = 0 := by
  funext i j k
  let T : Finset Index := {i, j, k}
  let x := cechSectionUnitRes A V (T := T) (by simp [T]) (c.unit i j)
  let y := cechSectionUnitRes A V (T := T) (by simp [T]) (c.unit j k)
  let z := cechSectionUnitRes A V (T := T) (by simp [T]) (c.unit i k)
  have h : x * y = z := c.cocycle i j k
  have hd := congrArg (unitDLog K) h
  rw [unitDLog_mul] at hd
  change modulePresheafCechRes (A ⋙ cotangentModuleFunctor K) V (T := T) (by simp [T])
        (unitDLog K (c.unit j k)) -
      modulePresheafCechRes (A ⋙ cotangentModuleFunctor K) V (T := T) (by simp [T])
        (unitDLog K (c.unit i k)) +
      modulePresheafCechRes (A ⋙ cotangentModuleFunctor K) V (T := T) (by simp [T])
        (unitDLog K (c.unit i j)) = 0
  rw [cechRes_unitDLog, cechRes_unitDLog, cechRes_unitDLog]
  change unitDLog K y - unitDLog K z + unitDLog K x = 0
  rw [← hd]
  abel

set_option maxHeartbeats 2350000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing local frames changes the differential cocycle by the
ordinary Čech coboundary of the logarithmic frame-change units. -/
theorem cotangentCechUnitCochain_frameChange (c c' : CechUnitTransitions A V)
    (a : ∀ i : Index, CechSectionUnit A V {i})
    (h : ∀ i j,
      c'.unit i j * cechSectionUnitRes A V (T := {i, j}) (by simp) (a i) =
        c.unit i j * cechSectionUnitRes A V (T := {i, j}) (by simp) (a j)) :
    cotangentCechUnitCochain A V c' - cotangentCechUnitCochain A V c =
      modulePresheafCechDifferentialZero (A ⋙ cotangentModuleFunctor K) V
        (fun i => unitDLog K (a i)) := by
  funext i j
  let p := cechSectionUnitRes A V (T := {i, j}) (by simp) (a i)
  let q := cechSectionUnitRes A V (T := {i, j}) (by simp) (a j)
  have hb : c'.unit i j * p = c.unit i j * q := h i j
  have hLog := congrArg (unitDLog K) hb
  rw [unitDLog_mul, unitDLog_mul] at hLog
  change unitDLog K (c'.unit i j) - unitDLog K (c.unit i j) =
      modulePresheafCechRes (A ⋙ cotangentModuleFunctor K) V (T := {i, j}) (by simp) (unitDLog K (a j)) -
        modulePresheafCechRes (A ⋙ cotangentModuleFunctor K) V (T := {i, j}) (by simp) (unitDLog K (a i))
  rw [cechRes_unitDLog, cechRes_unitDLog]
  change unitDLog K (c'.unit i j) - unitDLog K (c.unit i j) = unitDLog K q - unitDLog K p
  calc
    _ = (unitDLog K (c'.unit i j) + unitDLog K p) -
        (unitDLog K (c.unit i j) + unitDLog K p) := by abel
    _ = _ := by rw [hLog]; abel

/-- The first cotangent Čech class represented by logarithmic
differentials of the transition functions. -/
def cotangentCechUnitClass (c : CechUnitTransitions A V) :
    ModulePresheafCechHOne (A ⋙ cotangentModuleFunctor K) V :=
  Submodule.Quotient.mk
    ⟨cotangentCechUnitCochain A V c, cotangentCechUnitCochain_closed A V c⟩

set_option maxHeartbeats 2550000 in
set_option backward.isDefEq.respectTransparency false in
theorem cotangentCechUnitClass_frameChange (c c' : CechUnitTransitions A V)
    (a : ∀ i : Index, CechSectionUnit A V {i})
    (h : ∀ i j,
      c'.unit i j * cechSectionUnitRes A V (T := {i, j}) (by simp) (a i) =
        c.unit i j * cechSectionUnitRes A V (T := {i, j}) (by simp) (a j)) :
    cotangentCechUnitClass A V c' = cotangentCechUnitClass A V c := by
  unfold cotangentCechUnitClass
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨fun i => unitDLog K (a i), Subtype.ext ?_⟩
  exact (cotangentCechUnitCochain_frameChange A V c c' a h).symm

end

end Uniruledness.AbelianCover
