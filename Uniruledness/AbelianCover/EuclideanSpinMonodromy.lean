import Uniruledness.AbelianCover.EuclideanSpinCover
import Uniruledness.AbelianCover.EuclideanSpinPathConnected
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homotopy.Lifting

/-! The Euclidean Spin double cover detects the sign of the lift of
a loop of oriented orthogonal transformations. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev K (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  euclideanSpinProjectionKernel E

local instance euclideanSpinMonodromyNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinMonodromyNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

private theorem spinKernel_val (a : K E) : a.val.val = 1 ∨ a.val.val = -1 := by
  have h :
      cliffordSpinLinearAction (negativeInnerProductForm E) euclideanClifford_vector_injective a.val =
      LinearMap.id := a.property
  have hA (v : E) : a.val.val * ι (negativeInnerProductForm E) v * star a.val.val =
      (1 : S E).val * ι (negativeInnerProductForm E) v * star (1 : S E).val := by
    rw [← cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective,
      ← cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective, h,
      cliffordSpinLinearAction_one]
  exact cliffordSpin_same_euclidean_action_eq_or_neg a.val 1 hA

private theorem spinKernel_neg_of_ne_one {a : K E} (ha : a ≠ 1) : a.val.val = -1 := by
  rcases spinKernel_val a with h | h
  · exact (ha (Subtype.ext (Subtype.ext h))).elim
  · exact h

private def spinKernelMinusOne (u : sphere (0 : E) 1) : K E := by
  let Q := negativeInnerProductForm E
  have hu : Q (u : E) = -1 := by simp [Q, norm_eq_of_mem_sphere u]
  have h : ι Q (u : E) * ι Q (u : E) ∈ S E := spinGroup.mem_iff.mpr
    ⟨(pinGroup Q).mul_mem (clifford_negativeUnit_mem_pin Q _ hu) (clifford_negativeUnit_mem_pin Q _ hu),
      ι_mul_ι_mem_evenOdd_zero Q _ _⟩
  have hNeg : (-1 : A E) ∈ S E := by simpa only [ι_sq_scalar, hu, map_neg, map_one] using h
  let a : S E := ⟨-1, hNeg⟩
  refine ⟨a, ?_⟩
  change cliffordSpinLinearAction Q euclideanClifford_vector_injective a = LinearMap.id
  ext v
  apply euclideanClifford_vector_injective
  rw [cliffordSpinLinearAction_ι]
  change (-1 : A E) * ι Q v * star (-1 : A E) = ι Q v
  simp

private theorem spinKernelMinusOne_ne_one (u : sphere (0 : E) 1) :
    spinKernelMinusOne u ≠ (1 : K E) := by
  intro h
  have h' := congrArg (fun a : K E => a.val.val) h
  change (-1 : A E) = 1 at h'
  have h'' : (-1 : ℝ) = 1 := FaithfulSMul.algebraMap_injective ℝ (A E) (by simpa using h')
  norm_num at h''

private def spinKernelSign : (K E)ᵐᵒᵖ →* Multiplicative (ZMod 2) := by
  classical
  refine
    { toFun := fun a => if a.unop = 1 then 1 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := ?_ }
  intro a b
  by_cases ha : a.unop = 1
  · have ha' : a = 1 := MulOpposite.unop_injective ha
    simp [ha']
  · by_cases hb : b.unop = 1
    · have hb' : b = 1 := MulOpposite.unop_injective hb
      simp [hb']
    · have hab : (a * b).unop = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        change b.unop.val.val * a.unop.val.val = 1
        rw [spinKernel_neg_of_ne_one hb, spinKernel_neg_of_ne_one ha, neg_mul_neg, one_mul]
      simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_left hab]
      decide

private theorem spinKernelSign_eq_one (a : (K E)ᵐᵒᵖ) :
    spinKernelSign a = 1 ↔ a = 1 := by
  classical
  change (if a.unop = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = 1 ↔ a = 1
  by_cases h : a.unop = 1
  · have ha : a = 1 := MulOpposite.unop_injective h
    simp [ha]
  · have ha : a ≠ 1 := fun ha => h (by rw [ha]; rfl)
    rw [ite_eq_right h]
    exact iff_of_false (by decide) ha

private theorem spinKernelSign_surjective (u : sphere (0 : E) 1) :
    Surjective (spinKernelSign (E := E)) := by
  intro z
  have existsSign (a : ZMod 2) : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  classical
  rcases existsSign z.toAdd with hz | hz
  · change z = 1 at hz
    exact ⟨1, (map_one _).trans hz.symm⟩
  · change z = Multiplicative.ofAdd (1 : ZMod 2) at hz
    refine ⟨MulOpposite.op (spinKernelMinusOne u), ?_⟩
    change (if spinKernelMinusOne u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = z
    rw [ite_eq_right (spinKernelMinusOne_ne_one u), hz]

private def spinIdentityPoint :
    (euclideanSpinProjection (E := E)) ⁻¹' {euclideanSpinProjection (1 : S E)} :=
  ⟨1, mem_singleton _⟩

/-- The lift of a loop of rotations starting at the identity ends
with the sign recorded by this mod-two monodromy homomorphism. -/
def euclideanSpinLoopSign (u : sphere (0 : E) 1) :
    FundamentalGroup (EuclideanRotationSpace E) (euclideanSpinProjection (1 : S E)) →*
      Multiplicative (ZMod 2) :=
  spinKernelSign.comp ((euclideanSpinProjection_isQuotientCovering u).fundamentalGroupToMulOpposite spinIdentityPoint)

/-- Monodromy is trivial precisely when the lift returns to the
identity. -/
theorem euclideanSpinLoopSign_eq_one_iff (u : sphere (0 : E) 1)
    (a : FundamentalGroup (EuclideanRotationSpace E) (euclideanSpinProjection (1 : S E))) :
    euclideanSpinLoopSign u a = 1 ↔
      (euclideanSpinProjection_isCovering u).monodromy a.asHom spinIdentityPoint = spinIdentityPoint := by
  rw [euclideanSpinLoopSign, MonoidHom.comp_apply, spinKernelSign_eq_one]
  exact (euclideanSpinProjection_isQuotientCovering u).fundamentalGroupToMulOpposite_eq_one_iff

/-- In dimension at least two there are loops of each Spin
monodromy sign. -/
theorem euclideanSpinLoopSign_surjective (u : sphere (0 : E) 1)
    (hE : 1 < Module.rank ℝ E) : Surjective (euclideanSpinLoopSign u) := by
  let : PathConnectedSpace (S E) := euclideanSpin_pathConnectedSpace hE u
  exact (spinKernelSign_surjective u).comp
    ((euclideanSpinProjection_isQuotientCovering u).fundamentalGroupToMulOpposite_surjective spinIdentityPoint)

end

end Uniruledness.AbelianCover
