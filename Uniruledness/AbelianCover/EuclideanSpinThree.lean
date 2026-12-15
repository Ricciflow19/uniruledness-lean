import Uniruledness.AbelianCover.CliffordSpinThreeQuaternion
import Uniruledness.AbelianCover.EuclideanCliffordTopology
import Uniruledness.AbelianCover.SimplyConnectedSphere

/-! In rank three the Euclidean Spin group is homeomorphic to the
unit sphere of the quaternions and hence is simply connected. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology
open scoped Quaternion

noncomputable section

private abbrev Three := EuclideanSpace ℝ (Fin 3)

private def rawThreeCoordinates : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1.1, v.1.2, v.2]
  invFun v := ((v 0, v 1), v 2)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private def rawThreeIsometry : spinThreeForm.IsometryEquiv (negativeInnerProductForm Three) where
  toLinearEquiv := rawThreeCoordinates.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  map_app' v := by
    rw [negativeInnerProductForm_apply, EuclideanSpace.real_norm_sq_eq]
    rw [Fin.sum_univ_three]
    change -(v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2) = spinThreeForm v
    simp [spinThreeForm, CliffordAlgebraQuaternion.Q_apply]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)

local instance euclideanSpinThreeNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinThreeNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

private def rawThreeIsometryOfFinrank (hE : Module.finrank ℝ E = 3) :
    spinThreeForm.IsometryEquiv (negativeInnerProductForm E) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  refine rawThreeIsometry.trans ⟨b.repr.symm.toLinearEquiv, ?_⟩
  intro v
  simp [negativeInnerProductForm_apply]

local instance euclideanSpinThreeQuaternionFinite : FiniteDimensional ℝ ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.finiteDimensional

private abbrev UnitQuaternion := sphere (0 : ℍ[ℝ]) 1

private theorem quaternion_normSq_of_mem_sphere (q : UnitQuaternion) :
    Quaternion.normSq q.val = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere q, one_mul]

private theorem quaternion_mem_sphere_of_normSq {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q ∈ UnitQuaternion := by
  rw [mem_sphere_zero_iff_norm]
  rw [Quaternion.normSq_eq_norm_mul_self] at hq
  nlinarith [norm_nonneg q]

/-- A Euclidean Spin group in rank three is homeomorphic to the unit
quaternions. -/
def euclideanSpinThreeQuaternionHomeomorph (hE : Module.finrank ℝ E = 3) :
    UnitQuaternion ≃ₜ S E := by
  let I := rawThreeIsometryOfFinrank hE
  let F := equivOfIsometry I
  let L := F.toAlgHom.comp quaternionToSpinThreeClifford
  let g : UnitQuaternion → S E := fun q =>
    ⟨L q.val, cliffordMap_mem_spin I.toIsometry
      ((quaternionToSpinThreeClifford_mem_iff q.val).mpr (quaternion_normSq_of_mem_sphere q))⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hi : Injective g := by
    intro a b h
    have hF : F (quaternionToSpinThreeClifford a.val) = F (quaternionToSpinThreeClifford b.val) :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply quaternionEquivSpinThreeEven.injective
    apply Subtype.ext
    exact F.injective hF
  have hs : Surjective g := by
    intro a
    let b := F.symm a.val
    have hb : b ∈ spinGroup spinThreeForm := by
      change F.symm a.val ∈ spinGroup spinThreeForm
      rw [show F.symm = equivOfIsometry I.symm from equivOfIsometry_symm I]
      exact cliffordMap_mem_spin I.symm.toIsometry a.property
    obtain ⟨q, hq⟩ := quaternionEquivSpinThreeEven.surjective ⟨b, spinGroup.mem_even hb⟩
    have hQ : quaternionToSpinThreeClifford q = b := congrArg Subtype.val hq
    have hN : Quaternion.normSq q = 1 :=
      (quaternionToSpinThreeClifford_mem_iff q).mp (hQ.symm ▸ hb)
    refine ⟨⟨q, quaternion_mem_sphere_of_normSq hN⟩, Subtype.ext ?_⟩
    change F (quaternionToSpinThreeClifford q) = a.val
    rw [hQ, F.apply_symm_apply]
  exact (Equiv.ofBijective g ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap

/-- The Euclidean Spin group is simply connected in rank three. -/
theorem euclideanSpinThree_simplyConnectedSpace (hE : Module.finrank ℝ E = 3) :
    SimplyConnectedSpace (S E) := by
  let : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) :=
    ⟨Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin⟩
  let q : UnitQuaternion := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  exact (euclideanSpinThreeQuaternionHomeomorph hE).toHomotopyEquiv.simplyConnectedSpace_iff.mp
    (simplyConnectedSpace_unitSphere (d := 3) (by decide) q)

end

end Uniruledness.AbelianCover
