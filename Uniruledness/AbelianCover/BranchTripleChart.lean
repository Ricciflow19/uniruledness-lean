import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.CubeChartEquationSmooth

/-!
# The local cover where three branch ratios are coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

variable {A : Type u} [CommRing A]

/-- The local ratios using the invertible fourth branch section. -/
def branchLocalRatio (s : Fin 4 → A) (v : Aˣ) (i : Fin 3) : A := (↑(v⁻¹) : A) * s i.castSucc

private theorem branchCubicIdeal_eq (s : Fin 4 → A) (v : Aˣ) (hv : s 3 = (v : A)) :
    Ideal.span (Set.range (branchCubicRelation s)) =
      Ideal.span (Set.range (cubeChartRelation (branchLocalRatio s v) Finset.univ)) := by
  have hInv : s 3 * (↑(v⁻¹) : A) = 1 := by
    rw [hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hMul (i : Fin 3) : branchLocalRatio s v i * s 3 = s i.castSucc := by
    calc
      _ = (s 3 * (↑(v⁻¹) : A)) * s i.castSucc := by unfold branchLocalRatio; ring
      _ = _ := by rw [hInv, one_mul]
  have hRel (i : Fin 3) : branchCubicRelation s i =
      cubeChartRelation (branchLocalRatio s v) Finset.univ i * MvPolynomial.C (s 3) := by
    rw [branchCubicRelation, cubeChartRelation_univ, sub_mul, ← map_mul, hMul]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    rw [hRel, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    have h : cubeChartRelation (branchLocalRatio s v) Finset.univ i =
        MvPolynomial.C (↑(v⁻¹) : A) * branchCubicRelation s i := by
      rw [hRel, mul_comm (MvPolynomial.C (↑(v⁻¹) : A)), mul_assoc,
        ← map_mul, hInv, map_one, mul_one]
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- With an invertible denominator, the ratio equations are the three coordinate cubic equations. -/
noncomputable def branchCubicCoordinateEquiv (s : Fin 4 → A) (v : Aˣ) (hv : s 3 = (v : A)) :
    BranchCubicQuotient s ≃ₐ[A] CubeChartEquationAlgebra (branchLocalRatio s v) Finset.univ :=
  Ideal.quotientEquivAlgOfEq A (branchCubicIdeal_eq s v hv)

variable (k : Type u) [CommRing k] [Algebra k A]

/-- If the three branch ratios form étale coordinates, their character algebra is smooth over the base. -/
theorem branchTripleChart_smooth (s : Fin 4 → A) (v : Aˣ) (hv : s 3 = (v : A))
    [Etale (cubeChartCoordinateMap k A (branchLocalRatio s v))] :
    Smooth (Spec.map (CommRingCat.ofHom
      ((algebraMap A (BranchAlgebra s)).comp (algebraMap k A)))) := by
  let Q := CubeChartEquationAlgebra (branchLocalRatio s v) Finset.univ
  let e : Q ≃ₐ[A] BranchAlgebra s :=
    (branchCubicCoordinateEquiv s v hv).symm.trans (branchCubicQuotientEquiv s v hv)
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let g := Spec.map (CommRingCat.ofHom (algebraMap k Q))
  have h : f ≫ g =
      Spec.map (CommRingCat.ofHom ((algebraMap A (BranchAlgebra s)).comp (algebraMap k A))) := by
    unfold f g
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun r => e.commutes (algebraMap k A r))
  rw [← h]
  let _ : IsIso f := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_hom
  let _ : Smooth g := cubeChartEquation_smooth k A (branchLocalRatio s v) Finset.univ
  infer_instance

end Uniruledness.AbelianCover
