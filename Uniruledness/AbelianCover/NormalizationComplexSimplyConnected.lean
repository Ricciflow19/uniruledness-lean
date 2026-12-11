import Uniruledness.AbelianCover.BranchMeridianKernel
import Uniruledness.AbelianCover.NormalizationPositiveCubeRootCharacter
import Uniruledness.AbelianCover.NormalizationRectangularTripleMeridian

/-!
# The fundamental group of the branched normalization
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic.Quotient
open scoped BigOperators

noncomputable section

private abbrev D := ToricUnramifiedComplexPoints
private abbrev Y := NormalizationUnramifiedComplexPoints
private abbrev π := normalizationUnramifiedComplexProjection
private abbrev a := toricBranchGlobalMeridianBasepoint

private theorem transported_meridians_generate {o : D} (r : Path o a) :
    Subgroup.closure (range (transportedToricBranchMeridianClass r)) = ⊤ := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
  let H := Subgroup.closure (range (transportedToricBranchMeridianClass r))
  have hH : Subgroup.closure (range toricBranchGlobalMeridianClass) ≤ H.comap e.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure ⟨j, rfl⟩
  rw [toricBranchGlobalMeridianClass_closure_eq_top] at hH
  apply top_le_iff.mp
  intro g _
  obtain ⟨u, rfl⟩ := e.surjective g
  exact hH (Subgroup.mem_top u)

private theorem inertiaLabel_castSucc (j : Fin 3) : inertiaLabel j.castSucc = Pi.single j 1 := by
  rw [inertiaLabel_table]
  funext k
  fin_cases j <;> fin_cases k <;> decide

private def normalizationCharacterKernelEquiv (q : Y) :
    (normalizationMonodromyCharacter (π q) ⟨q, rfl⟩).ker ≃+
      Additive (normalizationUnramifiedComplexMonodromyHom (π q) ⟨q, rfl⟩).ker :=
  let h (v : Additive (FundamentalGroup D (π q))) :=
    normalizationMonodromyCharacter_eq_zero_iff (π q) ⟨q, rfl⟩ v
  { toFun := fun u => Additive.ofMul ⟨u.val.toMul, (h u.val).mp u.property⟩
    invFun := fun v => ⟨Additive.ofMul v.toMul.val, (h (Additive.ofMul v.toMul.val)).mpr v.toMul.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => congrArg Additive.ofMul (Subtype.ext rfl)
    map_add' := fun _ _ => congrArg Additive.ofMul (Subtype.ext rfl) }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 41000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The computed labels and filled triple meridians present the trivial
group as soon as the base complement group is commutative. -/
theorem normalizationFundamentalGroup_subsingleton_of_global_commutation
    (hComm : ∀ g h : FundamentalGroup D a, Commute g h) (q : Y) :
    Subsingleton (FundamentalGroup normalizationComplexPoints q.val) := by
  letI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    toricComplexBranchComplement_isOpen_isPathConnected.2
  let r : Path (π q) a := PathConnectedSpace.somePath _ _
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
  let G := FundamentalGroup D (π q)
  letI : CommGroup G :=
    { (inferInstance : Group G) with
      mul_comm := fun g h => by
        apply e.symm.injective
        rw [map_mul, map_mul]
        exact hComm (e.symm g) (e.symm h) }
  let m (j : Fin 4) : Additive G := Additive.ofMul (transportedToricBranchMeridianClass r (Fin.rev j))
  let φ := normalizationMonodromyCharacter (π q) ⟨q, rfl⟩
  have hRange : Additive.toMul ⁻¹' range (transportedToricBranchMeridianClass r) = range m := by
    ext v
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Fin.rev i, ?_⟩
      change Additive.ofMul (transportedToricBranchMeridianClass r (Fin.rev (Fin.rev i))) = v
      rw [Fin.rev_rev]
      exact congrArg Additive.ofMul hi
    · rintro ⟨i, hi⟩
      exact ⟨Fin.rev i, congrArg Additive.toMul hi⟩
  have hGen : AddSubgroup.closure (range m) = ⊤ := by
    rw [← hRange, ← Subgroup.toAddSubgroup_closure, transported_meridians_generate] <;> rfl
  have hProduct := congrArg e toricBranchGlobalMeridianClass_ordered_product_eq_one
  simp only [map_mul, map_one] at hProduct
  have hRev : m 3 + m 2 + m 1 + m 0 = 0 := by
    change transportedToricBranchMeridianClass r (Fin.rev 3) * transportedToricBranchMeridianClass r (Fin.rev 2) *
      transportedToricBranchMeridianClass r (Fin.rev 1) * transportedToricBranchMeridianClass r (Fin.rev 0) = 1
    rw [show Fin.rev (3 : Fin 4) = 0 by decide, show Fin.rev (2 : Fin 4) = 1 by decide,
      show Fin.rev (1 : Fin 4) = 2 by decide, show Fin.rev (0 : Fin 4) = 3 by decide]
    exact hProduct
  have hDiagonal : ∑ j, m j = 0 := calc
    _ = m 3 + m 2 + m 1 + m 0 := by rw [Fin.sum_univ_four]; abel
    _ = 0 := hRev
  have hLabel (j : Fin 3) : φ (m j.castSucc) = Pi.single j 1 := by
    change φ (Additive.ofMul (transportedToricBranchMeridianClass r (Fin.rev j.castSucc))) = _
    rw [transportedToricBranchMeridianClass_fromPath, normalizationRectangleMeridian_character_of_reference,
      Fin.rev_rev, inertiaLabel_castSucc]
  let E := normalizationCharacterKernelEquiv q
  let F := normalizationFundamentalGroup_from_monodromyKernel q
  let g := F.toAdditive.comp E.toAddMonoidHom
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨v, hv⟩ := normalizationFundamentalGroup_from_monodromyKernel_surjective q y.toMul
    obtain ⟨u, hu⟩ := E.surjective (Additive.ofMul v)
    refine ⟨u, ?_⟩
    change Additive.ofMul (F (E u).toMul) = y
    rw [hu]
    exact congrArg Additive.ofMul hv
  have hTriple (j : Fin 4) : ∃ u : φ.ker, u.val = (3 : ℤ) • m j ∧ g u = 0 := by
    obtain ⟨v, hv, hV⟩ := normalizationFundamentalGroup_kills_rectangular_triple_meridian q r j
    let u := E.symm (Additive.ofMul v)
    refine ⟨u, ?_, ?_⟩
    · change Additive.ofMul v.val = (3 : ℤ) • Additive.ofMul (transportedToricBranchMeridianClass r (Fin.rev j))
      rw [hv]
      exact congrArg Additive.ofMul
        (zpow_natCast (transportedToricBranchMeridianClass r (Fin.rev j)) 3).symm
    · change Additive.ofMul (F (E u).toMul) = 0
      rw [show E u = Additive.ofMul v from E.apply_symm_apply _]
      change Additive.ofMul (normalizationFundamentalGroup_from_monodromyKernel q v) = 0
      rw [hV] <;> rfl
  have hQ := cubicMeridianKernel_quotient_subsingleton m φ hGen hDiagonal hLabel g hg hTriple
  exact ⟨fun x y => congrArg Additive.toMul (hQ.allEq (Additive.ofMul x) (Additive.ofMul y))⟩

/-- A single unramified basepoint suffices to test simple connectedness
of the entire normalization. -/
theorem normalizationComplexPoints_simplyConnected_of_global_commutation
    (hComm : ∀ g h : FundamentalGroup D a, Commute g h) : SimplyConnectedSpace normalizationComplexPoints := by
  letI : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp normalizationComplexUnramified_isPathConnected
  letI := normalizationComplexPoints_pathConnected
  let q : Y := Classical.choice inferInstance
  letI := normalizationFundamentalGroup_subsingleton_of_global_commutation hComm q
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun y P => Path.Homotopic.Quotient.eq.mp ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y q.val)
  exact congrArg FundamentalGroup.toPath (e.injective (Subsingleton.elim
    (e (FundamentalGroup.fromPath (mk P))) (e (FundamentalGroup.fromPath (mk (Path.refl y))))))

end

end Uniruledness.AbelianCover
