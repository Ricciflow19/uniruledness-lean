import Uniruledness.AbelianCover.FundamentalGroupCircleRepresentative
import Uniruledness.AbelianCover.MorseAttachingSphereGroups
import Uniruledness.AbelianCover.FundamentalGroupBasepointKernel

/-! The geometrically parametrized fundamental circle loop is a generator
of the fundamental group of the circle. -/

namespace Uniruledness.AbelianCover

open Function Set Path.Homotopic.Quotient

noncomputable section

/-- Every circle class is an integer power of the canonical geometric
circle loop. -/
theorem fundamentalCircleLoop_zpow_surjective :
    Surjective (fun k : ℤ => (FundamentalGroup.fromPath (mk fundamentalCircleLoop)) ^ k) := by
  let D : FundamentalGroup Circle 1 ≃* Multiplicative ℤ :=
    fundamentalGroupSphereEquivInt_of_finrank_two Complex.finrank_real_complex zero_lt_one 1
  let h := D.symm (Multiplicative.ofAdd 1)
  let c := FundamentalGroup.fromPath (mk fundamentalCircleLoop)
  have hPow (g : FundamentalGroup Circle 1) : h ^ Multiplicative.toAdd (D g) = g := by
    apply D.injective
    rw [map_zpow, show D h = Multiplicative.ofAdd 1 from D.apply_symm_apply _]
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (D g) • (1 : ℤ) = Multiplicative.toAdd (D g)
    simp
  obtain ⟨f, hf, hF⟩ := exists_circle_map_representing_fundamentalGroup (1 : Circle) h
  let F := FundamentalGroup.mapOfEq f hf
  let n := Multiplicative.toAdd (D c)
  have hc : c = h ^ n := (hPow c).symm
  have he : F c = h := hF
  rw [hc, map_zpow] at he
  have hInt : n * Multiplicative.toAdd (D (F h)) = 1 := by
    have h' := congrArg (Multiplicative.toAdd ∘ D) he
    change Multiplicative.toAdd (D (F h ^ n)) = Multiplicative.toAdd (D h) at h'
    rw [map_zpow, show D h = Multiplicative.ofAdd 1 from D.apply_symm_apply _] at h'
    exact h'
  intro g
  change ∃ k : ℤ, c ^ k = g
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hInt with hn | hn
  · exact ⟨Multiplicative.toAdd (D g), by rw [hc, show n = 1 from hn, zpow_one]; exact hPow g⟩
  · refine ⟨-Multiplicative.toAdd (D g), ?_⟩
    rw [hc, show n = -1 from hn, zpow_neg_one, inv_zpow, zpow_neg, inv_inv]
    exact hPow g

/-- Any transported loop through a circle map belongs to a normal
subgroup which contains the transported canonical circle class. -/
theorem transportedLoop_mem_normal_of_circle_core
    {M : Type*} [TopologicalSpace M] {o : M} (N : Subgroup (FundamentalGroup M o)) [N.Normal]
    (g : C(Circle, M)) (r : Path o (g 1))
    (h : transportedLoop r (fundamentalCircleLoop.map g.continuous) ∈ N)
    {z : Circle} (s : Path o (g z)) (p : Path z z) :
    transportedLoop s (p.map g.continuous) ∈ N := by
  let k := PathConnectedSpace.somePath (1 : Circle) z
  let q := (k.trans p).trans k.symm
  let F := (FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm).toMonoidHom.comp
    (FundamentalGroup.map g 1)
  have hMap (w : Path (1 : Circle) 1) :
      F (FundamentalGroup.fromPath (mk w)) = transportedLoop r (w.map g.continuous) := by
    change FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
      (FundamentalGroup.fromPath (mk (w.map g.continuous))) = _
    exact fundamentalGroup_conjugate_fromPath r _
  have hG : F (FundamentalGroup.fromPath (mk q)) ∈ N := by
    obtain ⟨j, hj⟩ := fundamentalCircleLoop_zpow_surjective (FundamentalGroup.fromPath (mk q))
    rw [← hj, map_zpow, hMap]
    exact zpow_mem h _
  have hEq : transportedLoop r (q.map g.continuous) =
      transportedLoop (r.trans (k.map g.continuous)) (p.map g.continuous) := by
    unfold transportedLoop
    rw [show q.map g.continuous = ((k.map g.continuous).trans (p.map g.continuous)).trans
      (k.map g.continuous).symm by simp [q, Path.map_trans, Path.map_symm]]
    simp only [mk_trans, mk_symm, pathQuotient_symm_of_trans, trans_assoc]
  rw [hMap, hEq] at hG
  exact (transportedLoop_mem_normal_iff N _ s _).mp hG

end

end Uniruledness.AbelianCover
