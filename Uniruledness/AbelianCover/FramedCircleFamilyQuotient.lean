import Uniruledness.AbelianCover.FramedCircleFamilyCoreNormalGenerators
import Uniruledness.AbelianCover.FramedTubeSphereSurgeryClass
import Uniruledness.AbelianCover.FreeHomotopyOfTransportedCircleClasses

/-! The marked common exterior identifies the original fundamental
group with a group mapping to the final surgery manifold. The map
kills every actual framed core. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace Path.Homotopic.Quotient
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [T2Space M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (J n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

local instance quotientSphereDimension : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 11000000 in
/-- At any basepoint in the common exterior, the surgery map
agrees with the actual exterior inclusion and kills the transported
classes of every geometric core with arbitrary reference paths. -/
theorem exists_core_killing_fundamentalGroup_map
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1) (ha : 0 < a) (hab : a < b)
    (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (x : circleFamilySurgeryExterior a hρ) :
    let U := circleFamilySurgeryExterior a hρ
    let j : C(U, Y) := ⟨S.exterior, S.exterior_local.contMDiff.continuous⟩
    let k : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ L : FundamentalGroup M x.val →* FundamentalGroup Y (j x),
      PathConnectedSpace U ∧ L.comp (FundamentalGroup.map k x) = FundamentalGroup.map j x ∧
      ∀ i (r : Path x.val ((A i).core 1)),
        L (transportedLoop r (fundamentalCircleLoop.map (A i).core.continuous)) = 1 := by
  intro U j k
  let := circleSurgeryCapEuclideanChartedSpace n b
  obtain ⟨hPath, hBij⟩ := framedCircleFamilyExterior_fundamentalGroup_bijective hn q₀ A hDisj
    ha hab hRad ρ hρ hRadius hBelow hOff
  let : PathConnectedSpace U := hPath
  let F := MulEquiv.ofBijective (FundamentalGroup.map k x) (hBij x)
  let L := (FundamentalGroup.map j x).comp F.symm.toMonoidHom
  have hL : L.comp (FundamentalGroup.map k x) = FundamentalGroup.map j x := by
    apply MonoidHom.ext
    intro g
    exact congrArg (FundamentalGroup.map j x) (F.symm_apply_apply g)
  refine ⟨L, hPath, hL, fun i r => ?_⟩
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc := ha.trans hac
  let v : Euc (n + 1) := c • q₀.val
  have hv : ‖v‖ = c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mem_sphere_zero_iff_norm.mp q₀.property, mul_one]
  have hvR : ‖v‖ < (A i).radius := hv.trans_lt (hcb.trans (hRad i))
  let g₀ := framedTubeTranslatedSphere (A i).tube (A i).tube_source (ContinuousMap.id Circle) v hvR
  have hSrc (p : Circle) : (p, v) ∈ (A i).tube.source := (A i).tube_source.symm ▸
    ⟨mem_univ _, mem_ball_zero_iff.mpr hvR⟩
  have hIn (p : Circle) : g₀ p ∈ U := by
    intro l
    by_cases he : l = i
    · subst l
      change a < ρ i ((A i).tube (p, v))
      rw [hRadius i p v (hv.trans_le hcb.le), hv]
      exact hac
    · change a < ρ l ((A i).tube (p, v))
      rw [hOff l (fun h => disjoint_left.mp (hDisj (Ne.symm he)) ((A i).tube.map_source (hSrc p)) h)]
      exact hab
  let g : C(Circle, U) := ⟨fun p => ⟨g₀ p, hIn p⟩, g₀.continuous.subtype_mk hIn⟩
  let cMap : C(Circle, ℂ × sphere (0 : Euc (n + 1)) 1) :=
    ⟨fun p => (c • p.val, q₀), (continuous_subtype_val.const_smul c).prodMk continuous_const⟩
  have hCap (p : Circle) : cMap p ∈ circleSurgeryCap n b := by
    change ‖c • p.val‖ < b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mem_sphere_zero_iff_norm.mp p.property, mul_one]
    exact hcb
  let cap : C(Circle, circleSurgeryCap n b) := ⟨fun p => ⟨cMap p, hCap p⟩, cMap.continuous.subtype_mk hCap⟩
  let I : C(circleSurgeryCap n b, Y) := ⟨S.cap i, (S.cap_local i).contMDiff.continuous⟩
  have hMap : j.comp g = I.comp cap := ContinuousMap.ext fun p =>
    (S.overlap i (g p) (cap p)).mpr ⟨c, p, q₀, ⟨hac, hcb⟩, rfl, rfl⟩
  have hHom : (A i).core.Homotopic (k.comp g) := by
    have hCore : framedTubeTranslatedSphere (A i).tube (A i).tube_source
        (ContinuousMap.id Circle) 0 (by simpa using (A i).radius_pos) = (A i).core :=
      ContinuousMap.ext (A i).tube_core
    rw [← hCore]
    exact framedTubeTranslatedSphere_homotopic_core (A i).tube (A i).tube_source _ v hvR
  let H := hHom.some
  let τ := PathConnectedSpace.somePath x (g 1)
  let s := (τ.map k.continuous).trans (H.evalAt 1).symm
  have hJoin : (s.trans (H.evalAt 1)).Homotopic (τ.map k.continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp [s, mk_trans, mk_symm, trans_assoc]
  have hTransport : transportedLoop s (fundamentalCircleLoop.map (A i).core.continuous) =
      FundamentalGroup.map k x (transportedLoop τ (fundamentalCircleLoop.map g.continuous)) := by
    rw [fundamentalGroup_map_transportedLoop, Path.map_map]
    rw [← transportedLoop_eq_of_free_homotopy H 1 fundamentalCircleLoop s]
    unfold transportedLoop
    simp only [mk_trans, mk_symm, Path.Homotopic.Quotient.eq.mpr hJoin]
  have hKill : L (transportedLoop s (fundamentalCircleLoop.map (A i).core.continuous)) = 1 := by
    rw [hTransport, ← MonoidHom.comp_apply, hL, fundamentalGroup_map_transportedLoop, Path.map_map]
    have hNull : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fundamentalCircleLoop.map (j.comp g).continuous)) = 1 := by
      rw [hMap, ← Path.map_map fundamentalCircleLoop cap.continuous I.continuous]
      let : SimplyConnectedSpace (circleSurgeryCap n b) :=
        framedSurgeryCap_simplyConnected (by omega : 1 < n) q₀ (ha.trans hab)
      change FundamentalGroup.map I (cap 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fundamentalCircleLoop.map cap.continuous))) = 1
      have hz : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fundamentalCircleLoop.map cap.continuous)) =
          (1 : FundamentalGroup (circleSurgeryCap n b) (cap 1)) := Subsingleton.elim _ _
      exact (congrArg (FundamentalGroup.map I (cap (1 : Circle))) hz).trans (map_one _)
    rw [transportedLoop, ← fundamentalGroup_conjugate_fromPath, hNull, map_one]
  exact (transportedLoop_mem_normal_iff L.ker s r _).mp hKill

set_option maxHeartbeats 6000000 in
/-- Two exterior circle maps which differ by the normal closure of
the retained framed cores become freely homotopic after all those
surgeries. This also realizes an entire algebraic slide sequence
at once upon passing to the retained surgery manifold. -/
theorem circle_homotopic_after_normal_relation
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1) (ha : 0 < a) (hab : a < b)
    (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (x : circleFamilySurgeryExterior a hρ)
    (r : ∀ i, Path x.val ((A i).core 1)) :
    let U := circleFamilySurgeryExterior a hρ
    let j : C(U, Y) := ⟨S.exterior, S.exterior_local.contMDiff.continuous⟩
    let k : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (f g : C(Circle, U)) (p : Path x (f 1)) (q : Path x (g 1)),
      let α := FundamentalGroup.map k x (transportedLoop p (fundamentalCircleLoop.map f.continuous))
      let β := FundamentalGroup.map k x (transportedLoop q (fundamentalCircleLoop.map g.continuous))
      α⁻¹ * β ∈ Subgroup.normalClosure (range (fun i => transportedLoop (r i)
        (fundamentalCircleLoop.map (A i).core.continuous))) →
      (j.comp f).Homotopic (j.comp g) := by
  intro U j k f g p q α β h
  obtain ⟨L, _, hL, hKill⟩ :=
    S.exists_core_killing_fundamentalGroup_map hn q₀ ha hab hRad hDisj hRadius hBelow hOff x
  have hMem : Subgroup.normalClosure (range (fun i => transportedLoop (r i)
      (fundamentalCircleLoop.map (A i).core.continuous))) ≤ L.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact hKill i (r i)
  have he : L (α⁻¹ * β) = 1 := hMem h
  rw [map_mul, map_inv] at he
  have he' : L α = L β := by
    have hEq := congrArg (fun z => L α * z) he
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using hEq.symm
  have hComp (w : FundamentalGroup U x) : L (FundamentalGroup.map k x w) = FundamentalGroup.map j x w :=
    DFunLike.congr_fun hL w
  change L (FundamentalGroup.map k x (transportedLoop p (fundamentalCircleLoop.map f.continuous))) =
    L (FundamentalGroup.map k x (transportedLoop q (fundamentalCircleLoop.map g.continuous))) at he'
  rw [hComp, hComp, fundamentalGroup_map_transportedLoop, fundamentalGroup_map_transportedLoop,
    Path.map_map, Path.map_map] at he'
  exact circle_homotopic_of_equal_transported_classes (p.map j.continuous) (q.map j.continuous) he'

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
