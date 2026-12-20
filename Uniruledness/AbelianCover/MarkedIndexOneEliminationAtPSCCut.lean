import Uniruledness.AbelianCover.MarkedAuxiliaryBirthSurgeryAtPSCCut
import Uniruledness.AbelianCover.MarkedIndexTwoBandDescription
import Uniruledness.AbelianCover.EliminateIndexOneByAuxiliarySurgery
import Uniruledness.AbelianCover.HomotopicMorseBeltCancellation
import Uniruledness.AbelianCover.SimplyConnectedMarkedCircleSurgery

/-! Realize the first index-one elimination at the original marked
levels of a proper seven-dimensional Morse height. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ
private abbrev H := J (Euc 6)
private abbrev L := J (Fin 6 → ℝ)
private abbrev K := J (Fin 7 → ℝ)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  [ChartedSpace (Fin 7 → ℝ) M] [IsManifold K ∞ M]

/-- A framed circle family on one marked level realizes another
marked level, which may be a level of a changed height. -/
def HasExactFramedCircleFamilyBetweenMarks {ι : Type} [Finite ι]
    (f g : M → ℝ) (s u : ℝ)
    (A : RegularLevelAtlas (I := Fin 7) f s 6) (B : RegularLevelAtlas (I := Fin 7) g u 6) : Prop :=
  let X := {x // f x = s}
  let Y := {x // g x = u}
  letI := A.chartedSpace
  letI := B.chartedSpace
  letI := realLinearChartedSpace (M := X) levCoordinates
  letI := realLinearChartedSpace (M := Y) levCoordinates
  ∃ (T : ι → FramedInteriorCircleTube H X 5) (a b : ℝ),
    0 < a ∧ a < b ∧ (∀ i, b < (T i).radius) ∧
    Pairwise (fun i j => Disjoint (T i).tube.target (T j).tube.target) ∧
    ∃ (ρ : ι → X → ℝ) (hρ : ∀ i, Continuous (ρ i)),
      (∀ i p v, ‖v‖ ≤ b → ρ i ((T i).tube (p, v)) = ‖v‖) ∧
      (∀ i t, t ≤ b → ρ i ⁻¹' Iio t = (T i).tube '' (univ ×ˢ ball (0 : Euc 5) t)) ∧
      (∀ i, EqOn (ρ i) (fun _ => b) (T i).tube.targetᶜ) ∧
      Nonempty (FramedCircleFamilySurgeryCover T a b (circleFamilySurgeryExterior a hρ) Y)

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Suppose the last index-one crossing has a marked canceling belt
and the subsequent band consists of a nonempty family of index-two
handles leading to a simply connected PSC level. Insert an auxiliary
index-two/index-three pair near that PSC cut, lift its first surgery,
and cancel the preceding index-one crossing. The new simply connected
PSC middle level is realized by exactly the original number of
index-two surgeries on the mark below the last index-one handle. -/
theorem exists_marked_indexOne_elimination_at_psc_cut
    (hOrient : PositiveJacobianAtlas K M) (q₀ : sphere (0 : Euc 5) 1)
    (f : M → ℝ) (hf : ContMDiff K R ∞ f)
    (hCompact : ∀ a b, IsCompact (f ⁻¹' Icc a b))
    (hFin : {x | mfderiv K R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv K R f x = 0})
    (hMorse : ∀ x, mfderiv K R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin 7) f x) 0).det)
    {s t c : ℝ} (htc : t < c)
    (hRegT : ∀ x, f x = t → mfderiv K R f x ≠ 0)
    (hRegC : ∀ x, f x = c → mfderiv K R f x ≠ 0)
    (hIndex : ∀ x, f x ∈ Icc t c → mfderiv K R f x = 0 →
      morseCriticalIndex (I := Fin 7) f x = 2)
    (hSome : ∃ x, f x ∈ Icc t c ∧ mfderiv K R f x = 0)
    (hPath : PathConnectedSpace {x // f x = t}) (hSC : SimplyConnectedSpace {x // f x = c})
    (A₀ : RegularLevelAtlas (I := Fin 7) f s 6)
    (hCancel : HasHomotopicallyCancelingFramedCoreAtMarkedLevel (n := 4) f s t A₀)
    (D : RegularLevelAtlas (I := Fin 7) (-f) (-c) 6) (hPSC : D.HasPositiveScalarCurvature) :
    ∃ (g : M → ℝ) (Q : Set M) (x y : M) (l u c' : ℝ)
      (B : RegularLevelAtlas (I := Fin 7) g c' 6),
      t < l ∧ l < c ∧ c < u ∧ ContMDiff K R ∞ g ∧
      (∀ a b, IsCompact (g ⁻¹' Icc a b)) ∧ IsCompact Q ∧ EqOn g f Qᶜ ∧
      MapsTo f Q (Ioo l u) ∧ MapsTo g Q (Ioo l u) ∧
      l < g x ∧ g x < c' ∧ c' < g y ∧ g y < u ∧
      mfderiv K R g x = 0 ∧ mfderiv K R g y = 0 ∧
      morseCriticalIndex (I := Fin 7) g x = 2 ∧ morseCriticalIndex (I := Fin 7) g y = 3 ∧
      B.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {z // g z = c'} ∧
      ∃ (k : ℕ) (p : Fin (k + 1) → M), Injective p ∧
        range p = {z | f z ∈ Icc t c ∧ mfderiv K R f z = 0} ∧
        HasExactFramedCircleFamilyBetweenMarks (ι := Fin (k + 1)) f g s c' A₀ B := by
  classical
  obtain ⟨δ, hδ, hWindow⟩ := exists_closed_regular_height_window f hFin c hRegC
  let ε := min (δ / 2) ((c - t) / 2)
  let l := c - ε
  let u := c + ε
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htc))
  have htl : t < l := by dsimp [l]; linarith [min_le_right (δ / 2) ((c - t) / 2)]
  have hlc : l < c := sub_lt_self _ hε
  have hcu : c < u := lt_add_of_pos_right _ hε
  have hδl : c - δ ≤ l := by dsimp [l]; linarith [min_le_left (δ / 2) ((c - t) / 2)]
  have huδ : u ≤ c + δ := by dsimp [u]; linarith [min_le_left (δ / 2) ((c - t) / 2)]
  have hReg (z : M) (hz : f z ∈ Icc l u) : mfderiv K R f z ≠ 0 :=
    hWindow z ⟨hδl.trans hz.1, hz.2.trans huδ⟩
  have hRegL (z : M) (hz : f z = l) : mfderiv K R f z ≠ 0 :=
    hReg z (hz.symm ▸ ⟨le_rfl, hlc.le.trans hcu.le⟩)
  let : SimplyConnectedSpace {x // f x = c} := hSC
  obtain ⟨p⟩ := (inferInstance : Nonempty {x // f x = c})
  obtain ⟨g, Q, x, y, c', B, hg, hCg, hQ, _, hEq, hFQ, hGQ, hlx, hxc, hcy, hyu,
    hxCrit, hyCrit, hIx, hIy, hFinG, hInjG, hMorseG, hOnly, hRegMid, hEqL, _, hPB, hAux⟩ :=
    exists_marked_auxiliary_birth_surgery_at_psc_cut f hf hCompact hFin hInj hMorse
      ⟨hlc, hcu⟩ hReg p.property isOpen_univ (mem_univ _) (Fintype.card_fin 7) D hPSC
  obtain ⟨A_l⟩ := exists_regularLevelAtlas f l 6 (Fintype.card_fin 7) hf hRegL
  obtain ⟨A_c⟩ := exists_regularLevelAtlas f c 6 (Fintype.card_fin 7) hf hRegC
  let := A_l.chartedSpace
  let := A_c.chartedSpace
  obtain ⟨F⟩ := exists_regularLevelDiffeomorph_of_compact_critical_free_height_band hf hCompact hFin
    hlc.le (fun z hz => hReg z ⟨hz.1, hz.2.trans hcu.le⟩) A_l A_c
  have hSCl : SimplyConnectedSpace {z // f z = l} :=
    F.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hRgL (z : M) (hz : g z = l) : mfderiv K R g z ≠ 0 := by
    intro h
    rcases hOnly z (hz.symm ▸ ⟨le_rfl, hlc.le.trans hcu.le⟩) h with rfl | rfl
    · exact hlx.ne hz.symm
    · exact (hlx.trans (hxc.trans hcy)).ne hz.symm
  obtain ⟨A_g, hOg⟩ := exists_oriented_regularLevelAtlas hOrient g (by decide : 0 < 6)
    (Fintype.card_fin 7) hg hRgL
  let P := {z // f z = s}
  let X := {z // f z = t}
  let W := {z // f z = l}
  let W' := {z // g z = l}
  let Y := {z // g z = c'}
  let := A₀.chartedSpace
  let := realLinearChartedSpace (M := P) levCoordinates
  obtain ⟨A_t, hOt, T₀, hC⟩ := hCancel
  let := A_t.chartedSpace
  let := A_l.chartedSpace
  let := A_g.chartedSpace
  let := B.chartedSpace
  let := A₀.isManifold
  let := A_t.isManifold
  let := A_l.isManifold
  let := A_g.isManifold
  let E := A_l.diffeomorphOfEqualLevel A_g hEqL
  let EW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) levCoordinates
  let EW' := diffeomorphToRealLinearChartedSpace (M := W') (n := ∞) levCoordinates
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := W) levCoordinates
  let := realLinearChartedSpace (M := W') levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace_isManifold (M := P) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := W') (n := ∞) levCoordinates
  let : CompactSpace X := isCompact_iff_compactSpace.mp (by simpa only [Icc_self] using hCompact t t)
  let : CompactSpace W' := isCompact_iff_compactSpace.mp (by simpa only [Icc_self] using hCg l l)
  let : PathConnectedSpace X := hPath
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (Euc 6) X
  let : LocallyPathConnectedSpace W' := ChartedSpace.locallyPathConnectedSpace (Euc 6) W'
  let : SimplyConnectedSpace W := hSCl
  let : SimplyConnectedSpace W' := E.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hOg' : PositiveJacobianAtlas H W' :=
    positiveJacobianAtlas_realLinearChartedSpace (M := W') hOg levCoordinates
  have hBand := exists_marked_index_two_band_description f hf hCompact hFin hInj hMorse
    (Fintype.card_fin 7) htl hRegT hRegL
    (fun z hz h => hIndex z ⟨hz.1, hz.2.trans hlc.le⟩ h) A_t A_l
  have hRangeEq : {z | f z ∈ Icc t l ∧ mfderiv K R f z = 0} =
      {z | f z ∈ Icc t c ∧ mfderiv K R f z = 0} := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hlc.le⟩, hz.2⟩
    · intro hz
      refine ⟨⟨hz.1.1, ?_⟩, hz.2⟩
      by_contra! h
      exact hReg z ⟨h.le, hz.1.2.trans hcu.le⟩ hz.2
  rcases hBand with ⟨hNo, _⟩ | ⟨k, p', hp', hRange, hFamily⟩
  · exfalso
    obtain ⟨z, hz⟩ := hSome
    have hz' : z ∈ {z | f z ∈ Icc t l ∧ mfderiv K R f z = 0} := hRangeEq.symm ▸ hz
    exact hNo z hz'.1 hz'.2
  obtain ⟨T, a, b, ha, hab, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, ⟨S⟩, hNormal⟩ := hFamily
  let E' := (EW.symm.trans E).trans EW'
  let U := circleFamilySurgeryExterior a hρ
  obtain ⟨S', _, _⟩ := exists_mapped_framed_circle_family_surgery_cover T T (Diffeomorph.refl H X ∞)
    E' (fun _ _ => rfl) U U (fun _ => Iff.rfl) S
  obtain ⟨C, a', b', ha', hab', hRad', _, σ, hσ, hR', hB', hO', ⟨Saux⟩, _⟩ := hAux A_g
  have Saux' : FramedCircleFamilySurgeryCover (fun _ : Unit => C ()) a' b'
      (circleFamilySurgeryExterior a' (fun _ : Unit => hσ ())) Y := by
    convert Saux using 1
  have hSCY : SimplyConnectedSpace Y :=
    Saux'.simplyConnected_of_single_circle_surgery (by decide : 2 ≤ 4) q₀ (C ()) ha' hab'
      (hRad' ()) (σ ()) (hσ ()) (hR' ()) (hB' () b' le_rfl) (hO' ()) 
  let : TopologicalSpace (Fin (k + 1)) := ⊥
  let : DiscreteTopology (Fin (k + 1)) := ⟨rfl⟩
  have hResult := exists_indexOne_elimination_by_lifted_auxiliary_surgery (by decide : 3 ≤ 4) q₀
    hOt hOg' T₀ hC T ha hab hRad hDisj ρ hρ hR hBelow hOff S'
    (fun z r => (hNormal hPath hSCl z r).1) (C ()) ha' hab' (hRad' ()) (σ ()) (hσ ())
    (hR' ()) (hB' () b' le_rfl) Saux'
  exact ⟨g, Q, x, y, l, u, c', B, htl, hlc, hcu, hg, hCg, hQ, hEq, hFQ, hGQ, hlx, hxc, hcy, hyu,
    hxCrit, hyCrit, hIx, hIy, hPB, hSCY, k, p', hp', hRange.trans hRangeEq, hResult⟩

end

end Uniruledness.AbelianCover
