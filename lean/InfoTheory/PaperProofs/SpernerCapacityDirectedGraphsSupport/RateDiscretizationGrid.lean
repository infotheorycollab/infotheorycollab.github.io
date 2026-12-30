import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SelfBounding

/-! A finite endpoint grid for the bounded-length portion of each expectation band in
Theorem 5. Additive length bins of width `l z / L` suffice, because every length in
the band is at least `l`. The resulting polynomial endpoint count is uniform in `l`. -/

noncomputable section

open scoped Classical
open Filter InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem abs_sub_le_one_of_natFloor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| ≤ 1 := by
  have ha₀ := Nat.floor_le ha
  have ha₁ := Nat.lt_floor_add_one a
  have hb₀ := Nat.floor_le hb
  have hb₁ := Nat.lt_floor_add_one b
  rw [h] at ha₀ ha₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The length indices `l ≤ k < lL/z` in any fixed band admit two endpoints in the
same band and bin. There are at most two endpoints per pair of integer bins. -/
theorem rate_nearby_endpoints {l : ℕ} (hl : 1 ≤ l) {L z : ℝ} (hL : 0 < L) (hz : 0 < z)
    (P : ℕ → Prop) (μ : ℕ → ℝ) (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ L) :
    ∃ endpoints : Fin (⌊(L / z) ^ 2⌋₊ + 1) × Fin (⌊L / z⌋₊ + 1) → ℕ × ℕ,
      (∀ b, l ≤ (endpoints b).1 ∧ l ≤ (endpoints b).2) ∧
      ∀ k : ℕ, P k → l ≤ k → (k : ℝ) < (l : ℝ) * (L / z) →
        ∃ b, let i := (endpoints b).1; let j := (endpoints b).2
          i ≤ k ∧ k ≤ j ∧ (j : ℝ) / (i : ℝ) ≤ 1 + z / L ∧
            |μ k - μ i| ≤ z ∧ |μ j - μ k| ≤ z := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  let w := (l : ℝ) * (z / L)
  have hw : 0 < w := mul_pos hlR (div_pos hz hL)
  let lengthBin (k : ℕ) := ⌊((k : ℝ) - (l : ℝ)) / w⌋₊
  let meanBin (k : ℕ) := ⌊μ k / z⌋₊
  let I := Fin (⌊(L / z) ^ 2⌋₊ + 1) × Fin (⌊L / z⌋₊ + 1)
  let group (b : I) := (Finset.range (⌈(l : ℝ) * (L / z)⌉₊ + 1)).filter
    (fun k => P k ∧ l ≤ k ∧ lengthBin k = b.1.1 ∧ meanBin k = b.2.1)
  let endpoints (b : I) : ℕ × ℕ := if h : (group b).Nonempty then
    ((group b).min' h, (group b).max' h) else (l, l)
  refine ⟨endpoints, ?_, ?_⟩
  · intro b
    unfold endpoints
    split_ifs with h
    · exact ⟨(Finset.mem_filter.mp ((group b).min'_mem h)).2.2.1,
        (Finset.mem_filter.mp ((group b).max'_mem h)).2.2.1⟩
    · exact ⟨le_rfl, le_rfl⟩
  · intro k hPk hlk hk
    have hMu : meanBin k < ⌊L / z⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hμ k).2 hz.le))
    have hLen : lengthBin k < ⌊(L / z) ^ 2⌋₊ + 1 := by
      apply Nat.lt_succ_of_le (Nat.floor_mono ?_)
      apply (div_le_iff₀ hw).mpr
      have hd : (L / z) ^ 2 * w = (l : ℝ) * (L / z) := by
        dsimp [w]; field_simp [hL.ne', hz.ne']
      rw [hd]
      linarith
    let b : I := ⟨⟨lengthBin k, hLen⟩, ⟨meanBin k, hMu⟩⟩
    have hkmem : k ∈ group b := by
      have hceil : (k : ℝ) ≤ (⌈(l : ℝ) * (L / z)⌉₊ : ℕ) :=
        hk.le.trans (Nat.le_ceil _)
      have hlen : k ≤ ⌈(l : ℝ) * (L / z)⌉₊ := by exact_mod_cast hceil
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), hPk, hlk, rfl, rfl⟩
    let hx : (group b).Nonempty := ⟨k, hkmem⟩
    refine ⟨b, ?_⟩
    dsimp only [endpoints]
    rw [dif_pos hx]
    let i := (group b).min' hx
    let j := (group b).max' hx
    have hik : i ≤ k := (group b).min'_le k hkmem
    have hkj : k ≤ j := (group b).le_max' k hkmem
    have hi := (Finset.mem_filter.mp ((group b).min'_mem hx)).2
    have hj := (Finset.mem_filter.mp ((group b).max'_mem hx)).2
    have h_i : (0 : ℝ) < i := by exact_mod_cast hl.trans hi.2.1
    have h_l_i : (l : ℝ) ≤ i := by exact_mod_cast hi.2.1
    have h_l_j : (l : ℝ) ≤ j := by exact_mod_cast hj.2.1
    have hgroup : lengthBin j = lengthBin i := hj.2.2.1.trans hi.2.2.1.symm
    have hdiff := (abs_le.mp (abs_sub_le_one_of_natFloor_eq
      (div_nonneg (sub_nonneg.mpr h_l_j) hw.le) (div_nonneg (sub_nonneg.mpr h_l_i) hw.le) hgroup)).2
    rw [← sub_div, sub_sub_sub_cancel_right] at hdiff
    have hd := (div_le_iff₀ hw).mp hdiff
    have hmul := mul_le_mul_of_nonneg_right h_l_i (div_nonneg hz.le hL.le)
    have hratio : (j : ℝ) / (i : ℝ) ≤ 1 + z / L := by
      rw [div_le_iff₀ h_i]
      unfold w at hd
      nlinarith
    have hMeanDiff (r s : ℕ) (heq : meanBin r = meanBin s) : |μ r - μ s| ≤ z := by
      have h := abs_sub_le_one_of_natFloor_eq
        (div_nonneg (hμ r).1 hz.le) (div_nonneg (hμ s).1 hz.le) heq
      rw [← sub_div, abs_div, abs_of_pos hz, div_le_one hz] at h
      exact h
    exact ⟨hik, hkj, hratio, hMeanDiff k i hi.2.2.2.symm, hMeanDiff j k hj.2.2.2⟩

/-- A nondecreasing bounded sequence of envelope means has finitely many expectation
bands. Their upper endpoints may be infinite. At an infinite endpoint the limiting
mean lies within the same closed band. -/
theorem rate_envelope_band_endpoints {k₀ : ℕ} {L z : ℝ} (hz : 0 < z)
    (μ : ℕ → ℝ) (μInf : ℝ) (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ L)
    (hmono : Monotone μ) (hlim : Tendsto μ atTop (nhds μInf)) :
    ∃ first : Fin (⌊L / z⌋₊ + 1) → ℕ, ∃ last : Fin (⌊L / z⌋₊ + 1) → Option ℕ,
      (∀ b, k₀ ≤ first b ∧ ∀ j, last b = some j → k₀ ≤ j) ∧
      ∀ k : ℕ, k₀ ≤ k → ∃ b, ⌊μ k / z⌋₊ = b.1 ∧ first b ≤ k ∧
        ⌊μ (first b) / z⌋₊ = b.1 ∧
        match last b with
        | some j => k ≤ j ∧ μ j - μ (first b) ≤ z
        | none => μInf - μ (first b) ≤ z := by
  let I := Fin (⌊L / z⌋₊ + 1)
  let band (b : I) : Set ℕ := { k | k₀ ≤ k ∧ ⌊μ k / z⌋₊ = b.1 }
  let first (b : I) : ℕ := if (band b).Nonempty then sInf (band b) else k₀
  let last (b : I) : Option ℕ :=
    if (band b).Nonempty then
      if BddAbove (band b) then some (sSup (band b)) else none
    else some k₀
  refine ⟨first, last, ?_, ?_⟩
  · intro b
    by_cases h : (band b).Nonempty
    · constructor
      · rw [show first b = sInf (band b) by simp [first, h]]
        exact (Nat.sInf_mem h).1
      · intro j hj
        by_cases hbd : BddAbove (band b)
        · have heq : sSup (band b) = j := by simpa only [last, h, hbd, if_true, Option.some.injEq] using hj
          rw [← heq]
          exact (Nat.sSup_mem h hbd).1
        · simp [last, h, hbd] at hj
    · simp [first, last, h]
  · intro k hk
    let b : I := ⟨⌊μ k / z⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hμ k).2 hz.le))⟩
    have hkb : k ∈ band b := ⟨hk, rfl⟩
    have hne : (band b).Nonempty := ⟨k, hkb⟩
    have hfirst : first b = sInf (band b) := by simp [first, hne]
    have hf_mem : first b ∈ band b := by rw [hfirst]; exact Nat.sInf_mem hne
    have hfirst_le : first b ≤ k := by rw [hfirst]; exact Nat.sInf_le hkb
    refine ⟨b, rfl, hfirst_le, hf_mem.2, ?_⟩
    have hFloorLower : (b.1 : ℝ) ≤ μ (first b) / z := by
      rw [← hf_mem.2]
      exact Nat.floor_le (div_nonneg (hμ _).1 hz.le)
    by_cases hbd : BddAbove (band b)
    · rw [show last b = some (sSup (band b)) by simp [last, hne, hbd]]
      change k ≤ sSup (band b) ∧ μ (sSup (band b)) - μ (first b) ≤ z
      have hright : sSup (band b) ∈ band b := Nat.sSup_mem hne hbd
      have hFloorUpper := Nat.lt_floor_add_one (μ (sSup (band b)) / z)
      rw [hright.2] at hFloorUpper
      refine ⟨le_csSup hbd hkb, ?_⟩
      have hright' := (div_lt_iff₀ hz).mp hFloorUpper
      have hleft' := (le_div_iff₀ hz).mp hFloorLower
      nlinarith
    · rw [show last b = none by simp [last, hne, hbd]]
      change μInf - μ (first b) ≤ z
      have hUpper : ∀ m : ℕ, μ m ≤ ((b.1 : ℝ) + 1) * z := by
        intro m
        obtain ⟨j, hj, hmj⟩ := not_bddAbove_iff.mp hbd m
        have hjfloor := Nat.lt_floor_add_one (μ j / z)
        rw [hj.2] at hjfloor
        exact (hmono hmj.le).trans ((div_lt_iff₀ hz).mp hjfloor).le
      have hμInf := le_of_tendsto hlim (Filter.Eventually.of_forall hUpper)
      have hleft' := (le_div_iff₀ hz).mp hFloorLower
      nlinarith

private theorem tournamentExpectation_mono {n : ℕ} {f g : TournamentBits n → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : randomTournamentExpect n f ≤ randomTournamentExpect n g := by
  unfold randomTournamentExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private theorem tournamentExpectation_sub_const {n : ℕ} (f : TournamentBits n → ℝ) (z : ℝ) :
    randomTournamentExpect n (fun ω => f ω - z) = randomTournamentExpect n f - z := by
  unfold randomTournamentExpect
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div]
  rw [mul_div_cancel_left₀ z (by positivity : (Fintype.card (TournamentBits n) : ℝ) ≠ 0)]

/-- For all lengths above `k₀`, the two-dimensional discretization uses at most two
checks per envelope band and two per pair of length and rate bins within each band.
The hypotheses are the pointwise comparisons and the limit of the envelope means. -/
theorem rate_endpoint_grid {n k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L z : ℝ} (hL : 0 < L) (hz : 0 < z)
    (Z F : ℕ → TournamentBits n → ℝ) (FInf : TournamentBits n → ℝ)
    (hZ : ∀ k ω, 0 ≤ Z k ω ∧ Z k ω ≤ L)
    (hF : ∀ k ω, 0 ≤ F k ω ∧ F k ω ≤ L)
    (hFmono : ∀ ω, Monotone (fun k => F k ω))
    (hLim : Tendsto (fun k => randomTournamentExpect n (F k)) atTop
      (nhds (randomTournamentExpect n FInf)))
    (hZmono : ∀ ω (i j : ℕ), 1 ≤ i → i ≤ j → (i : ℝ) * Z i ω ≤ (j : ℝ) * Z j ω)
    (hZle : ∀ ω k l, 1 ≤ k → k ≤ l → Z k ω ≤ F l ω)
    (hZtop : ∀ ω k, 1 ≤ k → Z k ω ≤ FInf ω)
    (hZlower : ∀ ω (l k : ℕ), k₀ ≤ l → 1 ≤ k → (l : ℝ) * (L / z) ≤ k → F l ω - z ≤ Z k ω) :
    let I := Fin (⌊L / z⌋₊ + 1) ×
      (Bool ⊕ ((Fin (⌊(L / z) ^ 2⌋₊ + 1) × Fin (⌊L / z⌋₊ + 1)) × Bool))
    ∃ tests : I → TournamentBits n → ℝ,
      (∀ a, (∃ k, k₀ ≤ k ∧ tests a = Z k) ∨ (∃ l, k₀ ≤ l ∧ tests a = F l) ∨ tests a = FInf) ∧
      ∀ ω, (∀ a, |tests a ω - randomTournamentExpect n (tests a)| ≤ z) →
        ∀ k : ℕ, k₀ ≤ k → |Z k ω - randomTournamentExpect n (Z k)| ≤ 3 * z := by
  intro I
  let μ (k : ℕ) := randomTournamentExpect n (Z k)
  let ν (k : ℕ) := randomTournamentExpect n (F k)
  have hconst (r : ℝ) : randomTournamentExpect n (fun _ => r) = r := by
    unfold randomTournamentExpect
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by positivity : (Fintype.card (TournamentBits n) : ℝ) ≠ 0)]
  have hμ (k) : 0 ≤ μ k ∧ μ k ≤ L := by
    exact ⟨(hconst 0).symm.trans_le (tournamentExpectation_mono (fun ω => (hZ k ω).1)),
      (tournamentExpectation_mono (fun ω => (hZ k ω).2)).trans_eq (hconst L)⟩
  have hν (k) : 0 ≤ ν k ∧ ν k ≤ L := by
    exact ⟨(hconst 0).symm.trans_le (tournamentExpectation_mono (fun ω => (hF k ω).1)),
      (tournamentExpectation_mono (fun ω => (hF k ω).2)).trans_eq (hconst L)⟩
  have hνMono : Monotone ν := fun _ _ h => tournamentExpectation_mono (fun ω => hFmono ω h)
  obtain ⟨first, last, hBandEndpoints, hBand⟩ :=
    rate_envelope_band_endpoints (k₀ := k₀) hz ν (randomTournamentExpect n FInf) hν hνMono hLim
  have hNearby (b : Fin (⌊L / z⌋₊ + 1)) := rate_nearby_endpoints
    (hk₀.trans (hBandEndpoints b).1) hL hz (fun k => ⌊ν k / z⌋₊ = b.1) μ hμ
  choose near hNearEndpoints hNear using hNearby
  let upper (b : Fin (⌊L / z⌋₊ + 1)) : TournamentBits n → ℝ :=
    match last b with | some j => F j | none => FInf
  let tests : I → TournamentBits n → ℝ := fun (b, test) =>
    match test with
    | Sum.inl false => F (first b)
    | Sum.inl true => upper b
    | Sum.inr (a, false) => Z (near b a).1
    | Sum.inr (a, true) => Z (near b a).2
  refine ⟨tests, ?_, ?_⟩
  · rintro ⟨b, t | ⟨a, t⟩⟩
    · cases t
      · exact Or.inr (Or.inl ⟨first b, (hBandEndpoints b).1, rfl⟩)
      · cases h : last b with
        | none => exact Or.inr (Or.inr (by simp [tests, upper, h]))
        | some j => exact Or.inr (Or.inl ⟨j, (hBandEndpoints b).2 j h, by simp [tests, upper, h]⟩)
    · cases t
      · exact Or.inl ⟨(near b a).1, (hBandEndpoints b).1.trans (hNearEndpoints b a).1, rfl⟩
      · exact Or.inl ⟨(near b a).2, (hBandEndpoints b).1.trans (hNearEndpoints b a).2, rfl⟩
  · intro ω htest k hk
    obtain ⟨b, hkBin, hfirst, _, hlast⟩ := hBand k hk
    by_cases htail : (first b : ℝ) * (L / z) ≤ k
    · have hk1 := hk₀.trans hk
      have hlo (ω') := hZlower ω' (first b) k (hBandEndpoints b).1 hk1 htail
      have hup : ∀ ω', Z k ω' ≤ upper b ω' := by
        intro ω'
        cases h : last b with
        | none => simpa [upper, h] using hZtop ω' k hk1
        | some j =>
          rw [h] at hlast
          simpa [upper, h] using hZle ω' k j hk1 hlast.1
      have hgap : randomTournamentExpect n (upper b) - ν (first b) ≤ z := by
        cases h : last b with
        | none => simpa [upper, h, ν] using hlast
        | some j =>
          rw [h] at hlast
          simpa [upper, h, ν] using hlast.2
      have helo := tournamentExpectation_mono hlo
      rw [tournamentExpectation_sub_const] at helo
      have hehi := tournamentExpectation_mono hup
      have hShift : |μ k - ν (first b)| ≤ z := abs_le.mpr ⟨by linarith, by linarith⟩
      exact discretization_sandwich_tail (hlo ω) (hup ω) hgap hShift
        (htest (b, Sum.inl false)) (htest (b, Sum.inl true))
    · obtain ⟨a, hi, hj, hratio, hMeanI, hMeanJ⟩ := hNear b k hkBin hfirst (lt_of_not_ge htail)
      have hi₀ := hk₀.trans ((hBandEndpoints b).1.trans (hNearEndpoints b a).1)
      exact discretization_sandwich_group hi₀ hi hj hz hL (hZ _ ω).2 (hZ _ ω).2
        (hZmono ω _ k hi₀ hi) (hZmono ω k _ (hk₀.trans hk) hj) hratio hMeanI hMeanJ
        (htest (b, Sum.inr (a, false))) (htest (b, Sum.inr (a, true)))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
