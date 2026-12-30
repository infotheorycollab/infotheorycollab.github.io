import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FlaggedIsometry

/-!
# Theorem 2(a) for exact data via real closed field decision

The Gaussian-rational algorithm in FlaggedIsometry uses no external solver. Here we
verify the second route of Appendix A. Only polynomial feasibility is delegated
to the published decision theorem. Complex variables are pairs of reals and
`Complex.normSq` is the sum of their squares. The tests contain no fractional
powers, extrema or limits. The parameter k > 0 specifies absolute error 1/k.
-/

open scoped BigOperators Matrix
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
open Filter

inductive GridQuery where
  | tail (n k : ℕ)
  | mesh (n k N : ℕ)
  | level (a b k u : ℕ)

variable {m d : ℕ} (p : Fin m → ℝ) (H : Fin m → Matrix (Fin d) (Fin d) ℂ)

def gridFeasible : GridQuery → Prop
  | .tail n k =>
    let X₀ : Matrix (Fin d) (Fin d) ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) • 1
    ∀ j, Complex.normSq (H j * X₀).trace = 1 ∨
      2 * (k : ℝ) * (Complex.normSq (H j * X₀).trace) ^ n ≤ 1
  | .mesh n k N => ∀ j, 4 * (k : ℝ) ≤ (N : ℝ) * p j ^ (n + 1)
  | .level a b k u =>
    ∃ (X : Matrix (Fin d) (Fin d) ℂ) (y : Fin m → ℝ), X.trace = 1 ∧
      (∀ j, 0 ≤ y j ∧ y j ^ (2 * b) = (Complex.normSq (H j * X).trace) ^ a) ∧
      2 * (k : ℝ) * (∑ j, p j * y j) ≤ (u : ℝ)

private lemma level_iff (hd : 0 < d) (hp : ∀ j, 0 < p j)
    (a b k u : ℕ) (hb : 0 < b) (hk : 0 < k) (hs : 2 ≤ (a : ℝ) / b) :
    gridFeasible p H (.level a b k u) ↔
    flaggedMoment p H ((a : ℝ) / b) ≤ (u : ℝ) / (2 * k) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow : ∀ z : ℂ, (‖z‖ ^ ((a : ℝ) / b)) ^ (2*b) = (Complex.normSq z) ^ a := by
    intro z
    rw [Complex.normSq_eq_norm_sq, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖z‖ (2*a)]
    congr 1
    push_cast
    field_simp
  rw [le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ)), mul_comm]
  constructor
  · rintro ⟨X, y, hx, hy, h⟩
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : y = fun j => flaggedR (H j) X ^ ((a : ℝ) / b) := by
      funext j
      apply (pow_left_inj₀ (hy j).1 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity : 2*b ≠ 0)).mp
      exact (hy j).2.trans (hpow _).symm
    rw [he]
    unfold flaggedMoment
    refine csInf_le ?_ ⟨X, hx, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨Y, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
  · intro h
    obtain ⟨X, hx, he⟩ := exists_min_flaggedMoment hd p hp H _ hs
    refine ⟨X, fun j => flaggedR (H j) X ^ ((a : ℝ) / b), hx, fun j =>
      ⟨Real.rpow_nonneg (norm_nonneg _) _, hpow _⟩, ?_⟩
    rw [he]
    exact h

private lemma tail_exists (hd : 0 < d) (hH : ∀ j, opNorm (H j) ≤ 1)
    (k : ℕ) : ∃ n, 0 < n ∧ gridFeasible p H (.tail n k) := by
  let X₀ : Matrix (Fin d) (Fin d) ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) • 1
  have ev : ∀ j, ∀ᶠ n : ℕ in Filter.atTop, Complex.normSq (H j * X₀).trace = 1 ∨
      2 * (k : ℝ) * (Complex.normSq (H j * X₀).trace) ^ n ≤ 1 := by
    intro j
    by_cases h : Complex.normSq (H j * X₀).trace = 1
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    have hlt : Complex.normSq (H j * X₀).trace < 1 := by
      apply lt_of_le_of_ne _ h
      rw [Complex.normSq_eq_norm_sq]
      have hl : ‖(H j * X₀).trace‖ ≤ 1 := (flaggedR_maximallyMixed_le_one hd (H j) (hH j)).1
      nlinarith [norm_nonneg (H j * X₀).trace]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Complex.normSq_nonneg _) hlt).const_mul (2 * (k : ℝ))
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn => Or.inr (le_of_lt hn)
  exact ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.mpr ev)).exists

private lemma mesh_exists (hp : ∀ j, 0 < p j) (n k : ℕ) :
    ∃ N, 0 < N ∧ gridFeasible p H (.mesh n k N) := by
  have ev : ∀ j, ∀ᶠ N : ℕ in Filter.atTop, 4 * (k : ℝ) ≤ (N : ℝ) * p j ^ (n + 1) := by
    intro j
    have h := hp j
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (k : ℝ) / p j ^ (n + 1))
    exact (Filter.eventually_ge_atTop N).mono fun a ha =>
      (div_le_iff₀ (by positivity)).mp (hN.le.trans (by exact_mod_cast ha))
  exact ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.mpr ev)).exists

private lemma tail_bound (hd : 0 < d) (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1)
    (hH : ∀ j, opNorm (H j) ≤ 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (ht : gridFeasible p H (.tail n k)) {s : ℝ} (hs : 2 * (n : ℝ) ≤ s) :
    flaggedMoment p H s ≤ flaggedMoment p H 2 + 1 / (2 * (k : ℝ)) := by
  classical
  let X₀ : Matrix (Fin d) (Fin d) ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) • 1
  have hs2 : 2 ≤ s := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  refine (flaggedMoment_bounds hd p hp hsum H hH s hs2).2.1.trans ?_
  refine le_trans ?_ (add_le_add_left (flaggedMoment_bounds hd p hp hsum H hH 2 le_rfl).1 _)
  unfold scalarPhaseWeight
  nth_rw 1 [show 1 / (2 * (k : ℝ)) = ∑ j, p j * (1 / (2 * (k : ℝ))) by
    rw [← Finset.sum_mul, hsum, one_mul]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := flaggedR_maximallyMixed_le_one hd (H j) (hH j)
  have hr : 0 ≤ flaggedR (H j) X₀ := norm_nonneg _
  split_ifs with hj
  · rw [h.2.mpr hj, Real.one_rpow, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (hp j).le (by positivity))
  rw [zero_add]
  apply mul_le_mul_of_nonneg_left _ (hp j).le
  have hsq : Complex.normSq (H j * X₀).trace = flaggedR (H j) X₀ ^ 2 := Complex.normSq_eq_norm_sq _
  have hlt : flaggedR (H j) X₀ < 1 := lt_of_le_of_ne h.1 (mt h.2.mp hj)
  have hq := (ht j).resolve_left (by rw [hsq]; nlinarith)
  rw [hsq, ← pow_mul, mul_comm] at hq
  refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr hq)
  rw [← Real.rpow_natCast]
  by_cases hz : flaggedR (H j) X₀ = 0
  · rw [hz, Real.zero_rpow (by linarith)]
    exact Real.rpow_nonneg le_rfl _
  exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hr (Ne.symm hz)) hlt.le
    (by push_cast; exact hs)

private lemma mesh_bound (hd : 0 < d) (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1)
    (hH : ∀ j, opNorm (H j) ≤ 1) {k n N : ℕ} (hk : 0 < k) (hN : 0 < N)
    (hm : gridFeasible p H (.mesh n k N)) {s t : ℝ} (ht : 2 ≤ t) (hts : t ≤ s)
    (hs : s ≤ 2 * (n : ℝ)) (hg : s - t ≤ 1 / (N : ℝ)) :
    flaggedMoment p H s ≤ flaggedMoment p H t + 1 / (2 * (k : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.nonempty_of_ne_empty (fun h => by simp [h] at hsum)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne
    (fun j : Fin m => (p j) ^ (-(2 * (n : ℝ) + 1) / 2))
  have hp1 : p j ≤ 1 :=
    (Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ j)).trans hsum.le
  have hpow := Real.rpow_le_rpow_of_exponent_ge (hp j) hp1
    (show -((n + 1 : ℕ) : ℝ) ≤ -(2 * (n : ℝ) + 1) / 2 by push_cast; linarith)
  rw [Real.rpow_neg (hp j).le, Real.rpow_natCast] at hpow
  have h1 : p j ^ (n + 1) ≤ 1 := pow_le_one₀ (hp j).le hp1
  have hpos := pow_pos (hp j) (n + 1)
  have hi : 1 ≤ (p j ^ (n + 1))⁻¹ := (one_le_inv₀ hpos).mpr h1
  have hL : 1 + (p j) ^ (-(2 * (n : ℝ) + 1) / 2) ≤ (N : ℝ) / (2 * k) := by
    refine le_trans (by linarith only [hpow, hi] : _ ≤ 2 * (p j ^ (n + 1))⁻¹) ?_
    rw [le_div_iff₀ (by positivity), show 2 * (p j ^ (n + 1))⁻¹ * (2 * k) =
      4 * (k : ℝ) / (p j ^ (n + 1)) by ring]
    exact (div_le_iff₀ hpos).mpr (hm j)
  have h := (appendixA_tail_and_lipschitz hd p hp hsum H hH).2 _ ((ht.trans hts).trans hs)
    s t (ht.trans hts) hs ht (hts.trans hs)
  rw [hj, abs_of_nonneg (sub_nonneg.mpr hts)] at h
  have h' := h.trans (mul_le_mul hL hg (sub_nonneg.mpr hts) (by positivity))
  rw [show (N : ℝ) / (2 * k) * (1 / N) = 1 / (2 * k) by field_simp] at h'
  linarith only [(abs_le.mp h').2]


/-- A representation for exact data. A decision procedure for existential
polynomial systems over the input coefficients supplies this interface. -/
structure GridData where
  hd : 0 < d
  hp : ∀ j, 0 < p j
  hsum : ∑ j, p j = 1
  hH : ∀ j, opNorm (H j) ≤ 1
  ask : GridQuery → Bool
  spec : ∀ q, ask q = true ↔ gridFeasible p H q

variable {p H} (D : GridData p H) (k : ℕ) (hk : 0 < k)

private theorem GridData.cut_ex : ∃ n, 0 < n ∧ D.ask (.tail n k) = true := by
  obtain ⟨n, hn, ht⟩ := tail_exists p H D.hd D.hH k
  exact ⟨n, hn, (D.spec _).mpr ht⟩

private theorem GridData.mesh_ex (n : ℕ) : ∃ N, 0 < N ∧ D.ask (.mesh n k N) = true := by
  obtain ⟨N, hN, ht⟩ := mesh_exists p H D.hp n k
  exact ⟨N, hN, (D.spec _).mpr ht⟩

private noncomputable def sample (i N : ℕ) : ℝ := ((2 * N + i : ℕ) : ℝ) / N

private theorem sample_eq (i N : ℕ) (hN : 0 < N) :
    sample i N = 2 + (i : ℝ) / N := by
  unfold sample
  push_cast
  field_simp

private theorem sample_ge (i N : ℕ) (hN : 0 < N) : 2 ≤ sample i N := by
  rw [sample_eq i N hN]
  exact le_add_of_nonneg_right (by positivity)

private def GridData.accepts (n N u : ℕ) : Bool :=
  decide (∀ i : Fin (2*n*N + 1), D.ask (.level (2*N + i.val) N k u) = true)

include hk in
private theorem GridData.accepts_iff (n N u : ℕ) (hN : 0 < N) :
    D.accepts k n N u = true ↔ ∀ i : Fin (2*n*N + 1),
      flaggedMoment p H (sample i N) ≤ (u : ℝ) / (2 * k) := by
  rw [GridData.accepts, decide_eq_true_eq]
  apply forall_congr'
  intro i
  rw [D.spec]
  exact level_iff p H D.hd D.hp _ N k u hN hk (sample_ge i N hN)

include hk in
private theorem GridData.level_ex (n N : ℕ) (hN : 0 < N) :
    ∃ u, D.accepts k n N u = true := by
  refine ⟨2 * k, (D.accepts_iff k hk n N _ hN).mpr ?_⟩
  intro i
  push_cast
  rw [div_self (by positivity)]
  have h := flaggedMoment_bounds D.hd p D.hp D.hsum H D.hH _ (sample_ge i N hN)
  exact h.2.1.trans h.2.2

/-- Search for a certified tail cutoff, a mesh and the least upper level
accepted by all samples. Evaluation only needs natural numbers and `ask`. -/
def GridData.approx (hk : 0 < k) : ℚ :=
  let n := Nat.find (D.cut_ex k)
  let N := Nat.find (D.mesh_ex k n)
  let hN := (Nat.find_spec (D.mesh_ex k n)).1
  let u := Nat.find (D.level_ex k hk n N hN)
  (u : ℚ) / (2 * k)

include hk in
private theorem GridData.bounds (n N u : ℕ)
    (hn : 0 < n) (ht : D.ask (.tail n k) = true)
    (hN : 0 < N) (hm : D.ask (.mesh n k N) = true)
    (hu : D.accepts k n N u = true)
    (hmin : ∀ v < u, D.accepts k n N v ≠ true) :
    |(u : ℝ) / (2 * k) - flaggedCStar p H| ≤ 1 / (2 * (k : ℝ)) := by
  let C := flaggedCStar p H
  have hb : BddAbove {v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h := flaggedMoment_bounds D.hd p D.hp D.hsum H D.hH s hs
    exact h.2.1.trans h.2.2
  have hsup : ∀ s : ℝ, 2 ≤ s → flaggedMoment p H s ≤ C :=
    fun s hs => le_csSup hb ⟨s, hs, rfl⟩
  have hc : 0 ≤ C := by
    refine le_trans ?_ (hsup 2 le_rfl)
    apply Real.sInf_nonneg
    rintro _ ⟨X, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (D.hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hhi := (D.accepts_iff k hk n N u hN).mp hu
  have hupper : C ≤ (u : ℝ) / (2 * k) + 1 / (2 * (k : ℝ)) := by
    apply csSup_le (show {v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s}.Nonempty from
      ⟨_, 2, le_rfl, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ≤ 2 * (n : ℝ)
    · let i := ⌊(s - 2) * (N : ℝ)⌋₊
      have Npos : (0 : ℝ) < N := by exact_mod_cast hN
      have hlo : (i : ℝ) ≤ (s - 2) * (N : ℝ) := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hs) Npos.le)
      have hlt : (s - 2) * (N : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hi : i ≤ 2*n*N := by
        have hi' : (i : ℝ) ≤ 2 * n * (N : ℝ) :=
          hlo.trans (mul_le_mul_of_nonneg_right (by linarith) Npos.le)
        exact_mod_cast hi'
      have ht' : sample i N ≤ s := by
        rw [sample_eq i N hN]
        linarith only [(div_le_iff₀ Npos).mpr hlo]
      have hg : s - sample i N ≤ 1 / (N : ℝ) := by
        rw [sample_eq i N hN]
        have h' := (lt_div_iff₀ Npos).mpr hlt
        rw [add_div] at h'
        linarith
      exact (mesh_bound p H D.hd D.hp D.hsum D.hH hk hN ((D.spec _).mp hm)
        (sample_ge i N hN) ht' h hg).trans
        (add_le_add_left (hhi ⟨i, Nat.lt_succ_of_le hi⟩) _)
    · have h0 := hhi ⟨0, Nat.succ_pos _⟩
      simp [sample_eq _ _ hN] at h0
      exact (tail_bound p H D.hd D.hp D.hsum D.hH hk hn ((D.spec _).mp ht) (le_of_not_ge h)).trans
        (add_le_add_left h0 _)
  refine abs_le.mpr ⟨by change _ ≤ _ - C; linarith only [hupper], ?_⟩
  change _ - C ≤ _
  cases u with
  | zero => simp only [Nat.cast_zero, zero_div]; linarith [show 0 < 1 / (2 * (k : ℝ)) by positivity]
  | succ v =>
    have hl : (v : ℝ) / (2 * k) < C := by
      by_contra! h
      exact hmin v (Nat.lt_succ_self v) ((D.accepts_iff k hk n N v hN).mpr fun i =>
        (hsup _ (sample_ge i N hN)).trans h)
    rw [Nat.cast_succ, add_div]
    linarith only [hl]

/-- The algebraic-data branch of Theorem 2(a), relative only to decisions of
the explicit polynomial systems in `gridFeasible`. No moment oracle is used. -/
theorem theorem2_a_algebraic (hk : 0 < k) :
    |(D.approx k hk : ℝ) - flaggedCStar p H| ≤ 1 / (k : ℝ) := by
  unfold GridData.approx
  let n := Nat.find (D.cut_ex k)
  have hn := Nat.find_spec (D.cut_ex k)
  let N := Nat.find (D.mesh_ex k n)
  have hN := Nat.find_spec (D.mesh_ex k n)
  have he := D.level_ex k hk n N hN.1
  have h := D.bounds k hk n N _ hn.1 hn.2 hN.1 hN.2 (Nat.find_spec he) (fun _ => Nat.find_min he)
  push_cast
  exact h.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
