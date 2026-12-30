import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.FiniteConverse

/-! The converse under the domination condition, by a constant-composition subcode. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open InfoTheory.Bridge
open InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

/-- The number of occurrences of each letter in a word. -/
def letterCount [DecidableEq X] (x : Fin n → X) (a : X) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => x i = a).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩

theorem sum_potential_eq [DecidableEq X] (a : X → ℝ) (x : Fin n → X) :
    ∑ i, a (x i) = ∑ b, ((letterCount x b : ℕ) : ℝ) * a b := by
  have h (b : X) : ((letterCount x b : ℕ) : ℝ) * a b = ∑ i, if x i = b then a b else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

/-- A code contains a constant-composition subcode of size at least `|C| / (n + 1)^|X|`. -/
theorem exists_constantComposition [DecidableEq X] (C : Finset (Fin n → X)) :
    ∃ C' ⊆ C, (C.card : ℝ) / ((n : ℝ) + 1) ^ Fintype.card X ≤ C'.card ∧
      ∀ x ∈ C', ∀ z ∈ C', letterCount x = letterCount z := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ Fintype.card X := by positivity
  obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := C) (t := (Finset.univ : Finset (X → Fin (n + 1)))) (f := letterCount)
    (b := (C.card : ℝ) / ((n : ℝ) + 1) ^ Fintype.card X) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty (by
      rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [mul_div_cancel₀ _ hpos.ne'])
  exact ⟨C.filter fun x => letterCount x = y, Finset.filter_subset _ _, hy, fun x hx z hz =>
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm⟩

/-- Under domination no competitor of the same composition beats the sent word on the
support of the channel. -/
theorem wordAdvantage_nonpos_of_domination [DecidableEq X] (W : DMC X Y) (s : X → Y → ℝ)
    (a : X → ℝ) (ha : ∀ x z y, 0 < W.trans x y → scoreDiff s x z y ≤ a z - a x)
    (x z : Fin n → X) (h : letterCount x = letterCount z) (y : Fin n → Y)
    (hy : (W.power n).trans x y ≠ 0) : wordAdvantage s x z y ≤ 0 := by
  have hpos (i : Fin n) : 0 < W.trans (x i) (y i) :=
    (W.nonneg _ _).lt_of_ne' fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  rw [wordAdvantage_eq_sum]
  calc _ ≤ ∑ i, (a (z i) - a (x i)) := Finset.sum_le_sum fun i _ => ha _ _ _ (hpos i)
    _ = 0 := by
      rw [Finset.sum_sub_distrib, sum_potential_eq, sum_potential_eq a x, h, sub_self]

/-- Finite-length converse under domination (the product-space converse of Csiszár and
Narayan, with constants). -/
theorem dominationConverse [Nonempty X] [Nonempty Y] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) (hdom : Domination W (logMetric q)) {M : ℕ} (hn : 0 < n)
    (hM : 0 < M) (c : Fin M → Fin n → X) (hε : 4 * averageError W q c ≤ 1 / 2) :
    Real.log M ≤ n * kLetterLM W q n +
      n * (Real.binEntropy (4 * averageError W q c) +
        4 * averageError W q c * Real.log (Fintype.card X)) +
      (Real.log 2 + Fintype.card X * Real.log (n + 1)) := by
  classical
  obtain ⟨a, ha⟩ := hdom
  have he0 : 0 ≤ averageError W q c := averageFailure_nonneg W c _
  have he : 2 * averageError W q c < 1 := by linarith
  obtain ⟨C₀, hcard₀, herr₀⟩ := exists_expurgated hM W hq c he
  obtain ⟨C, hsub, hcard, hcomp⟩ := exists_constantComposition C₀
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpow : (0 : ℝ) < ((n : ℝ) + 1) ^ Fintype.card X := by positivity
  have hsize : (M : ℝ) / 2 / ((n : ℝ) + 1) ^ Fintype.card X ≤ C.card :=
    (div_le_div_of_nonneg_right hcard₀ hpow.le).trans hcard
  have hCpos : (0 : ℝ) < C.card := (by positivity : (0 : ℝ) < _).trans_le hsize
  have hC : C.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hCpos)
  have herr (u : Fin n → X) (hu : u ∈ C) :
      pprob (outLaw W u) (scoreErrorEvent (logMetric q) C u) ≤ 2 * averageError W q c :=
    (pprob_mono (outLaw_isLaw W u) fun y ⟨z, hz, h⟩ => ⟨z, hsub hz, h⟩).trans
      (herr₀ u (hsub hu))
  have hrate : Real.log C.card - n * (Real.binEntropy (4 * averageError W q c) +
      4 * averageError W q c * Real.log (Fintype.card X)) ≤
      lmRate (W.power n) (wordScore (logMetric q)) (uniformOn C hC) := by
    refine le_lmRate _ _ _ fun Q hQ => ?_
    have h4 : 4 * averageError W q c = 2 * averageError W q c + 2 * averageError W q c := by ring
    rw [h4]
    refine feasible_information_ge W (logMetric q) hn C hC he herr Q hQ ?_ (by linarith)
    set J := (W.power n).joint (uniformOn C hC) with hJ
    set R := competitorLaw J Q hQ.snd with hR
    let bad (x : Fin n → X) (y : Fin n → Y) : ℝ :=
      if scoreErrorEvent (logMetric q) C x y then 1 else 0
    have hsupp (w) (h : R.pmf w ≠ 0) :
        w.1 ∈ C ∧ w.2.2 ∈ C ∧ (W.power n).trans w.1 w.2.1 ≠ 0 := by
      have h1 : J.pmf (w.1, w.2.1) * Q.pmf (w.2.2, w.2.1) ≠ 0 := fun h0 => h (by
        change J.pmf (w.1, w.2.1) * Q.pmf (w.2.2, w.2.1) / _ = 0
        rw [h0, zero_div])
      have h2 : (uniformOn C hC).pmf w.1 * (W.power n).trans w.1 w.2.1 ≠ 0 := left_ne_zero_of_mul h1
      refine ⟨mem_of_uniformOn (left_ne_zero_of_mul h2), ?_, right_ne_zero_of_mul h2⟩
      refine mem_of_uniformOn (hC := hC) fun h0 => right_ne_zero_of_mul h1 ?_
      rw [← hQ.fst] at h0
      exact le_antisymm (h0 ▸ Known.pmf_le_fst Q w.2.2 w.2.1) (Q.nonneg _)
    have hnonpos (w) : R.pmf w * wordAdvantage (logMetric q) w.1 w.2.2 w.2.1 ≤ 0 := by
      by_cases h : R.pmf w = 0
      · simp [h]
      · obtain ⟨h1, h2, h3⟩ := hsupp w h
        exact mul_nonpos_of_nonneg_of_nonpos (R.nonneg w)
          (wordAdvantage_nonpos_of_domination W _ a ha _ _ (hcomp _ h1 _ h2) _ h3)
    have hzero (w) : R.pmf w * wordAdvantage (logMetric q) w.1 w.2.2 w.2.1 = 0 := by
      have hs := competitor_score_nonneg W (logMetric q) _ Q hQ
      have hs' := le_antisymm (Finset.sum_nonpos fun w _ => hnonpos w) hs
      exact (Finset.sum_eq_zero_iff_of_nonpos fun w _ => hnonpos w).1 hs' w (Finset.mem_univ w)
    have hpt (w) : R.pmf w * classHamming (logMetric q) w.1 w.2.2 ≤
        n * (R.pmf w * bad w.1 w.2.1) := by
      by_cases h : R.pmf w = 0
      · simp [h]
      obtain ⟨h1, h2, _⟩ := hsupp w h
      have hle : classHamming (logMetric q) w.1 w.2.2 ≤ n * bad w.1 w.2.1 := by
        by_cases hb : scoreErrorEvent (logMetric q) C w.1 w.2.1
        · simp only [bad, if_pos hb, mul_one]
          calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                unfold classDisagreement; split_ifs <;> norm_num
            _ = n := by simp
        · have hz : w.2.2 = w.1 := by
            by_contra hne
            exact hb ⟨w.2.2, h2, hne, ((mul_eq_zero.mp (hzero w)).resolve_left h).ge⟩
          simp only [bad, if_neg hb, mul_zero, hz]
          refine (Finset.sum_eq_zero fun i _ => ?_).le
          exact if_pos fun y v => by simp [scoreDiff]
      calc _ ≤ R.pmf w * (n * bad w.1 w.2.1) := mul_le_mul_of_nonneg_left hle (R.nonneg w)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun w _ => hpt w).trans ?_
    rw [← Finset.mul_sum, competitorLaw_left J Q hQ.snd bad]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    exact joint_bad_le W (logMetric q) C hC herr
  have hlog : Real.log M ≤ Real.log C.card + (Real.log 2 + Fintype.card X * Real.log (n + 1)) := by
    have h1 : (M : ℝ) ≤ C.card * (2 * ((n : ℝ) + 1) ^ Fintype.card X) := by
      rw [div_div, div_le_iff₀ (by positivity)] at hsize
      exact hsize
    refine (Real.log_le_log hM' h1).trans_eq ?_
    rw [Real.log_mul hCpos.ne' (by positivity), Real.log_mul two_ne_zero hpow.ne', Real.log_pow]
  have hn2 := lmRate_le_mul_kLetterLM W hq hn (uniformOn C hC)
  linarith

end InfoTheory.PaperProofs.MismatchMultiletterLM
