import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InfoBounds
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.GraphCap

/-! # The definition through sequences of types

Csiszár and Körner define the graph term with one exact type per blocklength, the types
converging to `P`.  That quantity equals the type-ball version used here. -/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X : Type*} [Fintype X]

/-- Largest independent set of `G^{⊠n}` among words of exact type `P` (`0` if there are none). -/
noncomputable def typeIndep (G : SimpleGraph X) (P : ProbDist X) (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ C : Finset (Fin n → X), IsIndepSet (strongPower G n) C ∧
    (∀ x ∈ C, ∀ a, (typeCount x a : ℝ) = n * P.pmf a) ∧ C.card = m }

/-- Csiszár–Körner (1981), eq. (3.2): supremum over sequences of types converging to `P`. -/
noncomputable def typeSequenceCapacity (G : SimpleGraph X) (P : ProbDist X) : ℝ :=
  sSup { r : ℝ | ∃ T : ℕ → ProbDist X, Tendsto (fun n => (T n).pmf) atTop (𝓝 P.pmf) ∧
    r = limsup (fun n : ℕ => log2 (typeIndep G (T n) n : ℝ) / (n : ℝ)) atTop }

lemma typeIndep_bdd (G : SimpleGraph X) (P : ProbDist X) (n : ℕ) :
    BddAbove { m : ℕ | ∃ C : Finset (Fin n → X), IsIndepSet (strongPower G n) C ∧
      (∀ x ∈ C, ∀ a, (typeCount x a : ℝ) = n * P.pmf a) ∧ C.card = m } :=
  ⟨Fintype.card (Fin n → X), by rintro _ ⟨C, _, _, rfl⟩; exact Finset.card_le_univ C⟩

lemma typeIndep_le_ball (G : SimpleGraph X) {P T : ProbDist X} {δ : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∑ x, |T.pmf x - P.pmf x| ≤ δ) : typeIndep G T n ≤ ballIndep G P δ n := by
  have hne : { m : ℕ | ∃ C : Finset (Fin n → X), IsIndepSet (strongPower G n) C ∧
      (∀ x ∈ C, ∀ a, (typeCount x a : ℝ) = n * T.pmf a) ∧ C.card = m }.Nonempty :=
    ⟨0, ∅, by simp [IsIndepSet], by simp, rfl⟩
  obtain ⟨C, h1, h2, h3⟩ := Nat.sSup_mem hne (typeIndep_bdd G T n)
  unfold typeIndep
  rw [← h3]
  refine card_le_ballIndep h1 fun x hx => ?_
  have := type_eq_of_count hn (h2 x hx)
  change ∑ a, |(empiricalType hn x).pmf a - P.pmf a| ≤ δ
  rw [this]; exact h

/-- The two definitions agree. -/
theorem typeSequenceCapacity_eq (G : SimpleGraph X) (P : ProbDist X) :
    typeSequenceCapacity G P = typeCapacity G P := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNe : Nonempty { δ : ℝ // 0 < δ } := ⟨⟨1, one_pos⟩⟩
  have hrate0 : ∀ (T : ℕ → ProbDist X) n, 0 ≤ log2 (typeIndep G (T n) n : ℝ) / (n : ℝ) :=
    fun T n => div_nonneg (log2_natCast_nonneg _) (Nat.cast_nonneg n)
  have hupper : ∀ T : ℕ → ProbDist X, Tendsto (fun n => (T n).pmf) atTop (𝓝 P.pmf) →
      limsup (fun n : ℕ => log2 (typeIndep G (T n) n : ℝ) / (n : ℝ)) atTop ≤ typeCapacity G P := by
    intro T hT
    refine le_ciInf fun δ => ?_
    refine limsup_le_limsup (v := ballRate G P δ) ?_
      (isCoboundedUnder_le_of_le atTop (x := 0) (hrate0 T)) (ballRate_bdd G P δ)
    have hcont : Continuous fun q : X → ℝ => ∑ x, |q x - P.pmf x| := by fun_prop
    have h1 := (hcont.tendsto P.pmf).comp hT
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds δ.2), eventually_gt_atTop 0] with n h2 hn
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h3 := typeIndep_le_ball G hn (le_of_lt h2)
    rcases Nat.eq_zero_or_pos (typeIndep G (T n) n) with h0 | h0
    · rw [h0]; simpa [log2] using log2_natCast_nonneg (ballIndep G P δ n)
    · exact log2_le_log2 (by exact_mod_cast h0) (by exact_mod_cast h3)
  have hbdd : BddAbove { r : ℝ | ∃ T : ℕ → ProbDist X,
      Tendsto (fun n => (T n).pmf) atTop (𝓝 P.pmf) ∧
      r = limsup (fun n : ℕ => log2 (typeIndep G (T n) n : ℝ) / (n : ℝ)) atTop } :=
    ⟨typeCapacity G P, by rintro _ ⟨T, hT, rfl⟩; exact hupper T hT⟩
  apply le_antisymm
  · exact csSup_le ⟨_, fun _ => P, tendsto_const_nhds, rfl⟩
      (by rintro _ ⟨T, hT, rfl⟩; exact hupper T hT)
  · refine le_of_forall_lt_imp_le_of_dense fun R hR => ?_
    -- a nonnegative rate below `A`
    rcases lt_or_ge R 0 with hneg | hR0
    · refine hneg.le.trans ((?_ : (0 : ℝ) ≤ _).trans
        (le_csSup hbdd ⟨fun _ => P, tendsto_const_nhds, rfl⟩))
      refine le_limsup_of_frequently_le (Eventually.frequently
        (Eventually.of_forall (hrate0 fun _ => P))) ?_
      refine isBoundedUnder_of_eventually_le (a := log2 (Fintype.card X : ℝ)) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine le_trans ?_ (ballRate_le G P 1 n)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h3 := typeIndep_le_ball G (P := P) (T := P) (δ := 1) hn (by simp)
      rcases Nat.eq_zero_or_pos (typeIndep G P n) with h0 | h0
      · rw [h0]; simpa [log2] using log2_natCast_nonneg (ballIndep G P 1 n)
      · exact log2_le_log2 (by exact_mod_cast h0) (by exact_mod_cast h3)
    have hfreq : ∀ j : ℕ, ∃ᶠ n in atTop, ∃ P' : ProbDist X,
        ∑ x, |P'.pmf x - P.pmf x| ≤ 1 / ((j : ℝ) + 1) ∧
        R ≤ log2 (typeIndep G P' n : ℝ) / (n : ℝ) := by
      intro j
      rw [frequently_atTop]
      intro m₀
      obtain ⟨m, hm, w, P', hmm, h1, h2, h3⟩ := exists_slice_words G P hR0 hR
        (δ := 1 / ((j : ℝ) + 1)) (by positivity) m₀
      refine ⟨m, hmm, P', h1, ?_⟩
      obtain ⟨g1, g2⟩ := image_indep w h3
      have h4 : ⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊ ≤ typeIndep G P' m := by
        have := le_csSup (typeIndep_bdd G P' m) ⟨_, g1, (by
          intro x hx a
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
          exact count_eq_of_type hm (h2 b) a), rfl⟩
        rwa [g2, Fintype.card_fin] at this
      have h5 : (2 : ℝ) ^ ((m : ℝ) * R) ≤ (typeIndep G P' m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h4)
      have h6 := Real.log_le_log (by positivity) h5
      rw [Real.log_rpow two_pos] at h6
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      unfold log2
      rw [le_div_iff₀ hm', le_div_iff₀ hl]
      linarith
    obtain ⟨φ, hφ, hgood⟩ := extraction_forall_of_frequently hfreq
    choose Pj hPj1 hPj2 using hgood
    let T : ℕ → ProbDist X := fun n => if h : ∃ j, φ j = n then Pj h.choose else P
    have hTφ : ∀ j, T (φ j) = Pj j := by
      intro j
      have h : ∃ i, φ i = φ j := ⟨j, rfl⟩
      simp only [T, dif_pos h]
      rw [hφ.injective h.choose_spec]
    have hT : Tendsto (fun n => (T n).pmf) atTop (𝓝 P.pmf) := by
      rw [tendsto_pi_nhds]
      intro x
      rw [Metric.tendsto_atTop]
      intro e he
      obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt he
      refine ⟨φ j₀, fun n hn => ?_⟩
      by_cases h : ∃ j, φ j = n
      · obtain ⟨j, rfl⟩ := h
        have hjj : j₀ ≤ j := hφ.le_iff_le.mp hn
        rw [hTφ, Real.dist_eq]
        have h1 := Finset.single_le_sum (f := fun x => |(Pj j).pmf x - P.pmf x|)
          (fun x _ => abs_nonneg _) (Finset.mem_univ x)
        have h2 : 1 / ((j : ℝ) + 1) ≤ 1 / ((j₀ : ℝ) + 1) := by gcongr
        exact (h1.trans (hPj1 j)).trans_lt (h2.trans_lt hj₀)
      · simp only [T, dif_neg h, dist_self]; exact he
    refine le_trans ?_ (le_csSup hbdd ⟨T, hT, rfl⟩)
    refine le_limsup_of_frequently_le ?_ ?_
    · refine hφ.tendsto_atTop.frequently (Eventually.frequently (Eventually.of_forall fun j => ?_))
      rw [hTφ]; exact hPj2 j
    · refine isBoundedUnder_of_eventually_le (a := log2 (Fintype.card X : ℝ)) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h3 : typeIndep G (T n) n ≤ ballIndep G (T n) 1 n :=
        typeIndep_le_ball G hn (by simp)
      refine le_trans ?_ (ballRate_le G (T n) 1 n)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      rcases Nat.eq_zero_or_pos (typeIndep G (T n) n) with h0 | h0
      · rw [h0]; simpa [log2] using log2_natCast_nonneg (ballIndep G (T n) 1 n)
      · exact log2_le_log2 (by exact_mod_cast h0) (by exact_mod_cast h3)

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
