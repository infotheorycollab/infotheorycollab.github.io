import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectScores

/-! A deterministic conditional description at any rate above the conditional
information density mean, with simultaneous one-sided guarantees on finite scores. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {A B S I : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype I]

def density (p : A → ProbDist B) (s : A → S) (q : S → ProbDist B) (x : A × B) :=
  log2 ((p x.1).pmf x.2) - log2 ((q (s x.1)).pmf x.2)

lemma grow {r : ℝ} (hr : 0 < r) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D ≤ (2 : ℝ) ^ ((n : ℝ) * r) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (log2 (max 1 D) / r))] with n hn
  have h : log2 (max 1 D) ≤ (n : ℝ) * r := (div_le_iff₀ hr).mp hn
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h
  rw [exp_log2 _ (by positivity)] at hh
  exact (le_max_right _ _).trans hh

lemma cover_exp {R r δ : ℝ} (hr : r < R) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (2 : ℝ) ^ (n * R) ≤ M →
      Real.exp (-(M * (2 : ℝ) ^ (-(n * r)))) ≤ δ := by
  filter_upwards [grow (sub_pos.mpr hr) (-Real.log δ)] with n hn M hM
  rw [← Real.le_log_iff_exp_le hd, neg_le]
  rw [mul_sub, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hM (by positivity))

theorem describe (P : ProbDist A) (p : A → ProbDist B) (s : A → S) (q : S → ProbDist B)
    (hq : ∀ a b, 0 < (pair P p).pmf (a,b) → 0 < (q (s a)).pmf b)
    (f : I → A × B → ℝ) {r R ε δ : ℝ}
    (hr : 0 ≤ r) (hdens : avg (pair P p) (density p s q) ≤ r)
    (hε : 0 < ε) (hR : r + ε < R) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (2 : ℝ) ^ (n * R) ≤ M →
      ∃ (enc : (Fin n → A) → Fin M) (dec : (Fin n → S) → Fin M → Fin n → B),
        avg (iidDist P n) (fun x =>
          flag (¬typical (pair P p) f ε
            (fun i => (x i, dec (s ∘ x) (enc x) i)))) ≤ δ := by
  let F : Option I → A × B → ℝ := fun i => Option.elim i (density p s q) f
  let Q := pair P p
  filter_upwards [simultaneous Q F hε (half_pos hδ), cover_exp hR (half_pos hδ)]
    with n hn he M hM
  let y := (2 : ℝ) ^ (-(n * (r + ε)))
  have hy : 0 < y := by unfold y; positivity
  have hy' : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (by positivity))
  let G (x : Fin n → A) (b : Fin n → B) := typical Q F ε (fun i => (x i,b i))
  have h (x : Fin n → A) (b : Fin n → B) (hg : G x b) :
      (product fun i => p (x i)).pmf b * y ≤ (product fun i => q (s (x i))).pmf b := by
    have hp (i) : 0 < (p (x i)).pmf (b i) :=
      pos_of_mul_pos_right (hg.1 i) (P.nonneg _)
    have hq' (i) := hq (x i) (b i) (hg.1 i)
    have hh := hg.2 none
    change ∑ i, density p s q (x i,b i) ≤ n * (avg (pair P p) (density p s q) + ε) at hh
    simp only [density, sum_sub_distrib] at hh hdens
    simp only [product,y]
    rw [← product_log2 hp, ← product_log2 hq', ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg (α := ℝ) n)]
  have hMp : 0 < M := by exact_mod_cast (show (0 : ℝ) < M from lt_of_lt_of_le (by positivity) hM)
  obtain ⟨enc,dec,hc⟩ := conditional_cover (iidDist P n) (fun x => s ∘ x)
    (fun x => product fun i => p (x i)) (fun u => product fun i => q (u i))
    G hy.le hy' h M hMp
  refine ⟨enc,dec,le_trans (avg_le _ ?_) (hc.trans ?_)⟩
  · intro x
    by_cases hg : G x (dec (s ∘ x) (enc x))
    · have hg' : typical Q f ε (fun i => (x i, dec (s ∘ x) (enc x) i)) :=
        ⟨hg.1,fun i => hg.2 (some i)⟩
      simp [flag, hg, show Q = pair P p from rfl] at hg' ⊢
      simp [hg']
    · simp only [flag, hg, not_false_eq_true, ite_true]
      split <;> norm_num
  · have htail := avg_pair_iid P p (n := n) (fun z => flag (¬typical Q F ε z))
    apply le_trans (add_le_add (htail.le.trans hn) (he M hM))
    linarith

end
end InfoTheory.PaperProofs.Dmbc.Direct
