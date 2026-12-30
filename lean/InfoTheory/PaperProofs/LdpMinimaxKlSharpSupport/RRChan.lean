import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.PoiScalar

/-!
# `k`-ary randomized response and coordinate-wise risk reductions
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- `k`-ary randomized response `Q₁`: keep the letter with odds `e^ε : 1`. -/
noncomputable def rrCh (k : ℕ) (ε : ℝ) : DMC (Fin k) (Fin k) where
  trans x y := (if x = y then Real.exp ε else 1) / (Real.exp ε + k - 1)
  nonneg x y := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact x.elim0)
    have := Real.exp_pos ε
    refine div_nonneg (by split_ifs <;> linarith) (by linarith)
  sum_one x := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact x.elim0)
    have hE := Real.exp_pos ε
    rw [← Finset.sum_div, div_eq_one_iff_eq (by linarith)]
    have : ∀ y, (if x = y then Real.exp ε else 1) = 1 + if x = y then Real.exp ε - 1 else 0 := fun y => by
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib]
    simp; ring

/-- Randomized-response minimax risk `R_n^RR(k, ε)`. -/
noncomputable def rrRisk (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ := minimaxRisk (rrCh k ε) n

/-- False-report probability and slope. -/
noncomputable def rrb (k : ℕ) (ε : ℝ) : ℝ := 1 / (Real.exp ε + k - 1)
noncomputable def rrd (k : ℕ) (ε : ℝ) : ℝ := (Real.exp ε - 1) / (Real.exp ε + k - 1)

lemma rr_marg {k : ℕ} (ε : ℝ) (p : ProbDist (Fin k)) (i : Fin k) :
    outputMarginal (rrCh k ε) p.pmf i = rrb k ε + rrd k ε * p.pmf i := by
  unfold outputMarginal rrb rrd
  have : ∀ x, p.pmf x * (rrCh k ε).trans x i =
      (p.pmf x + if x = i then p.pmf x * (Real.exp ε - 1) else 0) / (Real.exp ε + k - 1) := by
    intro x
    show p.pmf x * ((if x = i then Real.exp ε else 1) / (Real.exp ε + k - 1)) = _
    split_ifs <;> ring
  simp only [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib, p.sum_one, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  ring

theorem subsetSelection_ldp {k m s : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {Q : DMC (Fin k) (Fin m)}
    (h : IsSubsetSelection (Real.exp ε) s Q) : IsEpsLDP ε Q := by
  obtain ⟨S, c, hc, -, hQ⟩ := h
  intro x x' y
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [hQ, hQ]
  have h1 : staircasePattern (Real.exp ε) (S y) x ≤ Real.exp ε * staircasePattern (Real.exp ε) (S y) x' := by
    unfold staircasePattern; split_ifs <;> nlinarith
  have := mul_le_mul_of_nonneg_left h1 hc.le
  linarith

theorem ldpRisk_le_ssRisk {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : ldpRisk k ε n ≤ ssRisk k ε n := by
  unfold ldpRisk ssRisk
  exact le_iInf fun s => le_iInf fun _ => le_iInf fun m => le_iInf fun Q => le_iInf fun h =>
    iInf_le_of_le m <| iInf_le_of_le Q <| iInf_le _ (subsetSelection_ldp hε h)

theorem rrCh_subsetSelection {k : ℕ} (hk : 0 < k) (ε : ℝ) : IsSubsetSelection (Real.exp ε) 1 (rrCh k ε) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hE := Real.exp_pos ε
  refine ⟨fun y => {y}, 1 / (Real.exp ε + k - 1), one_div_pos.mpr (by linarith), fun y => Finset.card_singleton y, fun x y => ?_⟩
  show (if x = y then Real.exp ε else 1) / (Real.exp ε + k - 1) = _
  unfold staircasePattern
  simp only [Finset.mem_singleton]; ring

theorem ssRisk_le_rrRisk {k : ℕ} (hk : 2 ≤ k) (ε : ℝ) (n : ℕ) : ssRisk k ε n ≤ rrRisk k ε n :=
  iInf_le_of_le 1 <| iInf_le_of_le ⟨le_rfl, by omega⟩ <| iInf_le_of_le k <| iInf_le_of_le (rrCh k ε) <|
    iInf_le _ (rrCh_subsetSelection (by omega) ε)

/-- Two-stage reduction of the RR risk to the letter counts. -/
theorem rr_two_stage {k : ℕ} (hk : 0 < k) (ε : ℝ) (t m : ℕ) {s : ℝ} (hs : 0 < s) (r : ℕ → ℕ → ℝ)
    (hr : ∀ a c, 0 < r a c) {B : ℝ}
    (hB : ∀ p : ProbDist (Fin k), ∑ i, binE t (rrb k ε + rrd k ε * p.pmf i) (fun a =>
      binE m (rrb k ε + rrd k ε * p.pmf i) fun c => phi (s * p.pmf i) (r a c)) ≤ B) :
    ENNReal.ofReal s * rrRisk k ε (t + m) ≤ ENNReal.ofReal B := by
  refine minimaxRisk_two_stage hk (rrCh k ε) t m hs
    (fun y₁ y₂ i => r (∑ l, if y₁ l = i then 1 else 0) (∑ l, if y₂ l = i then 1 else 0)) (fun _ _ _ => hr _ _) fun p => ?_
  refine le_trans (le_of_eq ?_) (hB p)
  have h1 : ∑ y, outputMarginal (rrCh k ε) p.pmf y = 1 := marg_sum' _ p
  simp only [EE_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rr_marg]
  have h2 : ∀ a : ℕ, EE (outputMarginal (rrCh k ε) p.pmf) m
      (fun y₂ => phi (s * p.pmf i) (r a (∑ l, if y₂ l = i then 1 else 0))) =
      binE m (outputMarginal (rrCh k ε) p.pmf i) fun c => phi (s * p.pmf i) (r a c) := fun a =>
    EE_count h1 i m fun c => phi (s * p.pmf i) (r a c)
  simp only [h2]
  exact EE_count h1 i t fun a => binE m (outputMarginal (rrCh k ε) p.pmf i) fun c => phi (s * p.pmf i) (r a c)

/-- One-stage version. -/
theorem rr_one_stage {k : ℕ} (hk : 0 < k) (ε : ℝ) (m : ℕ) {s : ℝ} (hs : 0 < s) (r : ℕ → ℝ) (hr : ∀ c, 0 < r c) {B : ℝ}
    (hB : ∀ p : ProbDist (Fin k), ∑ i, binE m (rrb k ε + rrd k ε * p.pmf i) (fun c => phi (s * p.pmf i) (r c)) ≤ B) :
    ENNReal.ofReal s * rrRisk k ε m ≤ ENNReal.ofReal B := by
  have := rr_two_stage hk ε 0 m hs (fun _ c => r c) (fun _ c => hr c) (B := B) fun p => by
    simpa only [binE_one] using hB p
  rwa [Nat.zero_add] at this

lemma probDist_le_one {k : ℕ} (p : ProbDist (Fin k)) (i : Fin k) : p.pmf i ≤ 1 := by
  rw [← p.sum_one]; exact Finset.single_le_sum (fun j _ => p.nonneg j) (Finset.mem_univ i)

lemma rr_le_one {k : ℕ} {ε : ℝ} (p : ProbDist (Fin k)) (i : Fin k) : rrb k ε + rrd k ε * p.pmf i ≤ 1 := by
  rw [← rr_marg]
  have h := marg_sum' (rrCh k ε) p
  rw [← h]
  exact Finset.single_le_sum (fun j _ => outputMarginal_nonneg _ p.nonneg j) (Finset.mem_univ i)

/-- Sum of scalar risks: heavy coordinates pay `(1 - p_i)/2`, light ones at most `V`. -/
lemma combine_poisson {k : ℕ} (hk : 1 ≤ k) (p : ProbDist (Fin k)) {ρ : Fin k → ℝ} {s T V e : ℝ} (hs : 0 < s)
    (hT : 0 ≤ T) (hV : 1 / 2 ≤ V) (hsT : 2 * T * k < s)
    (hA : ∀ i, s * p.pmf i ≤ 2 * T → ρ i ≤ V + e) (hB : ∀ i, 2 * T < s * p.pmf i → ρ i ≤ (1 - p.pmf i) / 2 + e) :
    ∑ i, ρ i ≤ ((k : ℝ) - 1) * V + k * T / s + k * e := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i => s * p.pmf i ≤ 2 * T
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hne : S ≠ Finset.univ := by
    intro h
    have h1 : ∀ i, s * p.pmf i ≤ 2 * T := fun i => by
      have := h ▸ Finset.mem_univ i; exact (Finset.mem_filter.mp this).2
    have h2 : s ≤ k * (2 * T) := by
      calc s = ∑ i, s * p.pmf i := by rw [← Finset.mul_sum, p.sum_one, mul_one]
        _ ≤ ∑ _i : Fin k, 2 * T := Finset.sum_le_sum fun i _ => h1 i
        _ = _ := by simp
    linarith
  have hcard : S.card ≤ k - 1 := by
    have := Finset.card_lt_univ_of_notMem (s := S) (Classical.choose_spec (by
      by_contra hcon; push Not at hcon; exact hne (Finset.eq_univ_of_forall hcon) : ∃ x, x ∉ S))
    rw [Fintype.card_fin] at this; omega
  have h3 := weakPrivacy_Q1_sum_bound p.pmf p.sum_one S hcard hk hV hT hs fun i hi => by
    rw [le_div_iff₀ hs, mul_comm]; exact (Finset.mem_filter.mp hi).2
  have h4 : ∑ i, ρ i ≤ ∑ i, ((if i ∈ S then V else (1 - p.pmf i) / 2) + e) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact hA i (Finset.mem_filter.mp h).2
    · exact hB i (not_le.mp fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩))
  refine h4.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_add_sum_compl S]
  have e1 : ∑ i ∈ S, (if i ∈ S then V else (1 - p.pmf i) / 2) = S.card * V := by
    rw [Finset.sum_congr rfl fun i hi => if_pos hi]; simp
  have e2 : ∑ i ∈ Sᶜ, (if i ∈ S then V else (1 - p.pmf i) / 2) = ∑ i ∈ Sᶜ, (1 - p.pmf i) / 2 :=
    Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_compl.mp hi)
  rw [e1, e2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Gaussian-window version: heavy coordinates are negligible. -/
lemma combine_gauss {k : ℕ} (hk : 1 ≤ k) (p : ProbDist (Fin k)) {ρ : Fin k → ℝ} {s T V e : ℝ}
    (hV : 0 ≤ V) (hsT : 2 * T * k < s)
    (hA : ∀ i, s * p.pmf i ≤ 2 * T → ρ i ≤ V + e) (hB : ∀ i, 2 * T < s * p.pmf i → ρ i ≤ e) :
    ∑ i, ρ i ≤ ((k : ℝ) - 1) * V + k * e := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, 2 * T < s * p.pmf i := by
    by_contra hcon; push Not at hcon
    have h2 : s ≤ k * (2 * T) := by
      calc s = ∑ i, s * p.pmf i := by rw [← Finset.mul_sum, p.sum_one, mul_one]
        _ ≤ ∑ _i : Fin k, 2 * T := Finset.sum_le_sum fun i _ => hcon i
        _ = _ := by simp
    linarith
  have h4 : ∀ i, ρ i ≤ (if i = i₀ then 0 else V) + e := by
    intro i
    split_ifs with h
    · subst h; linarith [hB i hi₀]
    · rcases le_or_gt (s * p.pmf i) (2 * T) with h1 | h1
      · exact hA i h1
      · linarith [hB i h1]
  refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
  have e1 : ∀ i, (if i = i₀ then 0 else V) = V - if i = i₀ then V else 0 := fun i => by split_ifs <;> ring
  simp only [e1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp; ring

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
