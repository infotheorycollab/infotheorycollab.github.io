import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Results
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertA
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertSmall
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertB
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertC
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertD
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertE
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertF
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.CertG

/-! # The high-deletion capacity limit of the `q`-ary deletion channel

The numbered results of the paper, for the alphabet `Fin q`.

Objects (all entropies in nats unless a name ends in `bits`):
* `copies x m` is the output word when the letter `x i` is emitted `m i` times, in order;
* `iid ν n` is the law of `n` independent copy counts with law `ν`. For `ν = bern p` the channel is
  the deletion channel with retention probability `p` (`channel_law`), and for a Poisson law it is
  the Poisson-copy channel;
* `ent μ Y` is the Shannon entropy of the discrete random variable `Y`, and
  `info P μ f = H(Y) - ∑ₓ P(x) H(Y | X = x)`;
* `J (Fin q) ν n` is the supremum of `info` over all laws of the `n` input letters;
* `Cbits q d` is the limit of `J / n` in bits at deletion probability `d` (`capacity_limit`), and
  `L q` is the limit of `Cbits q d / (1 - d)` as `d → 1⁻`. -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology unitInterval NNReal Nat
open InfoTheory.PaperProofs.QaryDeletion
namespace InfoTheory.PaperProofs.QaryDeletionLargeAlphabet

variable {q : ℕ}

/-- The Bernoulli-count channel is the deletion channel. -/
theorem channel_law {n : ℕ} (p : I) (x : Fin n → Fin q) (y : List (Fin q)) :
    pr (iid (bern p) n) (copies x) y = ∑ S : Finset (Fin n),
      if keepAt x S = y then (p:ℝ) ^ S.card * (1 - p) ^ (n - S.card) else 0 :=
  deletion_law p x y

/-- `C_q(d) = lim_n (1/n) sup I(X^n; Y)`, in bits. -/
theorem capacity_limit (hq : 2 ≤ q) (d : ℝ) :
    Tendsto (fun n : ℕ => J (Fin q) (bern (ret (1 - d))) n / log 2 / n) atTop (𝓝 (Cbits q d)) :=
  Cbits_tendsto hq d

/-- Theorem 1, part 1: the limit defining `L(q)` exists, the normalized capacity is monotone in the
retention probability, and `(ln 2) L(q) = inf_p C(p)/p`. -/
theorem existence (hq : 2 ≤ q) :
    Tendsto (fun d => Cbits q d / (1 - d)) (𝓝[<] (1:ℝ)) (𝓝 (L q)) ∧
    (∀ p r : ℝ, 0 < p → p ≤ r → r ≤ 1 → C (Fin q) (ret p) / p ≤ C (Fin q) (ret r) / r) ∧
    log 2 * L q = sInf ((fun p : I => C (Fin q) p / p) '' {p | 0 < (p:ℝ) ∧ (p:ℝ) < 1}) := by
  haveI : NeZero q := ⟨by omega⟩
  refine ⟨by rw [L_eq hq]; exact L_tendsto hq, fun p r hp hpr hr => ?_, (ell_eq hq).symm⟩
  have h1 := ret_val hp.le (hpr.trans hr)
  have h2 := ret_val (hp.le.trans hpr) hr
  have := C_ratio_mono (α := Fin q) (p := ret p) (r := ret r) (by rw [h1]; exact hp)
    (show (ret p : ℝ) ≤ ret r by rw [h1, h2]; exact hpr)
  rwa [h1, h2] at this

/-- Theorem 1, part 2: the Poisson-copy bounds for every input law. -/
theorem poisson_copy (hq : 2 ≤ q) {r : ℝ≥0} (hr : 0 < r) (n : ℕ) (P : Measure (Fin n → Fin q))
    [IsProbabilityMeasure P] :
    info P (iid (poissonMeasure r) n) copies - ent (poissonMeasure (n * r)) (fun k => k) ≤
      n * r * (log 2 * L q) ∧
    info P (iid (bern (ret (1 - exp (-r)))) n) copies - n * r * hb (rdef r) ≤
      info P (iid (poissonMeasure r) n) copies ∧
    info P (iid (poissonMeasure r) n) copies ≤
      info P (iid (bern (ret (1 - exp (-r)))) n) copies := by
  haveI : NeZero q := ⟨by omega⟩
  have e : ret (1 - exp (-(r:ℝ))) = occ (poissonMeasure r) := by
    refine Subtype.ext ?_
    rw [pois_occ, ret_val]
    · have : exp (-(r:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by simp)
      linarith
    · linarith [exp_pos (-(r:ℝ))]
  rw [e, ← ell_eq hq, ← HK_pois]
  exact ⟨pois_upper hr n P, pois_lower hr n P, pois_kept hr n P⟩

/-- Theorem 1, part 3: the finite-block enclosure. -/
theorem finite_block_enclosure (hq : 2 ≤ q) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {n : ℕ} (hn : 0 < n) :
    (J (Fin q) (bern (ret p)) n - Hbin n p) / (n * -log (1 - p)) - hb (rdef (-log (1 - p))) ≤
      log 2 * L q ∧
    log 2 * L q ≤ J (Fin q) (bern (ret p)) n / (n * p) := by
  haveI : NeZero q := ⟨by omega⟩
  have e := ret_val h0.le h1.le
  have h := finite_block (α := Fin q) (ret p) (by rwa [e]) (by rwa [e]) hn
  rwa [e, ell_eq hq] at h

/-- Theorem 1, part 3: width of the enclosure at `p = 1/m`, `n = m²`. -/
theorem enclosure_width (hq : 2 ≤ q) {m : ℕ} (hm : 2 ≤ m) :
    J (Fin q) (bern (ret (1 / m))) (m ^ 2) / ((m ^ 2 : ℕ) * (1 / m)) -
      ((J (Fin q) (bern (ret (1 / m))) (m ^ 2) - Hbin (m ^ 2) (1 / m)) /
        ((m ^ 2 : ℕ) * -log (1 - 1 / m)) - hb (rdef (-log (1 - 1 / m)))) ≤
      log q / m + hb (1 / m) + log (exp 1 * (m + 1)) / m := by
  haveI : NeZero q := ⟨by omega⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have e : (ret (1 / m) : ℝ) = 1 / m := ret_val (by positivity) (by rw [div_le_one] <;> linarith)
  have h := finite_width (α := Fin q) hm (ret (1 / m)) e
  rwa [e, Fintype.card_fin] at h

/-- The horizon reduction (remark after Theorem 1). -/
theorem horizon_reduction (hq : 2 ≤ q) {t : ℝ≥0} (ht : 0 < t) {U : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ P : Measure (Fin n → Fin q), IsProbabilityMeasure P →
      info P (iid (poissonMeasure (t / n)) n) copies ≤ U) : t * (log 2 * L q) ≤ U := by
  haveI : NeZero q := ⟨by omega⟩
  rw [← ell_eq hq]; exact horizon ht h

/-- Theorem 2, the random-landmark order-entropy inequality. The cells have mean `r`, so the letter
`a` has mass `x_a = r · #{i : x i = a}`; `cnt x m a` is the number `N_a` of copies of `a` in the
output and `extra a y` is the number of maximal runs of `a` in `y` beyond the first. -/
theorem random_landmark (hq : 2 ≤ q) {n : ℕ} {r : ℝ≥0} (hr : 0 < r) (x : Fin n → Fin q) :
    ∑ a, exp (-(r * Fintype.card {i // x i = a})) / (2 * (r * Fintype.card {i // x i = a})) *
      ∫ m, (extra a (copies x m) : ℝ) ∂(iid (poissonMeasure r) n) ≤
      condEnt (iid (poissonMeasure r) n) (copies x) (cnt x) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [condEnt_counts]; exact landmark hr x

/-- Theorem 3, the consecutive-distinct-run converse. -/
theorem run_converse (hq : 2 ≤ q) {s w t : ℝ} (hs : 0 < s) (hw : 0 < w) (ht : 0 < t) :
    log 2 * L q ≤ sSup (Phi (log q) s w '' Set.Ioc 0 t) +
      (ent (poissonMeasure t.toNNReal) (fun k => k) +
        ∫ k, Gst q w k ∂(poissonMeasure t.toNNReal)) / t := by
  haveI : NeZero q := ⟨by omega⟩
  have h := converse (α := Fin q) (by rwa [Fintype.card_fin]) hs hw ht
  rwa [Fintype.card_fin, ell_eq hq] at h

/-- Theorem 3: the exponent is written out, the supremum is finite, `W_m` is the total weight of the
sequences of `m` run letters without equal neighbours, it satisfies the printed recursion, and
`G*(k) ≤ k² w`. -/
theorem run_weights (hq : 2 ≤ q) {w : ℝ} (hw : 0 < w) :
    (∀ B s x : ℝ, Phi B s w x = log (x / s) - 1 + (B + log (exp s - 1)) * (1 - rdef x) +
      max (-log w + log (exp s - 1) - exp (-x) / (2 * x)) 0 * rdef x) ∧
    (∀ B s t : ℝ, 0 < s → BddAbove (Phi B s w '' Set.Ioc 0 t)) ∧
    (∀ m : ℕ, Wm q w (m + 1) = ∑ a : Fin q, ∑ y : Fin m → Fin q,
      (q:ℝ)⁻¹ * seqWeight w {a} a (List.ofFn y)) ∧
    (∀ m : ℕ, Wm q w (m + 1) = ∑ d ∈ Finset.Icc 1 (min (m + 1) q), vrec q w (m + 1) d) ∧
    (vrec q w 1 1 = 1 ∧ ∀ d, d ≠ 1 → vrec q w 1 d = 0) ∧
    (∀ m d : ℕ, vrec q w (m + 2) (d + 1) =
      d * w * vrec q w (m + 1) (d + 1) + (q - d) / q * vrec q w (m + 1) d) ∧
    Wm q w 0 = 1 ∧ Wm q w 1 = 1 ∧ Wm q w 2 = (q - 1) / q ∧
    (∀ k m : ℕ, m ≤ k → log (Wm q w m) ≤ Gst q w k) ∧
    (∀ k : ℕ, ∃ m ≤ k, Gst q w k = log (Wm q w m)) ∧
    ∀ k : ℕ, Gst q w k ≤ k ^ 2 * w := by
  refine ⟨fun _ _ _ => rfl, fun B s t hs => Phi_bdd hs t, Wm_sequences hq w, fun m => ?_,
    ⟨by simp [vrec], fun d hd => by simp [vrec, hd]⟩, fun m d => rfl, by simp [Wm], ?_, W_two hq w,
    fun k m hm => ?_, fun k => ?_, Gst_le hq hw⟩
  · rw [Wm, ite_eq_right (Nat.succ_ne_zero m)]
  · have : min 1 q = 1 := by omega
    simp [Wm, this, vrec]
  · exact Finset.le_sup' (fun m => log (Wm q w m)) (Finset.mem_range.mpr (by omega))
  · obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (k + 1))
      Finset.nonempty_range_add_one fun m => log (Wm q w m)
    exact ⟨m, by simpa [Nat.lt_succ_iff] using hm, h⟩

/-- Lemma 1, the repetition lower bound. -/
theorem repetition_lower (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) :
    log q - repLoss (log q) s - hb ((1 - exp (-s)) / (s * q)) ≤ log 2 * L q ∧
      log q - repLoss (log q) s - hb (1 / q) ≤
        log q - repLoss (log q) s - hb ((1 - exp (-s)) / (s * q)) := by
  haveI : NeZero q := ⟨by omega⟩
  have h := repetition_bound (α := Fin q) (by rwa [Fintype.card_fin]) hs
  rw [Fintype.card_fin, ell_eq hq] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- Theorem 4: the stationary point is unique, and `(ln 2) L(q)` lies in an explicit window around
the repetition value there. -/
theorem large_alphabet (hq : 1024 ≤ log (q:ℝ)) :
    (∃! s : ℝ, s ∈ Set.Icc (2 / log (q:ℝ)) (3 / log (q:ℝ)) ∧
      (log q + log (exp s - 1)) * s * deriv rdef s = 1) ∧
    ∀ s : ℝ, s ∈ Set.Icc (2 / log (q:ℝ)) (3 / log (q:ℝ)) →
      (log q + log (exp s - 1)) * s * deriv rdef s = 1 →
      -hb (1 / q) ≤ log 2 * L q - (log q - repLoss (log q) s) ∧
      log 2 * L q - (log q - repLoss (log q) s) ≤
        log (exp 1 * ((q:ℝ) ^ (1 / 40 : ℝ) + 1)) / (q:ℝ) ^ (1 / 40 : ℝ) +
          ((q:ℝ) ^ (1 / 40 : ℝ) + 1) / ((q:ℝ) ^ (1 / 40 : ℝ)) ^ 2 := by
  have hq2 : 2 ≤ q := by
    by_contra h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hq
  haveI : NeZero q := ⟨by omega⟩
  refine ⟨existsUnique_alphabet_stationary q hq, fun s h1 h2 => ?_⟩
  have hB : (0:ℝ) < log q := by linarith
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h1.1
  have h2' : (log (q:ℝ) + log (exp s - 1)) * slope s = 1 := by
    rw [← stationary_slope hs.ne', ← mul_assoc]; exact h2
  have h4 := power_sandwich (α := Fin q) (s := s)
  rw [Fintype.card_fin] at h4
  have h5 := h4 hq h1.1 h1.2 h2'
  rwa [ell_eq hq2] at h5

/-- Theorem 4: the expansion in nats, with an explicit constant. -/
theorem expansion_explicit (hq : 1024 ≤ log (q:ℝ)) :
    |log q - log 2 * L q - (log (log q) + 2 - log 2 + (-log (log q) + log 2 - 5 / 3) / log q)| ≤
      20000 * (log (log q) ^ 2 / log q ^ 2) := by
  have hq2 : 2 ≤ q := by
    by_contra h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hq
  haveI : NeZero q := ⟨by omega⟩
  have h := loss_expansion (α := Fin q) (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin, ell_eq hq2] at h

/-- Theorem 4: the expansion in nats as `q → ∞`. -/
theorem expansion_nats :
    (fun q : ℕ => log q - log 2 * L q - (log (log q) + 2 - log 2 +
      (-log (log q) + log 2 - 5 / 3) / log q)) =O[atTop]
      fun q : ℕ => log (log q) ^ 2 / log q ^ 2 := loss_isBigO

/-- Theorem 4: `L(q) = log₂ q - log₂ ln q - (2 log₂ e - 1) + o(1)`. -/
theorem expansion_bits :
    Tendsto (fun q : ℕ => L q - (logb 2 q - logb 2 (log q) - (2 * logb 2 (exp 1) - 1)))
      atTop (𝓝 0) := loss_bits

/-- Proposition 1 and Table I: bounds in bits. -/
theorem table_bounds :
    (0.1391 ≤ L 4 ∧ L 4 ≤ 2.2242) ∧ (0.4605 ≤ L 6 ∧ L 6 ≤ 2.5626) ∧
    (0.7125 ≤ L 8 ∧ L 8 ≤ 2.7745) ∧ (1.0901 ≤ L 12 ∧ L 12 ≤ 3.0422) ∧
    (1.3698 ≤ L 16 ∧ L 16 ≤ 3.2160) ∧ (1.4866 ≤ L 18 ∧ L 18 ≤ 3.2891) ∧
    (2.0721 ≤ L 32 ∧ L 32 ≤ 3.6839) ∧ (2.8041 ≤ L 64 ∧ L 64 ≤ 4.2157) ∧
    (4.3369 ≤ L 256 ∧ L 256 ≤ 5.4654) ∧ (5.9475 ≤ L 1024 ∧ L 1024 ≤ 6.8784) ∧
    (11.1084 ≤ L (2 ^ 16) ∧ L (2 ^ 16) ≤ 11.6635) ∧
    (25.9208 ≤ L (2 ^ 32) ∧ L (2 ^ 32) ≤ 26.0861) := by
  rw [show (2:ℕ) ^ 16 = 65536 by norm_num, show (2:ℕ) ^ 32 = 4294967296 by norm_num]
  simp only [L_eq (show 2 ≤ 4 by norm_num), L_eq (show 2 ≤ 6 by norm_num),
    L_eq (show 2 ≤ 8 by norm_num), L_eq (show 2 ≤ 12 by norm_num), L_eq (show 2 ≤ 16 by norm_num),
    L_eq (show 2 ≤ 18 by norm_num), L_eq (show 2 ≤ 32 by norm_num), L_eq (show 2 ≤ 64 by norm_num),
    L_eq (show 2 ≤ 256 by norm_num), L_eq (show 2 ≤ 1024 by norm_num),
    L_eq (show 2 ≤ 65536 by norm_num), L_eq (show 2 ≤ 4294967296 by norm_num)]
  have h4 := row4; have h6 := row6; have h8 := row8; have h12 := row12; have h16 := row16
  have h18 := row18; have h32 := row32; have h64 := row64; have h256 := row256
  have h1024 := row1024; have hB := row65536; have hC := row4294967296
  push_cast at h4 h6 h8 h12 h16 h18 h32 h64 h256 h1024 hB hC
  norm_num at h4 h6 h8 h12 h16 h18 h32 h64 h256 h1024 hB hC ⊢
  exact ⟨h4, h6, h8, h12, h16, h18, h32, h64, h256, h1024, hB, hC⟩

private theorem pen16 : ell (Fin 16) / log 2 ≤ logb 2 (16 : ℕ) - ((98 / 125 : ℚ) : ℝ) :=
  penalty_bits (P := par16.P) (by decide +kernel) (by
    have h := cert_sound (α := Fin 16) par16 false 16 _ _ _ scalar16 exp16 pois16 (by norm_num)
      (by simp)
    rwa [Fintype.card_fin] at h)

private theorem pen18 : ell (Fin 18) / log 2 ≤ logb 2 (18 : ℕ) - ((1101 / 1250 : ℚ) : ℝ) :=
  penalty_bits (P := par18.P) (by decide +kernel) (by
    have h := cert_sound (α := Fin 18) par18 false 18 _ _ _ scalar18 exp18 pois18 (by norm_num)
      (by simp)
    rwa [Fintype.card_fin] at h)

/-- Proposition 1: bounds uniform in the alphabet size. -/
theorem uniform_bounds :
    (∀ q : ℕ, 16 ≤ q → L q ≤ logb 2 q - 0.7840) ∧ (∀ q : ℕ, 18 ≤ q → L q ≤ logb 2 q - 0.8808) := by
  have u17 (q : ℕ) (h : 17 ≤ q) : L q ≤ logb 2 q - 0.7916 := by
    haveI : NeZero q := ⟨by omega⟩
    have := unifU17 (α := Fin q) (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at this
    rw [L_eq (by omega)]; norm_num at this ⊢; exact this
  have u19 (q : ℕ) (h : 19 ≤ q) : L q ≤ logb 2 q - 0.8836 := by
    haveI : NeZero q := ⟨by omega⟩
    have := unifU19 (α := Fin q) (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at this
    rw [L_eq (by omega)]; norm_num at this ⊢; exact this
  constructor
  · intro q hq
    rcases Nat.lt_or_ge q 17 with h | h
    · obtain rfl : q = 16 := by omega
      have := pen16
      rw [L_eq (by norm_num)]; norm_num at this ⊢; exact this
    · linarith [u17 q h]
  · intro q hq
    rcases Nat.lt_or_ge q 19 with h | h
    · obtain rfl : q = 18 := by omega
      have := pen18
      rw [L_eq (by norm_num)]; norm_num at this ⊢; exact this
    · linarith [u19 q h]

/-- Proposition 1: the bound for six letters is below the erasure bound. -/
theorem below_erasure : L 6 < logb 2 6 := by
  have h := table_bounds.2.1.2
  have h2 : (18:ℝ) * log 2 < 7 * log 6 := by
    have := log_lt_log (by norm_num : (0:ℝ) < 2 ^ 18) (by norm_num : (2:ℝ) ^ 18 < 6 ^ 7)
    rw [log_pow, log_pow] at this
    push_cast at this; exact this
  have h3 : (18 / 7 : ℝ) < logb 2 6 := by
    rw [logb, lt_div_iff₀ (log_pos one_lt_two)]; linarith
  norm_num at h
  linarith

run_cmd do
  for result in #[``channel_law, ``capacity_limit, ``existence, ``poisson_copy,
      ``finite_block_enclosure, ``enclosure_width, ``horizon_reduction, ``random_landmark,
      ``run_converse, ``run_weights, ``repetition_lower, ``large_alphabet, ``expansion_explicit,
      ``expansion_nats, ``expansion_bits, ``table_bounds, ``uniform_bounds, ``below_erasure] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QaryDeletionLargeAlphabet
end
