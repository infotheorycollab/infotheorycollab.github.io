import InfoTheory.Known.Coding
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

open Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Distinct retained words whose mapped words are too close, including collisions. -/
noncomputable def badPairs {X A : Type*} [DecidableEq X] [DecidableEq A]
    {n : ℕ} (C : Finset X) (imageWord : X → Fin n → A) (d : ℕ) : Finset (X × X) :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ InfoTheory.hammingDistVec (imageWord p.1) (imageWord p.2) < d

private theorem weightedCountSum {Ω X : Type*} [Fintype Ω]
    (T : Finset X) (μ : Ω → ℝ) (retained : Ω → X → Prop)
    [∀ ω, DecidablePred (retained ω)] :
    (∑ ω, μ ω * ((T.filter (retained ω)).card : ℝ)) =
      ∑ x ∈ T, ∑ ω, if retained ω x then μ ω else 0 := by
  have hcard (ω : Ω) : ((T.filter (retained ω)).card : ℝ) =
      ∑ x ∈ T, if retained ω x then 1 else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    split_ifs <;> norm_num
  simp_rw [hcard, mul_sum, mul_ite, mul_one, mul_zero]
  exact sum_comm

/-- The expectation of the retained size and the bad-pair ratio in Lemma 2
follow by summing the single and pair inclusion probabilities on the type. -/
theorem typeRestricted_pairRatio {Ω X A : Type*} [Fintype Ω] [DecidableEq X]
    [DecidableEq A] {n : ℕ} (T : Finset X) (hT : T.Nonempty) (μ : Ω → ℝ)
    (C : Ω → Finset X) (mapWord : X → Fin n → A) (d : ℕ) (w : X × X → ℝ)
    {π F : ℝ} (hπ : 0 < π)
    (hsingle : ∀ x ∈ T, (∑ ω, if x ∈ C ω then μ ω else 0) = π)
    (hpair : ∀ p ∈ badPairs T mapWord d, (∑ ω, if p.1 ∈ C ω ∧ p.2 ∈ C ω then μ ω else 0)
      ≤ π * F * w p) :
    let R (ω : Ω) := T.filter (fun x => x ∈ C ω)
    let ESize := ∑ ω, μ ω * ((R ω).card : ℝ)
    let EBad := ∑ ω, μ ω * ((badPairs (R ω) mapWord d).card : ℝ)
    ESize = (T.card : ℝ) * π ∧
      EBad / ESize ≤ (F / T.card) * ∑ p ∈ badPairs T mapWord d, w p := by
  dsimp only
  have hsize : (∑ ω, μ ω * ((T.filter (fun x => x ∈ C ω)).card : ℝ)) = (T.card : ℝ) * π := by
    rw [weightedCountSum]
    trans ∑ _x ∈ T, π
    · exact sum_congr rfl hsingle
    · rw [sum_const, nsmul_eq_mul]
  have hbad (ω : Ω) : badPairs (T.filter (fun x => x ∈ C ω)) mapWord d =
      (badPairs T mapWord d).filter (fun p => p.1 ∈ C ω ∧ p.2 ∈ C ω) := by
    ext p
    simp only [badPairs, mem_filter, mem_product]
    tauto
  have hbadBound :
      (∑ ω, μ ω * ((badPairs (T.filter (fun x => x ∈ C ω)) mapWord d).card : ℝ)) ≤
        (π * F) * ∑ p ∈ badPairs T mapWord d, w p := by
    simp_rw [hbad]
    rw [weightedCountSum, mul_sum]
    exact sum_le_sum hpair
  refine ⟨hsize, ?_⟩
  rw [hsize]
  have ht : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  apply (div_le_iff₀ (mul_pos ht hπ)).mpr
  convert hbadBound using 1
  field_simp [ht.ne']
  <;> ring

/-- Removing the first endpoint of each bad ordered pair produces a code with
the required distance. For positive distance, mapping it cannot lose words. -/
theorem expurgatedImage {X A : Type*} [DecidableEq X] [DecidableEq A] {n : ℕ}
    (C : Finset X) (imageWord : X → Fin n → A) {d : ℕ} (hd : 0 < d) :
    ∃ C' : Finset (Fin n → A), C' ⊆ C.image imageWord ∧
      (C.card : ℝ) - (badPairs C imageWord d).card ≤ C'.card ∧
      ∀ x ∈ C', ∀ y ∈ C', x ≠ y → d ≤ InfoTheory.hammingDistVec x y := by
  classical
  let B := badPairs C imageWord d
  let removed := B.image Prod.fst
  let good := C \ removed
  have hremoved : removed ⊆ C := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hdist (x) (hx : x ∈ good) (y) (hy : y ∈ good) (hxy : x ≠ y) :
      d ≤ InfoTheory.hammingDistVec (imageWord x) (imageWord y) := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hy).1⟩, hxy, h⟩,
        rfl⟩)
  have hinj : Set.InjOn imageWord (↑good : Set X) := by
    intro x hx y hy he
    by_contra! hxy
    have hh := hdist x hx y hy hxy
    rw [he] at hh
    have hzero : InfoTheory.hammingDistVec (imageWord y) (imageWord y) = 0 := by
      simp [InfoTheory.hammingDistVec]
    omega
  refine ⟨good.image imageWord, Finset.image_subset_image Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    change (C.card : ℝ) - B.card ≤ (good.card : ℝ)
    have hcard : (good.card : ℝ) = C.card - removed.card := by
      change ((C \ removed).card : ℝ) = _
      rw [Finset.card_sdiff_of_subset hremoved, Nat.cast_sub (Finset.card_mono hremoved)]
    have hbad : (removed.card : ℝ) ≤ B.card := by
      exact_mod_cast (Finset.card_image_le : (B.image Prod.fst).card ≤ B.card)
    linarith
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hdist u hu v hv (fun h => hxy (congrArg imageWord h))

/-- The ensemble-averaging and deletion step of Lemma 2. -/
theorem expurgatedEnsemble {Ω X A : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq X] [DecidableEq A] {n : ℕ}
    (C : Ω → Finset X) (imageWord : X → Fin n → A) {d : ℕ} (hd : 0 < d)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) (R : ℝ)
    (hbudget : R ≤ ∑ ω, p ω * ((C ω).card - (badPairs (C ω) imageWord d).card)) :
    ∃ ω : Ω, ∃ C' : Finset (Fin n → A), C' ⊆ (C ω).image imageWord ∧ R ≤ C'.card ∧
      ∀ x ∈ C', ∀ y ∈ C', x ≠ y → d ≤ InfoTheory.hammingDistVec x y := by
  classical
  let score (ω : Ω) : ℝ := (C ω).card - (badPairs (C ω) imageWord d).card
  change R ≤ ∑ ω, p ω * score ω at hbudget
  obtain ⟨ω, _, hω⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hscore : R ≤ score ω := by
    calc
      R ≤ ∑ z, p z * score z := hbudget
      _ ≤ ∑ z, p z * score ω :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hω z hz) (hp z)
      _ = score ω := by rw [← sum_mul, hprob, one_mul]
  obtain ⟨C', hsub, hsize, hdist⟩ := expurgatedImage (C ω) imageWord hd
  exact ⟨ω, C', hsub, hscore.trans hsize, hdist⟩

private theorem logCodeSize_pos {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    (0 : ℝ) < InfoTheory.maxCodeSize q n d := by
  exact_mod_cast (show 0 < InfoTheory.maxCodeSize q n d from
    lt_of_lt_of_le Nat.zero_lt_one (InfoTheory.Known.one_le_maxCodeSize (q := q) (by omega) n d))

private theorem codeRate_le_one {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (d : ℕ) :
    (Real.log (InfoTheory.maxCodeSize q n d : ℝ) / Real.log q) / n ≤ 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hA : (InfoTheory.maxCodeSize q n d : ℝ) ≤ (q : ℝ) ^ n := by
    exact_mod_cast InfoTheory.Known.maxCodeSize_le_pow q n d
  have hlog := Real.log_le_log (logCodeSize_pos hq n d) hA
  rw [Real.log_pow] at hlog
  rw [div_le_one (Nat.cast_pos.mpr hn), div_le_iff₀ (Real.log_pos hq')]
  exact hlog

/-- The exact floor-distance asymptotic rate in the manuscript. -/
noncomputable def floorCodeRate (q : ℕ) (δ : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ N : ℕ, ∀ n ≥ N,
    (Real.log (InfoTheory.maxCodeSize q n (Nat.floor (δ * (n : ℝ))) : ℝ) /
      Real.log q) / n ≤ r }

theorem asymptoticCodeRate_le_floorCodeRate {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    InfoTheory.asymptoticCodeRate q δ ≤ floorCodeRate q δ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  unfold floorCodeRate
  apply le_csInf
  · exact ⟨1, 1, fun n hn => codeRate_le_one hq (by omega) _⟩
  · rintro r ⟨N, hN⟩
    unfold InfoTheory.asymptoticCodeRate
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro s ⟨K, hK⟩
      have hs := hK (max K 1) (le_max_left _ _)
      refine le_trans ?_ hs
      have hA : (1 : ℝ) ≤ InfoTheory.maxCodeSize q (max K 1)
          (Nat.ceil (δ * ((max K 1 : ℕ) : ℝ))) := by
        exact_mod_cast InfoTheory.Known.one_le_maxCodeSize (q := q) (by omega)
          (max K 1) (Nat.ceil (δ * ((max K 1 : ℕ) : ℝ)))
      exact div_nonneg (div_nonneg (Real.log_nonneg hA) (Real.log_pos hq').le) (Nat.cast_nonneg _)
    · refine ⟨N, fun n hn => le_trans ?_ (hN n hn)⟩
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply div_le_div_of_nonneg_right _ (Real.log_pos hq').le
      apply Real.log_le_log (logCodeSize_pos hq n _)
      exact_mod_cast InfoTheory.Known.maxCodeSize_antitone (q := q) (n := n)
        (Nat.floor_le_ceil (δ * (n : ℝ)))

noncomputable def qaryGvRate (q : ℕ) (δ : ℝ) : ℝ := 1 - Real.qaryEntropy q δ / Real.log q

/-- The paper's smallest nonbinary alphabet threshold. -/
noncomputable def gvAlphabetThreshold : ℕ :=
  sInf { q : ℕ | 3 ≤ q ∧ ∃ δ ∈ Set.Ioo 0 (1 - 1 / (q : ℝ)),
    qaryGvRate q δ < floorCodeRate q δ }

/-- Corollary 1 follows from the strict gain at any interior distance
for alphabet size 41. -/
theorem gvAlphabetThreshold_le_of_41 {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 - 1 / (41 : ℝ)))
    (hgain : qaryGvRate 41 δ < floorCodeRate 41 δ) : gvAlphabetThreshold ≤ 41 :=
  Nat.sInf_le (show 41 ∈ { q : ℕ | 3 ≤ q ∧ ∃ d ∈ Set.Ioo 0 (1 - 1 / (q : ℝ)),
    qaryGvRate q d < floorCodeRate q d } from ⟨by norm_num, δ, by simpa using hδ, hgain⟩)

/-- Cofinal code families with a log-cardinality exponent give an asymptotic
rate bound at the ceiling distance, and therefore at the paper's floor distance. -/
theorem asymptoticRate_of_cofinalExpurgation {q : ℕ} (hq : 2 ≤ q) {δ R : ℝ}
    (hfamily : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ max N 1,
      ∃ C : Finset (Fin n → Fin q), InfoTheory.IsCode q n (Nat.ceil (δ * (n : ℝ))) C ∧
        Real.exp ((R - ε) * (n : ℝ) * Real.log q) ≤ (C.card : ℝ)) :
    R ≤ InfoTheory.asymptoticCodeRate q δ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hL := Real.log_pos hq'
  unfold InfoTheory.asymptoticCodeRate
  apply le_csInf
  · exact ⟨1, 1, fun n hn => codeRate_le_one hq (by omega) _⟩
  · rintro r ⟨N, hN⟩
    by_contra! hr
    let ε := (R - r) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hr)
    obtain ⟨n, hn, C, hC, hsize⟩ := hfamily ε hε N
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hcard : (C.card : ℝ) ≤ InfoTheory.maxCodeSize q n (Nat.ceil (δ * (n : ℝ))) := by
      exact_mod_cast InfoTheory.Known.isCode_card_le_maxCodeSize hC
    have hlog := Real.log_le_log (Real.exp_pos _) (hsize.trans hcard)
    rw [Real.log_exp] at hlog
    have hrate := hN n ((le_max_left _ _).trans hn)
    rw [div_le_iff₀ hn₀, div_le_iff₀ hL] at hrate
    have hstrict : r * (n : ℝ) * Real.log q < (R - ε) * (n : ℝ) * Real.log q := by
      apply mul_lt_mul_of_pos_right _ hL
      apply mul_lt_mul_of_pos_right _ hn₀
      dsimp [ε]
      linarith
    exact (not_lt_of_ge (hlog.trans hrate)) hstrict

/-- The final averaging and expurgation imply the asymptotic rate once the
expected retained count has the stated exponent and the bad-pair count is
eventually at most half that expectation. -/
theorem rateFromExpectedCounts {q : ℕ} (hq : 2 ≤ q) {δ R : ℝ} (hδ : 0 < δ)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (Ω X : ℕ → Type*) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    [∀ k, DecidableEq (X k)]
    (codes : (k : ℕ) → Ω k → Finset (X k))
    (imageWord : (k : ℕ) → X k → Fin (n k) → Fin q)
    (p : (k : ℕ) → Ω k → ℝ) (hp : ∀ k ω, 0 ≤ p k ω)
    (hprob : ∀ k, ∑ ω, p k ω = 1) :
    let size (k : ℕ) := ∑ ω, p k ω * ((codes k ω).card : ℝ)
    let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
    let bad (k : ℕ) := ∑ ω, p k ω * ((badPairs (codes k ω) (imageWord k) (d k)).card : ℝ)
    (∀ᶠ k in atTop, 0 < size k) →
    (∀ᶠ k in atTop, bad k ≤ size k / 2) →
    Tendsto (fun k => Real.log (size k) / ((n k : ℝ) * Real.log q)) atTop (𝓝 R) →
    R ≤ InfoTheory.asymptoticCodeRate q δ := by
  dsimp only
  intro hsize hbad hrate
  let size (k : ℕ) := ∑ ω, p k ω * ((codes k ω).card : ℝ)
  let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
  let bad (k : ℕ) := ∑ ω, p k ω * ((badPairs (codes k ω) (imageWord k) (d k)).card : ℝ)
  change (∀ᶠ k in atTop, 0 < size k) at hsize
  change (∀ᶠ k in atTop, bad k ≤ size k / 2) at hbad
  change Tendsto (fun k => Real.log (size k) / ((n k : ℝ) * Real.log q)) atTop (𝓝 R) at hrate
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hL := Real.log_pos hq'
  have hn' : Tendsto (fun k => (n k : ℝ) * Real.log q) atTop atTop :=
    Tendsto.atTop_mul_const hL (tendsto_natCast_atTop_atTop.comp hn)
  have hhalf : Tendsto (fun k => Real.log (size k / 2) / ((n k : ℝ) * Real.log q)) atTop (𝓝 R) := by
    have he : Tendsto (fun k => Real.log 2 / ((n k : ℝ) * Real.log q)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn'
    rw [← sub_zero R]
    apply (hrate.sub he).congr'
    filter_upwards [hsize] with k hk
    rw [Real.log_div hk.ne' (by norm_num), sub_div]
  apply asymptoticRate_of_cofinalExpurgation hq
  intro ε hε N
  obtain ⟨k, hk, hsz, hbd, hlow⟩ :=
    ((hn.eventually (eventually_ge_atTop (max N 1))).and
      (hsize.and (hbad.and (hhalf.eventually_const_lt (sub_lt_self R hε))))).exists
  have hnk : (0 : ℝ) < n k := by exact_mod_cast (show 0 < n k by omega)
  have hdp : 0 < d k := Nat.ceil_pos.mpr (mul_pos hδ hnk)
  have hge : size k / 2 ≤
      ∑ ω, p k ω * ((codes k ω).card - (badPairs (codes k ω) (imageWord k) (d k)).card) := by
    simp_rw [mul_sub, sum_sub_distrib]
    change size k / 2 ≤ size k - bad k
    linarith
  obtain ⟨ω, C, _, hC, hdist⟩ := expurgatedEnsemble (codes k) (imageWord k) hdp (p k)
    (hp k) (hprob k) (size k / 2) hge
  have hnorm : R - ε < Real.log (size k / 2) / ((n k : ℝ) * Real.log q) := hlow
  have hex : Real.exp ((R - ε) * (n k : ℝ) * Real.log q) < size k / 2 := by
    have hx := (lt_div_iff₀ (mul_pos hnk hL)).mp hnorm
    rw [← mul_assoc] at hx
    exact (Real.exp_lt_exp.mpr hx).trans_eq (Real.exp_log (half_pos hsz))
  exact ⟨n k, hk, C, hdist, hex.le.trans hC⟩

/-- A strictly negative limiting exponent gives the factor-of-two estimate
used to expurgate the ensemble in Lemma 2. -/
theorem eventually_bad_le_half_of_exponent {n size bad err : ℕ → ℝ} {c : ℝ}
    (hc : c < 0) (hn : Tendsto n atTop atTop) (he : Tendsto err atTop (𝓝 0))
    (hs : ∀ᶠ k in atTop, 0 ≤ size k)
    (hb : ∀ᶠ k in atTop, bad k ≤ size k * Real.exp (n k * (c + err k))) :
    ∀ᶠ k in atTop, bad k ≤ size k / 2 := by
  have hc₂ : 0 < -(c / 2) := by linarith
  have hn' := hn.eventually (eventually_ge_atTop (Real.log 2 / (-(c / 2))))
  have hn₀ := hn.eventually (eventually_ge_atTop (0 : ℝ))
  have he' := he.eventually_lt_const hc₂
  filter_upwards [hn', hn₀, he', hs, hb] with k hk hk₀ hek hsk hbk
  have hnk := (div_le_iff₀ hc₂).mp hk
  have hmul : n k * (c + err k) ≤ n k * (c / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hk₀
  have hexp : Real.exp (n k * (c + err k)) ≤ 1 / 2 := by
    have hlog : n k * (c + err k) ≤ -Real.log 2 := by linarith
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  exact hbk.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hexp hsk)

/-- The coding implication of a negative bad-pair exponent combined with
the expected retained-size exponent. -/
theorem floorRateFromNegativeExponent {q : ℕ} (hq : 2 ≤ q) {δ R c : ℝ} (hδ : 0 < δ)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (Ω X : ℕ → Type*) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    [∀ k, DecidableEq (X k)]
    (codes : (k : ℕ) → Ω k → Finset (X k))
    (imageWord : (k : ℕ) → X k → Fin (n k) → Fin q)
    (p : (k : ℕ) → Ω k → ℝ) (hp : ∀ k ω, 0 ≤ p k ω) (hprob : ∀ k, ∑ ω, p k ω = 1)
    (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0)) (hc : c < 0) :
    let size (k : ℕ) := ∑ ω, p k ω * ((codes k ω).card : ℝ)
    let bad (k : ℕ) := ∑ ω, p k ω * ((badPairs (codes k ω) (imageWord k)
      (Nat.ceil (δ * (n k : ℝ)))).card : ℝ)
    (∀ᶠ k in atTop, 0 < size k) →
    (∀ᶠ k in atTop, bad k / size k ≤ Real.exp ((n k : ℝ) * (c + err k))) →
    Tendsto (fun k => Real.log (size k) / ((n k : ℝ) * Real.log q)) atTop (𝓝 R) →
    R ≤ floorCodeRate q δ := by
  dsimp only
  intro hsize hratio hrate
  have he' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hhalf := eventually_bad_le_half_of_exponent hc he' he (hsize.mono fun _ hk => hk.le)
    (by
      filter_upwards [hsize, hratio] with k hp' hr
      simpa only [mul_comm] using (div_le_iff₀ hp').mp hr)
  exact (rateFromExpectedCounts hq hδ n hn Ω X codes imageWord p hp hprob hsize hhalf hrate).trans
    (asymptoticCodeRate_le_floorCodeRate hq δ)

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
