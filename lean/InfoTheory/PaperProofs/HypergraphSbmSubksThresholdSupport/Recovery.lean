import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.DivergenceRate
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Overlap
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.Compact

/-! A linear relative entropy to the null hypergraph implies weak recovery by a posterior draw. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- A draw from the posterior law of the labels (uniform where the posterior is undefined). -/
noncomputable def posteriorDraw (n q d : ℕ) (hq : 0 < q) (x y : ℝ) : Estimator n q := by
  classical
  exact
  { law := fun G τ => if (∀ σ, 0 ≤ jointLaw d x y G σ) ∧ 0 < graphLaw q d x y G then
      jointLaw d x y G τ / graphLaw q d x y G else 1 / (q : ℝ) ^ n
    nonneg := fun G τ => by
      split_ifs with h
      · exact div_nonneg (h.1 τ) h.2.le
      · positivity
    sum_one := fun G => by
      split_ifs with h
      · rw [← Finset.sum_div]; exact div_self h.2.ne'
      · have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        simp [this] }

/-- Match count of `τ` and a relabeling of `σ`. -/
def matchCount (τ σ : Fin n → Fin q) (π : Equiv.Perm (Fin q)) : ℕ :=
  (univ.filter fun v => τ v = π (σ v)).card

theorem matchCount_le_overlap (τ σ : Fin n → Fin q) (π : Equiv.Perm (Fin q)) :
    (matchCount τ σ π : ℝ) / n ≤ overlap τ σ :=
  Finset.le_sup' (fun π : Equiv.Perm (Fin q) =>
    ((univ.filter fun v => τ v = π (σ v)).card : ℝ) / n) (mem_univ π)

/-- The overlap is always at least `1 / q`. -/
theorem overlap_ge (hq : 0 < q) (hn : 0 < n) (τ σ : Fin n → Fin q) : 1 / (q : ℝ) ≤ overlap τ σ := by
  have : NeZero q := ⟨hq.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ∑ k : Fin q, matchCount τ σ (Equiv.addRight k) = n := by
    unfold matchCount
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ v : Fin n, ∑ k : Fin q, (if τ v = Equiv.addRight k (σ v) then 1 else 0) = 1 := by
      intro v
      rw [Finset.sum_eq_single_of_mem (τ v - σ v) (mem_univ _)]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        apply hk
        rw [h]; simp
    rw [Finset.sum_congr rfl fun v _ => this v]; simp
  have h2 : ∑ k : Fin q, (matchCount τ σ (Equiv.addRight k) : ℝ) / n ≤
      ∑ _k : Fin q, overlap τ σ := Finset.sum_le_sum fun k _ => matchCount_le_overlap _ _ _
  rw [← Finset.sum_div, ← Nat.cast_sum, h1, div_self hn'.ne', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  rw [div_le_iff₀ hq']; linarith

/-- Near-flat matching sums force a near-uniform joint table. -/
theorem table_compactness (hq : 2 ≤ q) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ M : Fin q → Fin q → ℝ, (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) →
      (∀ i, |∑ j, M i j - 1 / (q : ℝ)| ≤ η) → (∀ j, |∑ i, M i j - 1 / (q : ℝ)| ≤ η) →
      (∀ π : Equiv.Perm (Fin q), ∑ i, M i (π i) ≤ 1 / (q : ℝ) + η) →
      ∑ i, ∑ j, M i j ^ d ≤ monoFrac q d ^ 2 + ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let f (M : Fin q → Fin q → ℝ) : ℝ := ∑ i, ∑ j, M i j ^ d
  let g (M : Fin q → Fin q → ℝ) : ℝ := ∑ i, |∑ j, M i j - 1 / (q : ℝ)| +
    ∑ j, |∑ i, M i j - 1 / (q : ℝ)| +
      ∑ π : Equiv.Perm (Fin q), max 0 (∑ i, M i (π i) - 1 / (q : ℝ))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  let K : Set (Fin q → Fin q → ℝ) :=
    (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 1) ∩ {M | monoFrac q d ^ 2 + ε ≤ f M}
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_le continuous_const hf)
  have hg0 (M) : 0 ≤ g M := by unfold g; positivity
  by_cases hne : K.Nonempty
  · obtain ⟨M₀, hM₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
    have hpos : 0 < g M₀ := by
      refine lt_of_le_of_ne (hg0 _) fun h => ?_
      have h1 : 0 ≤ ∑ i, |∑ j, M₀ i j - 1 / (q : ℝ)| := by positivity
      have h2 : 0 ≤ ∑ j, |∑ i, M₀ i j - 1 / (q : ℝ)| := by positivity
      have h3 : 0 ≤ ∑ π : Equiv.Perm (Fin q), max 0 (∑ i, M₀ i (π i) - 1 / (q : ℝ)) := by positivity
      have e1 : ∑ i, |∑ j, M₀ i j - 1 / (q : ℝ)| = 0 := by simp only [g] at h; linarith
      have e2 : ∑ j, |∑ i, M₀ i j - 1 / (q : ℝ)| = 0 := by simp only [g] at h; linarith
      have e3 : ∑ π : Equiv.Perm (Fin q), max 0 (∑ i, M₀ i (π i) - 1 / (q : ℝ)) = 0 := by
        simp only [g] at h; linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at e1 e2
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_left _ _] at e3
      have hu := matrix_eq_uniform_of_perm_sum_le q hq M₀
        (fun i => sub_eq_zero.mp (abs_eq_zero.mp (e1 i (mem_univ _))))
        (fun j => sub_eq_zero.mp (abs_eq_zero.mp (e2 j (mem_univ _))))
        (fun π => sub_nonpos.mp ((le_max_right 0 _).trans (e3 π (mem_univ _)).le))
      have hfM : f M₀ = monoFrac q d ^ 2 := by
        simp only [f, hu]
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        have e4 : ((1 : ℝ) / (q : ℝ) ^ 2) ^ (k + 1) = 1 / ((q : ℝ) ^ 2 * ((q : ℝ) ^ k) ^ 2) := by
          rw [div_pow, one_pow]; congr 1; ring
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, monoFrac,
          Nat.add_sub_cancel, e4]
        field_simp
      have : monoFrac q d ^ 2 + ε ≤ f M₀ := hM₀.2
      linarith
    let D : ℝ := q + q + Fintype.card (Equiv.Perm (Fin q)) + 1
    have hD : 0 < D := by positivity
    refine ⟨g M₀ / D, by positivity, fun M hM hrow hcol hperm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hMK : M ∈ K := ⟨fun i _ j _ => ⟨(hM i j).1, (hM i j).2⟩, hlt.le⟩
    have h1 := hmin hMK
    set η := g M₀ / D
    have hη : 0 < η := by positivity
    have hle : g M ≤ (q + q + Fintype.card (Equiv.Perm (Fin q))) * η := by
      have a1 : ∑ i, |∑ j, M i j - 1 / (q : ℝ)| ≤ q * η := by
        calc _ ≤ ∑ _i : Fin q, η := Finset.sum_le_sum fun i _ => hrow i
          _ = _ := by simp
      have a2 : ∑ j, |∑ i, M i j - 1 / (q : ℝ)| ≤ q * η := by
        calc _ ≤ ∑ _i : Fin q, η := Finset.sum_le_sum fun i _ => hcol i
          _ = _ := by simp
      have a3 : ∑ π : Equiv.Perm (Fin q), max 0 (∑ i, M i (π i) - 1 / (q : ℝ)) ≤
          Fintype.card (Equiv.Perm (Fin q)) * η := by
        calc _ ≤ ∑ _π : Equiv.Perm (Fin q), η := Finset.sum_le_sum fun π _ =>
              max_le hη.le (by linarith [hperm π])
          _ = _ := by simp
      simp only [g]; linarith
    have h2 : g M₀ = D * η := by simp only [η]; field_simp
    have h3 : g M₀ ≤ g M := h1
    simp only [D] at h2
    linarith
  · refine ⟨1, one_pos, fun M hM _ _ _ => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hne ⟨M, fun i _ j _ => ⟨(hM i j).1, (hM i j).2⟩, hlt.le⟩

theorem choose_div_le {m n : ℕ} (h : m ≤ n) (d : ℕ) (hn : d ≤ n) (hn0 : 0 < n) :
    (m.choose d : ℝ) / n.choose d ≤ ((m : ℝ) / n) ^ d := by
  have key : m.descFactorial d * n ^ d ≤ n.descFactorial d * m ^ d := by
    clear hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : (m - d) * n ≤ (n - d) * m := by
        rcases le_total m d with hmd | hmd
        · rw [Nat.sub_eq_zero_of_le hmd]; simp
        · zify [hmd, hmd.trans h]
          have : (m : ℤ) ≤ n := by exact_mod_cast h
          nlinarith [Int.natCast_nonneg d]
      calc _ = (m.descFactorial d * n ^ d) * ((m - d) * n) := by ring
        _ ≤ (n.descFactorial d * m ^ d) * ((n - d) * m) := Nat.mul_le_mul ih h1
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at key
  have key' := Nat.le_of_mul_le_mul_left key (Nat.factorial_pos d)
  have hc : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_pow, div_le_div_iff₀ hc (by positivity)]
  exact_mod_cast (key'.trans_eq (mul_comm _ _))

/-- The pair of two labelings, as a labeling with `q * q` colors. -/
def pairLabel (σ τ : Fin n → Fin q) : Fin n → Fin (q * q) := fun v => finProdFinEquiv (σ v, τ v)

/-- Joint table of two labelings. -/
def jointCount (σ τ : Fin n → Fin q) (i j : Fin q) : ℕ :=
  (univ.filter fun v => σ v = i ∧ τ v = j).card

theorem mono_pair_card (hd : 1 ≤ d) (σ τ : Fin n → Fin q) :
    (((slots n d).filter fun e => Monochromatic σ e ∧ Monochromatic τ e).card : ℝ) =
      ∑ i, ∑ j, ((jointCount σ τ i j).choose d : ℝ) := by
  have h1 := mono_slots_card hd (pairLabel σ τ)
  have h2 : (slots n d).filter (fun e => Monochromatic (pairLabel σ τ) e) =
      (slots n d).filter fun e => Monochromatic σ e ∧ Monochromatic τ e := by
    refine Finset.filter_congr fun e _ => ?_
    unfold Monochromatic pairLabel
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    exact ⟨fun h => ⟨fun u hu v hv => (h u hu v hv).1, fun u hu v hv => (h u hu v hv).2⟩,
      fun h u hu v hv => ⟨h.1 u hu v hv, h.2 u hu v hv⟩⟩
  unfold monoCount at h1
  rw [h2] at h1
  rw [h1, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  unfold colorCount jointCount
  congr 1
  ext v
  simp only [pairLabel, Finset.mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]

theorem jointCount_row (σ τ : Fin n → Fin q) (i : Fin q) :
    ∑ j, jointCount σ τ i j = classSize σ i := by
  unfold jointCount classSize
  rw [Finset.card_eq_sum_card_fiberwise (f := τ) (t := univ) (fun _ _ => by simp)]
  simp only [Finset.filter_filter]

theorem jointCount_col (σ τ : Fin n → Fin q) (j : Fin q) :
    ∑ i, jointCount σ τ i j = classSize τ j := by
  unfold jointCount classSize
  rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := univ) (fun _ _ => by simp)]
  simp only [Finset.filter_filter, and_comm]

theorem jointCount_perm (σ τ : Fin n → Fin q) (π : Equiv.Perm (Fin q)) :
    ∑ i, jointCount σ τ i (π i) = matchCount τ σ π := by
  unfold jointCount matchCount
  rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := univ) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2], h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [h1, h2]⟩

/-- Centred pair statistic of two labelings. -/
noncomputable def pairStat (d : ℕ) (σ τ : Fin n → Fin q) : ℝ :=
  ∑ e ∈ slots n d, ((if Monochromatic σ e then (1 : ℝ) else 0) - monoFrac q d) *
    ((if Monochromatic τ e then (1 : ℝ) else 0) - monoFrac q d)

/-- The pair statistic is controlled by the overlap, uniformly over balanced labelings. -/
theorem pairStat_le (hq : 2 ≤ q) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ σ τ : Fin n → Fin q, Balanced σ → Balanced τ →
      pairStat d σ τ ≤ n.choose d * (3 * ε + (overlap τ σ - 1 / q) / η) := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨η, hη, hcomp⟩ := table_compactness (q := q) hq hd hε
  refine ⟨η, hη, ?_⟩
  filter_upwards [monoFrac_uniform (q := q) hq0 hd hε,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hη, eventually_ge_atTop d,
    eventually_gt_atTop 0] with n h1 h2 hnd hn σ τ hσ hτ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hnd
  obtain ⟨hp0, hp1⟩ := monoFrac_mem hq0 d
  set p := monoFrac q d
  let m (ρ : Fin n → Fin q) : ℝ := ∑ r, ((classSize ρ r).choose d : ℝ)
  have hm (ρ : Fin n → Fin q) :
      ∑ e ∈ slots n d, (if Monochromatic ρ e then (1 : ℝ) else 0) = m ρ := by
    have := mono_slots_card hd ρ
    unfold monoCount at this
    rw [Finset.sum_boole, this]; push_cast; rfl
  have hs : pairStat d σ τ = ∑ i, ∑ j, ((jointCount σ τ i j).choose d : ℝ) - p * m σ - p * m τ +
      p ^ 2 * n.choose d := by
    have hc : (slots n d).card = n.choose d := by simp [slots, Finset.card_powersetCard]
    rw [← mono_pair_card hd, ← Finset.sum_boole, ← hm σ, ← hm τ, ← hc]
    unfold pairStat
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      mul_comm (p ^ 2), ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases a : Monochromatic σ e <;> by_cases b : Monochromatic τ e <;> simp [a, b, p] <;> ring
  have hmlow (ρ : Fin n → Fin q) (hρ : Balanced ρ) : (p - ε) * n.choose d ≤ m ρ := by
    have := (abs_le.mp (h1 ρ hρ)).1
    rw [← le_div_iff₀ hC]; linarith
  have hov := overlap_ge hq0 hn τ σ
  let M (i j : Fin q) : ℝ := (jointCount σ τ i j : ℝ) / n
  have hjn (i j : Fin q) : jointCount σ τ i j ≤ n := by
    unfold jointCount; exact (Finset.card_le_univ _).trans_eq (by simp)
  have hM01 (i j) : 0 ≤ M i j ∧ M i j ≤ 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hjn i j)⟩
  have hpow : ∑ i, ∑ j, ((jointCount σ τ i j).choose d : ℝ) ≤
      (∑ i, ∑ j, M i j ^ d) * n.choose d := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← div_le_iff₀ hC]
    exact choose_div_le (hjn i j) d hnd hn
  have hrow (i) : ∑ j, M i j = (classSize σ i : ℝ) / n := by
    simp only [M]; rw [← Finset.sum_div, ← jointCount_row σ τ i]; push_cast; rfl
  have hcol (j) : ∑ i, M i j = (classSize τ j : ℝ) / n := by
    simp only [M]; rw [← Finset.sum_div, ← jointCount_col σ τ j]; push_cast; rfl
  have hcl (ρ : Fin n → Fin q) (hρ : Balanced ρ) (r) : |(classSize ρ r : ℝ) / n - 1 / q| ≤ η := by
    refine le_trans ?_ h2.le
    have : (classSize ρ r : ℝ) / n - 1 / q = ((q : ℝ) * classSize ρ r - n) / (q * n) := by
      field_simp
    rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * n),
      div_le_div_iff₀ (by positivity) hn']
    have := mul_le_mul_of_nonneg_right (balanced_classSize hρ r) hn'.le
    linarith
  have hS : ∑ i, ∑ j, M i j ^ d ≤ p ^ 2 + ε + (overlap τ σ - 1 / q) / η := by
    by_cases hc : overlap τ σ ≤ 1 / q + η
    · have h3 := hcomp M hM01 (fun i => by rw [hrow]; exact hcl σ hσ i)
        (fun j => by rw [hcol]; exact hcl τ hτ j) (fun π => by
          refine le_trans (le_of_eq ?_) ((matchCount_le_overlap τ σ π).trans hc)
          simp only [M]; rw [← Finset.sum_div, ← jointCount_perm σ τ π]; push_cast; rfl)
      have : 0 ≤ (overlap τ σ - 1 / q) / η := div_nonneg (by linarith) hη.le
      linarith
    · push Not at hc
      have h3 : ∑ i, ∑ j, M i j ^ d ≤ 1 := by
        calc _ ≤ ∑ i, ∑ j, M i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              pow_le_of_le_one (hM01 i j).1 (hM01 i j).2 (by omega)
          _ = 1 := by
            simp only [hrow]
            rw [← Finset.sum_div, ← Nat.cast_sum, sum_classSize, div_self hn'.ne']
      have h4 : 1 ≤ (overlap τ σ - 1 / q) / η := by rw [one_le_div hη]; linarith
      nlinarith [sq_nonneg p]
  have h5 := mul_le_mul_of_nonneg_right hS hC.le
  have h6 := mul_le_mul_of_nonneg_left (hmlow σ hσ) hp0.le
  have h7 := mul_le_mul_of_nonneg_left (hmlow τ hτ) hp0.le
  have h8 : p * ε * n.choose d ≤ 1 * ε * n.choose d := by gcongr
  rw [hs]
  nlinarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
