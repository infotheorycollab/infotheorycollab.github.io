import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.ComponentLaw
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Coupling

/-! Weak recovery is impossible at and below the percolation boundary of the signal hypergraph. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

theorem agreeMass_congr {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x : (ι → κ) → ℝ) {U : Finset ι} {y z : ι → κ} (h : ∀ i ∈ U, y i = z i) :
    agreeMass x U y = agreeMass x U z := by
  unfold agreeMass
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_univ, true_and]
  exact ⟨fun hw i hi => (hw i hi).trans (h i hi), fun hw i hi => (hw i hi).trans (h i hi).symm⟩

/-- Averaged mass bound after forgetting the label of a component. -/
theorem slice_pair_le (x : ℝ) {G : Hypergraph n} {ν : Fin q → ℕ}
    (hX : ∀ σ, 0 ≤ typeSlice d x 0 G ν σ) {U : Finset (Fin n)} {v w : Fin n}
    (hwU : w ∈ U) (hw : w ∉ component G v) :
    ∑ σ : Fin n → Fin q, typeSlice d x 0 G ν σ * (if σ v = σ w then 1 else 0) *
      (agreeMass (typeSlice d x 0 G ν) (U \ component G v) σ /
        agreeMass (typeSlice d x 0 G ν) U σ) ≤ ∑ τ : Fin n → Fin q, typeSlice d x 0 G ν τ := by
  set X := typeSlice (q := q) d x 0 G ν with hXdef
  set b := component G v with hb
  have hmono : ∀ σ, X σ ≠ 0 → ∀ i ∈ b, σ i = σ v := by
    intro σ hσ i hi
    have hJ : 0 < jointLaw d x 0 G σ := by
      have h1 := lt_of_le_of_ne (hX σ) (Ne.symm hσ)
      simp only [hXdef, typeSlice] at h1
      split_ifs at h1
      · exact h1
      · exact absurd h1 (lt_irrefl _)
    exact component_const (mono_of_jointLaw_pos hJ).2 hi
  have e1 : ∀ σ : Fin n → Fin q, X σ * (if σ v = σ w then 1 else 0) *
      (agreeMass X (U \ b) σ / agreeMass X U σ) =
      ∑ τ, X τ * (if (∀ i ∈ U \ b, τ i = σ i) ∧ σ v = σ w then X σ / agreeMass X U σ else 0) := by
    intro σ
    have h2 : agreeMass X (U \ b) σ = ∑ τ, if ∀ i ∈ U \ b, τ i = σ i then X τ else 0 := by
      rw [agreeMass, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> rfl
    rw [h2, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h3 : σ v = σ w <;> by_cases h4 : ∀ i ∈ U \ b, τ i = σ i
    · rw [if_pos h3, if_pos h4, if_pos ⟨h4, h3⟩]; ring
    · rw [if_pos h3, if_neg h4, if_neg (fun h : (∀ i ∈ U \ b, τ i = σ i) ∧ σ v = σ w => h4 h.1)]; ring
    · rw [if_neg h3, if_neg (fun h : (∀ i ∈ U \ b, τ i = σ i) ∧ σ v = σ w => h3 h.2)]; ring
    · rw [if_neg h3, if_neg (fun h : (∀ i ∈ U \ b, τ i = σ i) ∧ σ v = σ w => h3 h.2)]; ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_comm]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (hX τ) ?_
  set ρ := recolor τ b (τ w) with hρ
  have hA0 : 0 ≤ agreeMass X U ρ := Finset.sum_nonneg fun z _ => hX z
  have hAρ : agreeMass X U ρ = ∑ σ, if ∀ i ∈ U, σ i = ρ i then X σ else 0 := by
    rw [agreeMass, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> rfl
  calc _ ≤ ∑ σ, (if ∀ i ∈ U, σ i = ρ i then X σ else 0) / agreeMass X U ρ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        by_cases hσ0 : X σ = 0
        · rw [hσ0]; simp
        split_ifs with h1 h2 h2
        · rw [agreeMass_congr X h2]
        · refine absurd (fun i hi => ?_) h2
          have hwt : τ w = σ w := h1.1 w (Finset.mem_sdiff.mpr ⟨hwU, hw⟩)
          simp only [hρ, recolor]
          split_ifs with hib
          · rw [hmono σ hσ0 i hib, h1.2, hwt]
          · exact (h1.1 i (Finset.mem_sdiff.mpr ⟨hi, hib⟩)).symm
        · exact div_nonneg (hX σ) hA0
        · simp
    _ = agreeMass X U ρ / agreeMass X U ρ := by
        rw [← Finset.sum_div, ← hAρ]
    _ ≤ 1 := div_self_le_one _

/-- Posterior pair bound: vertices in different components, one of them small, agree with
conditional probability at most `1 / (q c^j)` up to the reservoir event. -/
theorem pair_mass_le (hq : 0 < q) (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {G : Hypergraph n} (hG : G ⊆ slots n d) {R : Finset (Fin n)} {v w : Fin n}
    (hv : v ∉ isolated R G) (hwR : w ∉ isolated R G) (hw : w ∉ component G v) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {j : ℕ} (hj : (component G v).card ≤ j) :
    ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
      (open Classical in if σ v = σ w ∧ ReservoirGood R c j σ G then (1 : ℝ) else 0) ≤
      ((q : ℝ) * c ^ j)⁻¹ * ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let T : Finset (Fin q → ℕ) := univ.image fun σ : Fin n → Fin q => colorCount σ
  have hsplit (f : (Fin n → Fin q) → ℝ) : ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ * f σ =
      ∑ ν ∈ T, ∑ σ : Fin n → Fin q, typeSlice d x 0 G ν σ * f σ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [typeSlice]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (mem_univ σ))]
  have hm := hsplit fun _ => 1
  simp only [mul_one] at hm
  rw [hsplit, hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  have hX := fun σ => typeSlice_nonneg (q := q) hx.le hx1.le le_rfl zero_le_one hG ν σ
  set U := univ \ isolated R G
  have hwU : w ∈ U := by simp [U, hwR]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slice_pair_le (d := d) x hX hwU hw)
    (by positivity : 0 ≤ ((q : ℝ) * c ^ j)⁻¹))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  set ratio := agreeMass (typeSlice d x 0 G ν) (U \ component G v) σ /
    agreeMass (typeSlice d x 0 G ν) U σ
  have hr0 : 0 ≤ ratio := div_nonneg (Finset.sum_nonneg fun z _ => hX z)
    (Finset.sum_nonneg fun z _ => hX z)
  by_cases h1 : σ v = σ w ∧ ReservoirGood R c j σ G
  · rw [if_pos h1, if_pos h1.1, mul_one]
    rcases (hX σ).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hν : colorCount σ = ν := by
      by_contra hne; simp [typeSlice, hne] at h0
    have hJ : 0 < jointLaw d x 0 G σ := by simpa [typeSlice, hν] using h0
    have h2 := component_ratio_ge hd hx hx1 hG hJ hv hc0.le hc1 hj h1.2
    rw [hν] at h2
    have h3 : (q : ℝ) * c ^ j ≤ ratio := by
      refine le_trans ?_ h2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0.le hc1 hj) hq'.le
    have h4 : 1 ≤ ((q : ℝ) * c ^ j)⁻¹ * ratio := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact h3
    calc _ = typeSlice d x 0 G ν σ * 1 := (mul_one _).symm
      _ ≤ typeSlice d x 0 G ν σ * (((q : ℝ) * c ^ j)⁻¹ * ratio) :=
          mul_le_mul_of_nonneg_left h4 (hX σ)
      _ = _ := by ring
  · rw [if_neg h1, mul_zero]
    refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hX σ) ?_) hr0)
    split_ifs <;> norm_num

/-- Total error allowed in the pair correlations. -/
noncomputable def pairError (q : ℕ) (R : Finset (Fin n)) (c : ℝ) (j : ℕ) (σ : Fin n → Fin q)
    (G : Hypergraph n) : ℝ := open Classical in
  (n : ℝ) ^ 2 * (((q : ℝ) * c ^ j)⁻¹ - 1 / q) +
    n * ((univ.filter fun v => j < (component G v).card).card : ℝ) + 2 * n * R.card + n * j +
    (n : ℝ) ^ 2 * if ReservoirGood R c j σ G then 0 else 1

theorem pair_excess (hq : 0 < q) (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {G : Hypergraph n} (hG : G ⊆ slots n d) (R : Finset (Fin n)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (j : ℕ) (g : Fin n → Fin n → ℝ)
    (hg0 : ∀ v w, 0 ≤ g v w) (hg1 : ∀ v w, g v w ≤ 1) :
    ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
      (∑ v, ∑ w, g v w * ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ))) ≤
      ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ * pairError q R c j σ G := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hJ := fun σ => jointLaw_nonneg (q := q) hx.le hx1.le le_rfl zero_le_one hG σ
  set m := ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun σ _ => hJ σ
  set B := ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
    (if ReservoirGood R c j σ G then (0 : ℝ) else 1) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun σ _ => mul_nonneg (hJ σ) (by split_ifs <;> norm_num)
  set e := ((q : ℝ) * c ^ j)⁻¹ - 1 / q with he
  have he0 : 0 ≤ e := by
    rw [he, sub_nonneg, one_div]
    exact inv_anti₀ (by positivity) (mul_le_of_le_one_right hq'.le (pow_le_one₀ hc0.le hc1))
  let E (v w : Fin n) : ℝ := (if j < (component G v).card then 1 else 0) +
    (if v ∈ R then 1 else 0) + (if w ∈ R then 1 else 0) +
      (if (component G v).card ≤ j ∧ w ∈ component G v then 1 else 0)
  have hE0 (v w) : 0 ≤ E v w := by
    simp only [E]
    have h (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by split_ifs <;> norm_num
    exact add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (h _)
  -- one pair
  have hpair (v w : Fin n) : ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
      ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) ≤ m * e + B + m * E v w := by
    by_cases hgood : (component G v).card ≤ j ∧ v ∉ R ∧ w ∉ R ∧ w ∉ component G v
    · obtain ⟨h1, h2, h3, h4⟩ := hgood
      have h5 := pair_mass_le (d := d) hq hd hx hx1 hG
        (fun h => h2 (Finset.mem_filter.mp h).1) (fun h => h3 (Finset.mem_filter.mp h).1) h4
        hc0 hc1 h1
      have h6 : ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
          ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) ≤
          ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
            (if σ v = σ w ∧ ReservoirGood R c j σ G then (1 : ℝ) else 0) + B - m * (1 / q) := by
        rw [hB, hm, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← mul_add, ← mul_sub]
        refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (hJ σ)
        by_cases h7 : σ v = σ w <;> by_cases h8 : ReservoirGood R c j σ G <;> simp [h7, h8]
      have h9 := mul_nonneg hm0 (hE0 v w)
      rw [he]
      linarith
    · have h1 : 1 ≤ E v w := by
        have h (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
          split_ifs <;> norm_num
        by_contra hlt
        apply hgood
        push Not at hlt
        simp only [E] at hlt
        have ha := h (j < (component G v).card)
        have hb := h (v ∈ R)
        have hc := h (w ∈ R)
        have hd := h ((component G v).card ≤ j ∧ w ∈ component G v)
        have hj' : (component G v).card ≤ j := by
          by_contra h1; push Not at h1; rw [if_pos h1] at hlt; linarith
        refine ⟨hj', ?_, ?_, ?_⟩
        · intro h1; rw [if_pos h1] at hlt; linarith
        · intro h1; rw [if_pos h1] at hlt; linarith
        · intro h1; rw [if_pos (⟨hj', h1⟩ : (component G v).card ≤ j ∧ w ∈ component G v)] at hlt
          linarith
      have h2 : ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
          ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) ≤ m * 1 := by
        rw [hm, Finset.sum_mul]
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hJ σ)
        have : 0 ≤ 1 / (q : ℝ) := by positivity
        split_ifs <;> linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hm0
      have h4 := mul_nonneg hm0 he0
      linarith
  have hsumE : ∑ v, ∑ w, E v w ≤ n * ((univ.filter fun v => j < (component G v).card).card : ℝ) +
      2 * n * R.card + n * j := by
    simp only [E, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : ∑ v : Fin n, (n : ℝ) * (if j < (component G v).card then 1 else 0) =
        n * ((univ.filter fun v => j < (component G v).card).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]
    have h2 : ∑ v : Fin n, (n : ℝ) * (if v ∈ R then 1 else 0) = n * R.card := by
      rw [← Finset.mul_sum, Finset.sum_boole]; simp
    have h3 : ∑ w : Fin n, (if w ∈ R then (1 : ℝ) else 0) = R.card := by
      rw [Finset.sum_boole]; simp
    have h4 : ∑ v : Fin n, ∑ w : Fin n,
        (if (component G v).card ≤ j ∧ w ∈ component G v then (1 : ℝ) else 0) ≤ n * j := by
      calc _ ≤ ∑ _v : Fin n, (j : ℝ) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.sum_boole]
            by_cases h5 : (component G v).card ≤ j
            · have : (univ.filter fun w => (component G v).card ≤ j ∧ w ∈ component G v) =
                  component G v := by ext w; simp [h5]
              rw [this]; exact_mod_cast h5
            · simp [h5]
        _ = _ := by simp
    rw [h1, h2, h3]
    linarith
  calc _ = ∑ v, ∑ w, g v w * ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ *
        ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ ∑ v, ∑ w, (m * e + B + m * E v w) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
        have h1 : 0 ≤ m * e + B + m * E v w :=
          add_nonneg (add_nonneg (mul_nonneg hm0 he0) hB0) (mul_nonneg hm0 (hE0 v w))
        exact (mul_le_mul_of_nonneg_left (hpair v w) (hg0 v w)).trans
          (mul_le_of_le_one_left h1 (hg1 v w))
    _ = (n : ℝ) ^ 2 * (m * e + B) + m * ∑ v, ∑ w, E v w := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (n : ℝ) ^ 2 * (m * e + B) + m * (n * ((univ.filter fun v =>
        j < (component G v).card).card : ℝ) + 2 * n * R.card + n * j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumE hm0)
    _ = _ := by
        unfold pairError
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [← hm, hB, Finset.mul_sum]
        have : ∑ σ : Fin n → Fin q, (n : ℝ) ^ 2 * (jointLaw d x 0 G σ *
            (if ReservoirGood R c j σ G then (0 : ℝ) else 1)) =
            ∑ σ : Fin n → Fin q, jointLaw d x 0 G σ * ((n : ℝ) ^ 2 *
              if ReservoirGood R c j σ G then 0 else 1) :=
          Finset.sum_congr rfl fun σ _ => by ring
        rw [this]
        ring

/-- The overlap is controlled by pair correlations. -/
theorem overlap_le_pairs (hq : 0 < q) (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (τ σ : Fin n → Fin q) :
    overlap τ σ ≤ 1 / (q : ℝ) + q * η / 2 + 1 / (2 * η * (n : ℝ) ^ 2) *
      ∑ v, ∑ w, (if τ v = τ w then 1 else 0) * ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let N (i j : Fin q) : ℝ := ∑ v, (if τ v = i then 1 else 0) * (if σ v = j then 1 else 0)
  let A (i : Fin q) : ℝ := ∑ v, (if τ v = i then 1 else 0)
  let D (i j : Fin q) : ℝ := N i j - A i / q
  have hrow (i : Fin q) : ∑ j, N i j = A i := by
    simp only [N, A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]; simp
  have hA : ∑ i, A i = n := by
    simp only [A]
    rw [Finset.sum_comm]; simp
  have hD : ∑ i, ∑ j, D i j ^ 2 = ∑ v, ∑ w, (if τ v = τ w then 1 else 0) *
      ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) := by
    have h1 (i : Fin q) : ∑ j, D i j ^ 2 = ∑ j, N i j ^ 2 - A i ^ 2 / q := by
      have : ∀ j, D i j ^ 2 = N i j ^ 2 - 2 * (A i / q) * N i j + (A i / q) ^ 2 := by
        intro j; simp only [D]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    have h2 : ∑ i, ∑ j, N i j ^ 2 = ∑ v, ∑ w, (if τ v = τ w then 1 else 0) *
        (if σ v = σ w then (1 : ℝ) else 0) := by
      have e1 (i j) : N i j ^ 2 = ∑ v, ∑ w, ((if τ v = i then (1 : ℝ) else 0) *
          (if τ w = i then 1 else 0)) * ((if σ v = j then 1 else 0) * (if σ w = j then 1 else 0)) := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
      have e2 (ρ : Fin n → Fin q) (v w : Fin n) : ∑ i, (if ρ v = i then (1 : ℝ) else 0) *
          (if ρ w = i then 1 else 0) = if ρ v = ρ w then 1 else 0 := by
        rw [Finset.sum_eq_single_of_mem (ρ v) (mem_univ _)
          (fun i _ hi => by rw [if_neg (Ne.symm hi), zero_mul])]
        rw [if_pos rfl, one_mul]
        simp only [eq_comm]
      calc _ = ∑ i, ∑ v, ∑ w, ((if τ v = i then (1 : ℝ) else 0) * (if τ w = i then 1 else 0)) *
            (if σ v = σ w then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [e1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.mul_sum, e2]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_mul, e2]
    have h3 : ∑ i, A i ^ 2 = ∑ v, ∑ w, if τ v = τ w then (1 : ℝ) else 0 := by
      have e1 (i) : A i ^ 2 = ∑ v, ∑ w, (if τ v = i then (1 : ℝ) else 0) *
          (if τ w = i then 1 else 0) := by rw [sq, Finset.sum_mul_sum]
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single_of_mem (τ v) (mem_univ _)
        (fun i _ hi => by rw [if_neg (Ne.symm hi), zero_mul]), if_pos rfl, one_mul]
      simp only [eq_comm]
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_div, h2, h3, mul_sub, mul_one_div]
  rw [← hD]
  refine Finset.sup'_le _ _ fun π _ => ?_
  have hcount : ((univ.filter fun v => τ v = π (σ v)).card : ℝ) = ∑ j, N (π j) j := by
    simp only [N]
    rw [Finset.sum_comm, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single_of_mem (σ v) (mem_univ _)
      (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero]), if_pos rfl, mul_one]
  have h1 : ∑ j, N (π j) j = n / q + ∑ j, D (π j) j := by
    simp only [D, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Equiv.sum_comp π A, hA]; ring
  have h2 : ∑ j, D (π j) j ≤ q * (η * n / 2) + (∑ i, ∑ j, D i j ^ 2) / (2 * η * n) := by
    have h3 (t : ℝ) : t ≤ η * n / 2 + t ^ 2 / (2 * η * n) := by
      have h4 : η * n / 2 + t ^ 2 / (2 * η * n) - t = (η * n - t) ^ 2 / (2 * η * n) := by
        field_simp; ring
      have h5 : 0 ≤ (η * n - t) ^ 2 / (2 * η * n) := by positivity
      linarith
    calc _ ≤ ∑ j, (η * n / 2 + D (π j) j ^ 2 / (2 * η * n)) := Finset.sum_le_sum fun j _ => h3 _
      _ = q * (η * n / 2) + (∑ j, D (π j) j ^ 2) / (2 * η * n) := by
          rw [Finset.sum_add_distrib, Finset.sum_div]; simp
      _ ≤ _ := by
          refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun j _ => Finset.single_le_sum
            (f := fun i => D i j ^ 2) (fun i _ => sq_nonneg _) (mem_univ (π j))
  rw [hcount, h1, div_le_iff₀ hn']
  have h6 : (1 / (q : ℝ) + q * η / 2 + 1 / (2 * η * (n : ℝ) ^ 2) * ∑ i, ∑ j, D i j ^ 2) * n =
      n / q + (q * (η * n / 2) + (∑ i, ∑ j, D i j ^ 2) / (2 * η * n)) := by field_simp; ring
  rw [h6]
  linarith

/-- Finite-size impossibility bound for every estimator. -/
theorem expectedOverlap_le (hq : 0 < q) (hd : 1 ≤ d) (hn : 0 < n) {x y : ℝ} (hy : 0 ≤ y)
    (hxy : y < x) (hx1 : x < 1) (T : Estimator n q) (R : Finset (Fin n)) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    expectedOverlap d x y T ≤ 1 / (q : ℝ) + q * η / 2 + 1 / (2 * η * (n : ℝ) ^ 2) *
      modelExp q d (signalProb x y) 0 (pairError q R c j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hs0, hs1⟩ := signalProb_mem hxy.le hx1
  have hy1 : y < 1 := by linarith
  have hspos : 0 < signalProb x y := div_pos (by linarith) (by linarith)
  set x' := signalProb x y
  let g (H : Hypergraph n) (v w : Fin n) : ℝ := edgeExp (slots n d) (fun _ => y)
    fun B => ∑ τ, T.law (H ∪ B) τ * if τ v = τ w then 1 else 0
  have hg0 (H v w) : 0 ≤ g H v w := edgeExp_nonneg (fun _ _ => hy) (fun _ _ => hy1.le) fun B _ =>
    Finset.sum_nonneg fun τ _ => mul_nonneg (T.nonneg _ _) (by split_ifs <;> norm_num)
  have hg1 (H v w) : g H v w ≤ 1 := by
    rw [← edgeExp_const (slots n d) (fun _ => y) 1]
    refine edgeExp_mono (fun _ _ => hy) (fun _ _ => hy1.le) fun B _ => ?_
    refine (Finset.sum_le_sum fun τ _ => ?_ : _ ≤ ∑ τ, T.law (H ∪ B) τ).trans (T.sum_one _).le
    split_ifs
    · exact (mul_one _).le
    · rw [mul_zero]; exact T.nonneg _ _
  set κ := 1 / (2 * η * (n : ℝ) ^ 2)
  have hκ : 0 ≤ κ := by positivity
  have h1 : expectedOverlap d x y T ≤ modelExp q d x' 0 (fun (σ : Fin n → Fin q) H =>
      1 / (q : ℝ) + q * η / 2 + κ * ∑ v, ∑ w, g H v w *
        ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ))) := by
    unfold expectedOverlap
    rw [← union_coupling hy1]
    refine modelExp_mono hs0 hs1.le le_rfl zero_le_one fun σ H _ _ _ => ?_
    have h2 : edgeExp (slots n d) (fun _ => y) (fun B => ∑ τ, T.law (H ∪ B) τ * overlap τ σ) ≤
        edgeExp (slots n d) (fun _ => y) (fun B => (1 / (q : ℝ) + q * η / 2) + κ *
          ∑ v, ∑ w, ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ)) *
            ∑ τ, T.law (H ∪ B) τ * if τ v = τ w then 1 else 0) := by
      refine edgeExp_mono (fun _ _ => hy) (fun _ _ => hy1.le) fun B _ => ?_
      calc _ ≤ ∑ τ, T.law (H ∪ B) τ * (1 / (q : ℝ) + q * η / 2 + κ *
            ∑ v, ∑ w, (if τ v = τ w then 1 else 0) *
              ((if σ v = σ w then 1 else 0) - 1 / (q : ℝ))) :=
            Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
              (overlap_le_pairs hq hn hη τ σ) (T.nonneg _ _)
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, T.sum_one, one_mul]
            congr 1
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun τ _ => by ring
    refine h2.trans (le_of_eq ?_)
    rw [edgeExp_add _ _ (fun _ => 1 / (q : ℝ) + q * η / 2), edgeExp_const, edgeExp_const_mul,
      edgeExp_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [edgeExp_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [edgeExp_const_mul, mul_comm]
  refine h1.trans ?_
  rw [modelExp_add (F := fun _ _ => 1 / (q : ℝ) + q * η / 2), modelExp_const hq,
    modelExp_const_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hκ)
  rw [modelExp_eq_sum, modelExp_eq_sum]
  exact Finset.sum_le_sum fun H hH => pair_excess hq hd hspos hs1 (Finset.mem_powerset.mp hH) R
    hc0 hc1 j (g H) (hg0 H) (hg1 H)

theorem signalProb_rate (hd : 2 ≤ d) (a b : ℝ) :
    Tendsto (fun n => slotDegree n d * signalProb (a / slotDegree n d) (b / slotDegree n d)) atTop
      (𝓝 (a - b)) := by
  have hN := slotDegree_tendsto hd
  have h1 : Tendsto (fun n => (a - b) / (1 - b / slotDegree n d)) atTop (𝓝 ((a - b) / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hN)) (by norm_num)
  rw [sub_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  unfold signalProb
  field_simp

theorem signalProb_range (hd : 2 ≤ d) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ᶠ n in atTop, (0 ≤ b / slotDegree n d ∧ b / slotDegree n d ≤ a / slotDegree n d ∧
      a / slotDegree n d < 1) ∧
      0 ≤ signalProb (a / slotDegree n d) (b / slotDegree n d) ∧
      signalProb (a / slotDegree n d) (b / slotDegree n d) < 1 := by
  have hN := slotDegree_tendsto hd
  filter_upwards [hN.eventually_gt_atTop 0, hN.eventually_gt_atTop a] with n h0 h1
  have h2 : b / slotDegree n d ≤ a / slotDegree n d := div_le_div_of_nonneg_right hab h0.le
  have h3 : a / slotDegree n d < 1 := by rw [div_lt_one h0]; exact h1
  exact ⟨⟨div_nonneg hb h0.le, h2, h3⟩, signalProb_mem h2 h3⟩

/-- **Impossibility at and below the percolation boundary.** If `(d - 1) s ≤ 1` then the expected
overlap of every sequence of estimators tends to `1/q`. -/
theorem overlap_tendsto_of_subcritical (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (hs : ((d - 1 : ℕ) : ℝ) * (monoFrac q d * (a - b)) ≤ 1) (T : ∀ n, Estimator n q) :
    Tendsto (fun n => expectedOverlap d (a / slotDegree n d) (b / slotDegree n d) (T n)) atTop
      (𝓝 (1 / (q : ℝ))) := by
  classical
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hα : 0 < a - b := by linarith
  have hp := (monoFrac_mem hq0 d).1
  have hrate := signalProb_rate (d := d) hd a b
  have hrange := signalProb_range (d := d) hd hb hab.le
  let x' (n : ℕ) := signalProb (a / slotDegree n d) (b / slotDegree n d)
  have hx0 : ∀ᶠ n in atTop, 0 ≤ x' n ∧ x' n < 1 := hrange.mono fun _ h => h.2
  obtain ⟨t, ht, hcnt⟩ := compCount_limit hC hq0 hd hα.le hrate hx0
  have htot : ∑' i, t i = 1 := by
    rw [ht.tsum_eq (by positivity), extinctionProb_subcritical (by omega) hs]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (4 * q) with hη
  have hη0 : 0 < η := by positivity
  set e := ε * η / 16 with he
  have he0 : 0 < e := by positivity
  have hsum : Tendsto (fun J => ∑ i ∈ Finset.range (J + 1), t i) atTop (𝓝 1) := by
    rw [← htot]
    exact ht.summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨j, hj⟩ := (hsum.eventually_const_lt (show 1 - e < 1 by linarith)).exists
  have hcl : Tendsto (fun c : ℝ => ((q : ℝ) * c ^ j)⁻¹ - 1 / q) (𝓝[<] 1) (𝓝 0) := by
    have h0 : ContinuousAt (fun c : ℝ => (q : ℝ) * c ^ j) 1 :=
      (continuous_const.mul (continuous_id.pow j)).continuousAt
    have h1 : ContinuousAt (fun c : ℝ => ((q : ℝ) * c ^ j)⁻¹ - 1 / q) 1 :=
      (h0.inv₀ (by change (q : ℝ) * 1 ^ j ≠ 0; rw [one_pow, mul_one]; exact hq'.ne')).sub
        continuousAt_const
    have h2 : Tendsto (fun c : ℝ => ((q : ℝ) * c ^ j)⁻¹ - 1 / q) (𝓝 1) (𝓝 0) := by
      have h3 := h1.tendsto
      simpa only [one_pow, mul_one, one_div, sub_self] using h3
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨c, ⟨hc3, hc0⟩, hc1⟩ := ((hcl.eventually_lt_const he0).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one' ℝ))).and
      self_mem_nhdsWithin)).exists.imp fun c h => (⟨⟨h.1, h.2.1⟩, h.2.2⟩ : (_ ∧ _) ∧ _)
  have hc1' : c < 1 := hc1
  set δ := min 1 e with hδ
  have hδ0 : 0 < δ := lt_min one_pos he0
  have hbad := reservoir_bad_tendsto (q := q) hq hd hα.le le_rfl hrate
    (by simp : Tendsto (fun n => slotDegree n d * (0 : ℝ)) atTop (𝓝 0)) hx0
    (Eventually.of_forall fun _ => ⟨le_rfl, zero_lt_one⟩) hδ0 (min_le_left _ _) hc0.le hc1' j
  have hE : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (j + 1),
      modelExp q d (x' n) 0 (fun (_ : Fin n → Fin q) G => compCount G i)) / n) atTop
      (𝓝 (∑ i ∈ Finset.range (j + 1), t i)) :=
    (tendsto_finsetSum _ fun i _ => hcnt i).congr fun n => (Finset.sum_div _ _ _).symm
  have hjn : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hrange, hE.eventually_const_lt hj, hbad.eventually_lt_const he0,
    hjn.eventually_lt_const he0, eventually_gt_atTop 0, (slotDegree_tendsto hd).eventually_gt_atTop 0]
    with n hr h1 h2 h3 hn hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨hy0, hyx, hx1⟩, hs0, hs1⟩ := hr
  have hyx' : b / slotDegree n d < a / slotDegree n d := div_lt_div_of_pos_right hab hN
  have hlow := (expectedOverlap_bounds (d := d) hq0 hn (hy0.trans hyx) hx1.le hy0
    (hyx.trans hx1.le) (T n)).1
  set R := firstVertices n ⌊δ * n⌋₊
  have hRn : (R.card : ℝ) ≤ δ * n := by
    have h5 : ⌊δ * (n : ℝ)⌋₊ ≤ n := by
      have : ⌊δ * (n : ℝ)⌋₊ ≤ ⌊(n : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _))
      simpa using this
    rw [firstVertices_card h5]
    exact Nat.floor_le (by positivity)
  have hup := expectedOverlap_le (d := d) hq0 (by omega) hn hy0 hyx' hx1 (T n) R hc0 hc1'.le j hη0
  have hbig (G : Hypergraph n) : ((univ.filter fun v => j < (component G v).card).card : ℝ) =
      n - ∑ i ∈ Finset.range (j + 1), compCount G i := by
    have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v => j < (component G v).card)
    have h5 : (univ.filter fun v => ¬ j < (component G v).card).card =
        ∑ i ∈ Finset.range (j + 1), (univ.filter fun v => (component G v).card = i).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v => (component G v).card)
        (t := Finset.range (j + 1)) (fun v hv => by
          have := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
            change (component G v).card < j + 1; omega)))]
      refine Finset.sum_congr rfl fun i hi => congrArg Finset.card (Finset.ext fun v => ?_)
      have := Finset.mem_range.mp hi
      simp only [Finset.mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [Finset.card_univ, Fintype.card_fin, h5] at h4
    unfold compCount
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h4
  set S := ∑ i ∈ Finset.range (j + 1),
    modelExp q d (x' n) 0 (fun (_ : Fin n → Fin q) G => compCount G i) with hS
  set Bd := modelExp q d (x' n) 0 (fun (σ : Fin n → Fin q) G =>
    if ReservoirGood R c j σ G then (0 : ℝ) else 1) with hBd
  have herr : modelExp q d (x' n) 0 (pairError q R c j) =
      (n : ℝ) ^ 2 * (((q : ℝ) * c ^ j)⁻¹ - 1 / q) + n * (n - S) + 2 * n * R.card + n * j +
        (n : ℝ) ^ 2 * Bd := by
    have e1 : pairError q R c j = fun (σ : Fin n → Fin q) G =>
        ((n : ℝ) ^ 2 * (((q : ℝ) * c ^ j)⁻¹ - 1 / q) + n * n + 2 * n * R.card + n * j) +
          ((-n : ℝ) * (∑ i ∈ Finset.range (j + 1), compCount G i) +
            (n : ℝ) ^ 2 * if ReservoirGood R c j σ G then 0 else 1) := by
      funext σ G
      unfold pairError
      rw [hbig]
      ring
    rw [e1, modelExp_add (F := fun _ _ => (n : ℝ) ^ 2 * (((q : ℝ) * c ^ j)⁻¹ - 1 / q) + n * n +
        2 * n * R.card + n * j), modelExp_const hq0,
      modelExp_add (F := fun _ G => (-n : ℝ) * (∑ i ∈ Finset.range (j + 1), compCount G i)),
      modelExp_const_mul, modelExp_const_mul, modelExp_sum]
    ring
  have hS' : (1 - e) * n < S := by rwa [lt_div_iff₀ hn'] at h1
  have hj' : (j : ℝ) < e * n := by rwa [div_lt_iff₀ hn'] at h3
  have hδe : δ ≤ e := min_le_right _ _
  have hbound : modelExp q d (x' n) 0 (pairError q R c j) ≤ (n : ℝ) ^ 2 * (6 * e) := by
    rw [herr]
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have b1 := mul_le_mul_of_nonneg_left hc3.le hn2.le
    have b2 := mul_le_mul_of_nonneg_left hS'.le hn'.le
    have b3 := mul_le_mul_of_nonneg_left (hRn.trans (mul_le_mul_of_nonneg_right hδe hn'.le)) hn'.le
    have b4 := mul_le_mul_of_nonneg_left hj'.le hn'.le
    have b5 := mul_le_mul_of_nonneg_left h2.le hn2.le
    linarith
  have h6 : 1 / (2 * η * (n : ℝ) ^ 2) * modelExp q d (x' n) 0 (pairError q R c j) ≤ 3 * ε / 16 := by
    calc _ ≤ 1 / (2 * η * (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (6 * e)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by rw [he]; field_simp; ring
  have h7 : (q : ℝ) * η / 2 = ε / 8 := by rw [hη]; field_simp; ring
  rw [h7] at hup
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · have : expectedOverlap d (a / slotDegree n d) (b / slotDegree n d) (T n) ≤
        1 / (q : ℝ) + ε / 8 + 3 * ε / 16 := hup.trans (add_le_add le_rfl h6)
    linarith

theorem not_weakRecovery_of_subcritical (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (hs : ((d - 1 : ℕ) : ℝ) * (monoFrac q d * (a - b)) ≤ 1) : ¬ WeakRecovery d q a b := by
  rintro ⟨δ, hδ, T, hT⟩
  rw [(overlap_tendsto_of_subcritical hC hq hd hb hab hs T).liminf_eq] at hT
  linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
