import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.PriorG
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VaryingPrivacy

/-!
# Weak-privacy lower bounds by simulation from binary randomized response
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {J : Type*} [Fintype J]

/-- Bernoulli weights. -/
def bw (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

lemma bw_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ bw q b := by
  unfold bw; split_ifs <;> linarith

lemma bw_sum (q : ℝ) : ∑ b, bw q b = 1 := by simp [bw]

/-- Bayes functional of `n` Bernoulli observations. -/
noncomputable def seqG (n : ℕ) (q : J → ℝ) (h w : J → ℝ) : ℝ :=
  ∑ y : Fin n → Bool, gG h fun j => w j * ∏ r, bw (q j) (y r)

/-- Data processing from `n` Bernoulli observations through a kernel. -/
theorem sim_lower {α : Type*} [Fintype α] {n : ℕ} {K : Bool → α → ℝ} (hK0 : ∀ b z, 0 ≤ K b z)
    (hK1 : ∀ b, ∑ z, K b z = 1) {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) {P : J → α → ℝ}
    (hP : ∀ j z, P j z = ∑ b, bw (q j) b * K b z) {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) {u : (Fin n → α) → ℝ} (hu : ∀ z, 0 < u z) :
    seqG n q h w ≤ ∑ j, w j * EE (P j) n (fun z => phi (h j) (u z)) := by
  classical
  let κ : (Fin n → Bool) → (Fin n → α) → ℝ := fun y z => ∏ r, K (y r) (z r)
  have hκ0 : ∀ y z, 0 ≤ κ y z := fun y z => Finset.prod_nonneg fun r _ => hK0 _ _
  have hκ1 : ∀ y, ∑ z, κ y z = 1 := fun y => by
    have := (Fintype.prod_sum fun (r : Fin n) (a : α) => K (y r) a).symm
    simp only [κ]; rw [this]; simp [hK1]
  have hPz : ∀ j z, ∏ r, P j (z r) = ∑ y : Fin n → Bool, (∏ r, bw (q j) (y r)) * κ y z := by
    intro j z
    simp only [hP, κ]
    rw [Fintype.prod_sum fun (r : Fin n) (b : Bool) => bw (q j) b * K b (z r)]
    exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib
  have ha : ∀ (y : Fin n → Bool) j, 0 ≤ w j * ∏ r, bw (q j) (y r) := fun y j =>
    mul_nonneg (hw j) (Finset.prod_nonneg fun r _ => bw_nonneg (hq0 j) (hq1 j) _)
  have e : ∑ j, w j * EE (P j) n (fun z => phi (h j) (u z)) =
      ∑ y : Fin n → Bool, ∑ z : Fin n → α, κ y z * ∑ j, (w j * ∏ r, bw (q j) (y r)) * phi (h j) (u z) := by
    simp only [EE, hPz, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ j, ∑ y : Fin n → Bool, ∑ z, w j * ((∏ r, bw (q j) (y r)) * κ y z * phi (h j) (u z)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ y : Fin n → Bool, ∑ j, ∑ z, w j * ((∏ r, bw (q j) (y r)) * κ y z * phi (h j) (u z)) := Finset.sum_comm
      _ = ∑ y : Fin n → Bool, ∑ z, ∑ j, w j * ((∏ r, bw (q j) (y r)) * κ y z * phi (h j) (u z)) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, seqG]
  refine Finset.sum_le_sum fun y _ => ?_
  calc gG h (fun j => w j * ∏ r, bw (q j) (y r)) = ∑ z, κ y z * gG h (fun j => w j * ∏ r, bw (q j) (y r)) := by
        rw [← Finset.sum_mul, hκ1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (gG_le hh (ha y) (hu z)) (hκ0 y z)

lemma prod_bw {n : ℕ} (q : ℝ) (y : Fin n → Bool) :
    ∏ r, bw q (y r) = q ^ (∑ r, if y r = true then 1 else 0) * (1 - q) ^ (n - ∑ r, if y r = true then 1 else 0) := by
  have h1 : (∑ r, if y r = true then 1 else 0) = (Finset.univ.filter fun r => y r = true).card := by
    rw [Finset.card_filter]
  have h2 : n - (∑ r, if y r = true then 1 else 0) = (Finset.univ.filter fun r => ¬ y r = true).card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun r => y r = true
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [h1]; omega
  rw [h2, h1]
  simp only [bw]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

lemma sum_bool_count (n : ℕ) (F : ℕ → ℝ) :
    ∑ y : Fin n → Bool, F (∑ r, if y r = true then 1 else 0) =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * F m := by
  have h := EE_count (q := fun _ : Bool => (1/2 : ℝ)) (by norm_num) true n F
  simp only [EE, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← Finset.mul_sum] at h
  have h2 : (0:ℝ) < (1/2) ^ n := by positivity
  refine mul_left_cancel₀ h2.ne' (h.trans ?_)
  unfold binE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  unfold binP
  have h3 : (1/2 : ℝ) ^ m * (1 - 1/2) ^ (n - m) = (1/2) ^ n := by
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_cancel' hm']
  rw [mul_assoc ((n.choose m : ℝ)), h3]; ring

/-- Sufficiency of the count. -/
theorem seqG_eq_binG {n : ℕ} {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (h : J → ℝ) {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) : seqG n q h w = binG n q h w := by
  unfold seqG binG
  simp only [prod_bw]
  rw [sum_bool_count n fun c => gG h fun j => w j * (q j ^ c * (1 - q j) ^ (n - c))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← gG_smul h (fun j => mul_nonneg (hw j) (mul_nonneg (pow_nonneg (hq0 j) _)
    (pow_nonneg (sub_nonneg.mpr (hq1 j)) _))) (Nat.cast_nonneg _)]
  congr 1; funext j; unfold binP; ring

/-! ### Product priors over the `k - 1` rare coordinates -/

/-- The law with rare coordinates `h_{H i} / L`. -/
noncomputable def priorLaw {d : ℕ} (h : J → ℝ) (hh : ∀ j, 0 ≤ h j) {L : ℝ} (hL : 0 < L)
    (hs : ∀ H : Fin d → J, ∑ i, h (H i) < L) (H : Fin d → J) : ProbDist (Fin (d + 1)) :=
  ⟨Fin.cons (1 - ∑ i, h (H i) / L) fun i => h (H i) / L, by
    refine Fin.cases ?_ fun i => ?_
    · rw [Fin.cons_zero, sub_nonneg, ← Finset.sum_div, div_le_one hL]; exact (hs H).le
    · rw [Fin.cons_succ]; exact div_nonneg (hh _) hL.le, by
    rw [Fin.sum_univ_succ]; simp⟩

/-- Bernoulli parameter of the simulated count for coordinate `i` given the other coordinates. -/
noncomputable def simQ {d : ℕ} (ε : ℝ) (h : J → ℝ) (L : ℝ) (i : Fin d) (H : Fin d → J) (j : J) : ℝ :=
  1 / (Real.exp ε + 1) + (Real.exp ε - 1) / (Real.exp ε + 1) *
    (h j / L / (1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L))

lemma sum_update {d : ℕ} (h : J → ℝ) (L : ℝ) (i : Fin d) (H : Fin d → J) (j : J) :
    ∑ l, h (Function.update H i j l) / L = h j / L + ∑ l ∈ Finset.univ.erase i, h (H l) / L := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

lemma simQ_frac {d : ℕ} {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) {L : ℝ} (hL : 0 < L)
    (hs : ∀ H : Fin d → J, ∑ i, h (H i) < L) (i : Fin d) (H : Fin d → J) (j : J) :
    0 < 1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L ∧
    h j / L / (1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L) ≤ 1 ∧
    0 ≤ h j / L / (1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L) := by
  have h1 := hs (Function.update H i j)
  have h2 : ∑ l, h (Function.update H i j l) / L < 1 := by
    rw [← Finset.sum_div, div_lt_one hL]; exact h1
  rw [sum_update] at h2
  have h3 : 0 ≤ h j / L := div_nonneg (hh j) hL.le
  have h4 : 0 < 1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L := by linarith
  exact ⟨h4, (div_le_one h4).mpr (by linarith), div_nonneg h3 h4.le⟩

lemma simQ_mem {d : ℕ} {ε : ℝ} (hε : 0 < ε) {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) {L : ℝ} (hL : 0 < L)
    (hs : ∀ H : Fin d → J, ∑ i, h (H i) < L) (i : Fin d) (H : Fin d → J) (j : J) :
    0 < simQ ε h L i H j ∧ simQ ε h L i H j < 1 := by
  obtain ⟨-, h1, h2⟩ := simQ_frac hh hL hs i H j
  have hE := Real.one_lt_exp_iff.mpr hε
  unfold simQ
  set f := h j / L / (1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L)
  have hp : 0 < Real.exp ε + 1 := by linarith
  have h3 : 0 ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := div_nonneg (by linarith) hp.le
  constructor
  · have : 0 < 1 / (Real.exp ε + 1) := by positivity
    have := mul_nonneg h3 h2; linarith
  · have h4 := mul_le_mul_of_nonneg_left h1 h3
    have h5 : 1 / (Real.exp ε + 1) + (Real.exp ε - 1) / (Real.exp ε + 1) * 1 = Real.exp ε / (Real.exp ε + 1) := by
      field_simp; ring
    have h6 : Real.exp ε / (Real.exp ε + 1) < 1 := (div_lt_one hp).mpr (by linarith)
    linarith

/-- **Uniform lower bound over all `ε`-LDP channels** from finite scalar priors. -/
theorem ldp_prior_lower {d m : ℕ} {ε : ℝ} (hε : 0 < ε) (Q : DMC (Fin (d + 1)) (Fin m)) (hQ : IsEpsLDP ε Q)
    (n : ℕ) {L : ℝ} (hL : 0 < L) {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) (w : J → ℝ≥0) (hw : ∑ j, w j = 1)
    (hs : ∀ H : Fin d → J, ∑ i, h (H i) < L) {β : ℝ≥0∞}
    (hβ : ∀ (i : Fin d) (H : Fin d → J), β ≤ ENNReal.ofReal (seqG n (simQ ε h L i H) h fun j => w j)) :
    (d : ℝ≥0∞) * β ≤ ENNReal.ofReal L * minimaxRisk Q n := by
  classical
  have hw0 : ∀ j, 0 ≤ (w j : ℝ) := fun j => (w j).coe_nonneg
  let p : (Fin d → J) → ProbDist (Fin (d + 1)) := priorLaw h hh hL hs
  let P : (Fin d → J) → Measure (Fin n → Fin m) := fun H => pushM (outputMarginal Q (p H).pmf) n id
  have hint : ∀ H (f : (Fin n → Fin m) → ℝ), (∀ y, 0 ≤ f y) →
      ∫⁻ y, ENNReal.ofReal (f y) ∂(P H) = ENNReal.ofReal (EE (outputMarginal Q (p H).pmf) n f) := by
    intro H f hf
    have h0 : ∀ y : Fin n → Fin m, 0 ≤ ∏ r, outputMarginal Q (p H).pmf (y r) := fun y =>
      Finset.prod_nonneg fun r _ => outputMarginal_nonneg Q (p H).nonneg _
    simp only [P]
    rw [lintegral_pushM, EE, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (h0 y) (hf y)]
    exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (h0 y)).symm
  -- each rare coordinate
  have hcoord : ∀ (i : Fin d) (H : Fin d → J), β ≤
      bayes (fun j => P (Function.update H i j)) (fun j (_ : Unit) => h j) w := by
    intro i H
    refine (hβ i H).trans (le_iInf fun v => ?_)
    let i₀ : Fin (d + 1) := 0
    let t : ℝ := 1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L
    let c : Fin d → ℝ := fun l => h (H l) / L
    let K : Bool → Fin m → ℝ := fun b z =>
      t * (if b then binarySimKernel1 ε Q i₀ i.succ z else binarySimKernel0 ε Q i₀ i.succ z) +
        ∑ l ∈ Finset.univ.erase i, c l * Q.trans l.succ z
    have hc0 : ∀ l, 0 ≤ c l := fun l => div_nonneg (hh _) hL.le
    obtain hfr := fun j => simQ_frac hh hL hs i H j
    have hK0 : ∀ b z, 0 ≤ K b z := by
      intro b z
      obtain ⟨j₀⟩ : Nonempty J := ⟨H i⟩
      refine add_nonneg (mul_nonneg (hfr j₀).1.le ?_) (Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) (Q.nonneg _ _))
      split_ifs
      · exact binarySimKernel1_nonneg hε hQ _ _ z
      · exact binarySimKernel0_nonneg hε hQ _ _ z
    have hK1 : ∀ b, ∑ z, K b z = 1 := by
      intro b
      simp only [K]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum, Q.sum_one, mul_one]
      have : ∑ z, (if b then binarySimKernel1 ε Q i₀ i.succ z else binarySimKernel0 ε Q i₀ i.succ z) = 1 := by
        cases b
        · simpa using binarySimKernel0_sum_one hε Q i₀ i.succ
        · simpa using binarySimKernel1_sum_one hε Q i₀ i.succ
      rw [this]; simp only [t, c]; ring
    have hPK : ∀ j z, outputMarginal Q (p (Function.update H i j)).pmf z =
        ∑ b, bw (simQ ε h L i H j) b * K b z := by
      intro j z
      have ht : t ≠ 0 := (hfr j).1.ne'
      have hsplit : outputMarginal Q (p (Function.update H i j)).pmf z =
          (t - h j / L) * Q.trans i₀ z + h j / L * Q.trans i.succ z +
            ∑ l ∈ Finset.univ.erase i, c l * Q.trans l.succ z := by
        have hp0 : (p (Function.update H i j)).pmf 0 = t - h j / L := by
          have h0 : (p (Function.update H i j)).pmf 0 = 1 - ∑ l, h (Function.update H i j l) / L := rfl
          rw [h0, sum_update]; simp only [t]; ring
        have hps : ∀ l : Fin d, (p (Function.update H i j)).pmf l.succ = h (Function.update H i j l) / L := fun l => rfl
        unfold outputMarginal
        rw [Fin.sum_univ_succ, hp0]
        simp only [hps]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, add_assoc]
        congr 2
        exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hsplit]
      have hmarg := binarySimKernel_marginal hε Q i₀ i.succ (t - h j / L) (h j / L) (by rwa [sub_add_cancel]) z
      simp only [sub_add_cancel] at hmarg
      rw [Fintype.sum_bool]
      simp only [bw, K, if_true, Bool.false_eq_true, if_false]
      have hq : simQ ε h L i H j = 1 / (Real.exp ε + 1) + (Real.exp ε - 1) / (Real.exp ε + 1) * (h j / L / t) := rfl
      rw [hq]
      set C := ∑ l ∈ Finset.univ.erase i, c l * Q.trans l.succ z
      linarith [hmarg]
    have hq := fun j => simQ_mem hε hh hL hs i H j
    have hsim := sim_lower (n := n) hK0 hK1 (fun j => (hq j).1.le) (fun j => (hq j).2.le) hPK hh hw0
      (u := fun z => v.1 z ()) fun z => v.pos z ()
    refine (ENNReal.ofReal_le_ofReal hsim).trans (le_of_eq ?_)
    rw [← sum_w_ofReal fun j => EE_nonneg (fun z => outputMarginal_nonneg Q (p _).nonneg z) fun y =>
      phi_nonneg (hh j) (v.pos y ())]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mRisk, ← hint _ _ fun y => phi_nonneg (hh j) (v.pos y ())]
    simp [loss]
  have h1 := sum_le_bayes_pi (fun _ : Fin d => w) (fun _ => hw) (fun _ => h) (fun _ => hh) P (fun _ => β) hcoord
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine h1.trans ?_
  -- product-prior risk of a full estimator
  rw [minimaxRisk, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun est => ?_
  let v : Rule (Fin n → Fin m) (Fin d) := ⟨fun y i => L * (est y).1.pmf i.succ, measurable_of_finite _,
    fun y i => mul_pos hL ((est y).2 _)⟩
  refine (bayes_le v).trans ?_
  have hrisk : ∀ H, mRisk (P H) (fun i => h (H i)) v.1 ≤
      ENNReal.ofReal L * ⨆ q : ProbDist (Fin (d + 1)), ENNReal.ofReal (expRisk Q n est q) := by
    intro H
    have hloss0 : ∀ y, 0 ≤ loss (fun i => h (H i)) (v.1 y) := fun y => loss_nonneg (fun i => hh _) fun i => v.pos y i
    rw [mRisk, hint H _ hloss0]
    refine le_trans ?_ (mul_le_mul_right (le_iSup (fun q : ProbDist (Fin (d + 1)) => ENNReal.ofReal (expRisk Q n est q)) (p H)) _)
    rw [← ENNReal.ofReal_mul hL.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [expRisk_eq_EE, ← EE_const_mul]
    refine EE_mono (fun z => outputMarginal_nonneg Q (p H).nonneg z) fun y => ?_
    rw [klNat_eq_sum_phi (p H).nonneg (p H).sum_one (est y).2 (est y).1.sum_one, Finset.mul_sum, Fin.sum_univ_succ]
    have h0 : 0 ≤ L * phi ((p H).pmf 0) ((est y).1.pmf 0) := mul_nonneg hL.le (phi_nonneg ((p H).nonneg 0) ((est y).2 0))
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left h0)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : (p H).pmf i.succ = h (H i) / L := rfl
    rw [← phi_homog hL, hpi, mul_div_cancel₀ _ hL.ne']
  calc _ ≤ ∑ H : Fin d → J, ((∏ i, w (H i) : ℝ≥0) : ℝ≥0∞) *
        (ENNReal.ofReal L * ⨆ q : ProbDist (Fin (d + 1)), ENNReal.ofReal (expRisk Q n est q)) :=
        Finset.sum_le_sum fun H _ => mul_le_mul_right (hrisk H) _
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.coe_finsetSum, ← Fintype.prod_sum fun (_ : Fin d) j => w j]
        simp [hw]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
