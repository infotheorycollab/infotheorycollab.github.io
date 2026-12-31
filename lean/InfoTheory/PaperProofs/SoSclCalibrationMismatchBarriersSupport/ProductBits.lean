import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Memoryless
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.LabelDivergence

/-! Product-law cost of replacing the posterior on missed words by the
uncoded bit marginals. The proof allows zero transition probabilities. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Bits
open Real
open scoped Classical

variable {I : Type*} [Fintype I]

def marginal (p : (I → Bool) → ℝ) (i : I) (b : Bool) :=
  ∑ x, if x i = b then p x else 0

def prod (q : I → Bool → ℝ) (x : I → Bool) := ∏ i, q i (x i)

theorem weighted (p : (I → Bool) → ℝ) (f : I → Bool → ℝ) :
    (∑ i, ∑ b, marginal p i b * f i b) =
      ∑ x, p x * ∑ i, f i (x i) := by
  simp only [marginal, Finset.sum_mul]
  simp_rw [ite_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem norm (p : (I → Bool) → ℝ) (hp : ∑ x, p x = 1) (i : I) :
    ∑ b, marginal p i b = 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  simp [hp]

theorem pos (p : (I → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (i : I) (b : Bool) :
    0 ≤ marginal p i b :=
  Finset.sum_nonneg fun x _ => by split; exact hp x; exact le_rfl

theorem support (p : (I → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (x : I → Bool) (hx : 0 < p x) (i : I) : 0 < marginal p i (x i) := by
  apply Finset.sum_pos' (fun t _ => by split; exact hp t; exact le_rfl)
  exact ⟨x,Finset.mem_univ _,by simpa using hx⟩

theorem prod_pos (q : I → Bool → ℝ) (hq : ∀ i b, 0 ≤ q i b) (x : I → Bool)
    (h : 0 < prod q x) (i : I) : 0 < q i (x i) :=
  lt_of_le_of_ne (hq i _) (fun e => h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) e.symm))

theorem product_kl (p : (I → Bool) → ℝ) (q : I → Bool → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (hq : ∀ i b, 0 ≤ q i b)
    (M : ℝ) (hm : 0 < M) (dom : ∀ x, M*p x ≤ prod q x) :
    (∑ i, ∑ b, term (marginal p i b) (q i b)) ≤ log (1/M) := by
  have hs (x : I → Bool) (hx : 0 < p x) : 0 < prod (marginal p) x :=
    Finset.prod_pos fun i _ => support p hp x hx i
  have hq' (x : I → Bool) (hx : 0 < p x) : 0 < prod q x :=
    (mul_pos hm hx).trans_le (dom x)
  have hv (x : I → Bool) : p x * (∑ i, log (marginal p i (x i) / q i (x i))) ≤
      p x * log (1/M) - term (p x) (prod (marginal p) x) := by
    rcases (hp x).eq_or_lt with hx|hx
    · simp [← hx,term]
    have he : (∑ i, log (marginal p i (x i) / q i (x i))) =
        log (prod (marginal p) x / prod q x) := by
      rw [← log_prod (fun i _ => (div_pos (support p hp x hx i) (prod_pos q hq x (hq' x hx) i)).ne'),
        Finset.prod_div_distrib]
      rfl
    have hu : p x / prod q x ≤ 1/M := by
      rw [div_le_div_iff₀ (hq' x hx) hm, mul_comm, one_mul]
      exact dom x
    have h := log_le_log (div_pos hx (hq' x hx)) hu
    rw [log_div hx.ne' (hq' x hx).ne'] at h
    rw [he, term, log_div (hs x hx).ne' (hq' x hx).ne', log_div hx.ne' (hs x hx).ne']
    linarith only [mul_le_mul_of_nonneg_left h hx.le]
  have hc := log_sum p (prod (marginal p)) hp
    (fun x => Finset.prod_nonneg fun i _ => pos p hp i _) hs
  have hd : (∑ x, prod (marginal p) x) = 1 := by
    unfold prod
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (marginal p)]
    exact Finset.prod_eq_one fun i _ => norm p hn i
  rw [hn,hd] at hc
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hv x
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hn, one_mul] at h
  rw [show (∑ i, ∑ b, term (marginal p i b) (q i b)) = _ from
    weighted p (fun i b => log (marginal p i b / q i b))]
  exact h.trans (sub_le_self _ (by simpa [term] using hc))

theorem two_labels {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 0 < c → 0 < d) :
    term (a+c) (a+d) ≤ term c d := by
  have h := log_sum (fun b : Bool => if b then a else c) (fun b => if b then a else d)
    (by intro b; cases b; exact hc; exact ha)
    (by intro b; cases b; exact hd; exact ha)
    (by intro b; cases b; exact hs; exact fun e => e)
  have he : term a a = 0 := by
    rcases ha.eq_or_lt with e|e
    · simp [term, ← e]
    simp [term, e.ne']
  simpa [he] using h

theorem mix {a M H p q T S : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < T) (hs : 0 < S)
    (supp : 0 < M → 0 < H) (supp' : 0 < M*p → 0 < q) :
    T * term ((a+M*p)/T) ((a+H*q)/S) ≤
      (a+M*p)*log (S/T) + p*term M H + M*term p q := by
  have he : 0 < M*p → 0 < H*q :=
    fun h => mul_pos (supp (pos_of_mul_pos_left h hp)) (supp' h)
  have hl := two_labels ha (mul_nonneg hm hp) (mul_nonneg hh hq) he
  have ht' : T * term ((a+M*p)/T) ((a+H*q)/S) =
      (a+M*p)*log (S/T) + term (a+M*p) (a+H*q) := by
    rcases (add_nonneg ha (mul_nonneg hm hp)).eq_or_lt with h|h
    · simp [term, ← h]
    have hd : 0 < a+H*q := by
      rcases ha.eq_or_lt with h0|h0
      · rw [← h0,zero_add] at h ⊢; exact he h
      exact add_pos_of_pos_of_nonneg h0 (mul_nonneg hh hq)
    rw [term, term, ← mul_assoc, mul_div_cancel₀ _ ht.ne', ← mul_add,
      ← log_mul (div_pos hs ht).ne' (div_pos h hd).ne']
    congr 2
    field_simp
  rw [ht',add_assoc _ (p*term M H)]
  refine add_le_add_right (hl.trans (le_of_eq ?_)) _
  rcases (mul_nonneg hm hp).eq_or_lt with h|h
  · rcases mul_eq_zero.mp h.symm with e|e <;> simp [term,e]
  have hm' := pos_of_mul_pos_left h hp
  have hp' := pos_of_mul_pos_right h hm
  rw [term,term,term, mul_div_mul_comm,
    log_mul (div_pos hm' (supp hm')).ne' (div_pos hp' (supp' h)).ne']
  ring

def bitCost (a p q : Bool → ℝ) (M H T S : ℝ) :=
  ∑ b, term ((a b+M*p b)/T) ((a b+H*q b)/S)

theorem bit {a p q : Bool → ℝ} {M H T S : ℝ} (ha : ∀ b, 0 ≤ a b)
    (hm : 0 ≤ M) (hh : 0 ≤ H) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (ht : 0 < T) (hs : 0 < S) (supp : 0 < M → 0 < H)
    (supp' : ∀ b, 0 < M*p b → 0 < q b) (mass : (∑ b, a b)+M = T) (normp : ∑ b, p b = 1) :
    T*bitCost a p q M H T S ≤
      T*log (S/T) + term M H + M*(∑ b, term (p b) (q b)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    mix (ha b) hm hh (hp b) (hq b) ht hs supp (supp' b)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, normp, mul_one, mass, ← Finset.sum_mul,
    normp, one_mul, ← Finset.mul_sum] at h
  exact h

/-- The product law gives a support-sensitive charge. Here a is the actual
survivor mass per bit value, p the posterior conditional on a miss, and q
the uncoded product law. For M=0 any probability vector p works. -/
theorem pointwise (a q : I → Bool → ℝ) (p : (I → Bool) → ℝ)
    {M H T S : ℝ} (ha : ∀ i b, 0 ≤ a i b)
    (hm : 0 ≤ M) (hh : 0 ≤ H) (hp : ∀ x, 0 ≤ p x) (hq : ∀ i b, 0 ≤ q i b)
    (ht : 0 < T) (hs : 0 < S) (supp : 0 < M → 0 < H)
    (mass : ∀ i, (∑ b, a i b)+M = T) (normp : ∑ x, p x = 1)
    (dom : ∀ x, M*p x ≤ prod q x) :
    T*(∑ i, bitCost (a i) (marginal p i) (q i) M H T S) ≤
      Fintype.card I * (T*log (S/T) + term M H) + M*log (1/M) := by
  have h (i : I) (b : Bool) (hmb : 0 < M*marginal p i b) : 0 < q i b := by
    have hb := pos_of_mul_pos_right hmb hm
    have hmp := pos_of_mul_pos_left hmb (pos p hp i b)
    have hx' : ∃ x : I → Bool, 0 < (if x i = b then p x else 0) := by
      by_contra! h
      exact (not_le.mpr hb) (Finset.sum_nonpos fun x _ => h x)
    obtain ⟨x,hx⟩ := hx'
    split at hx
    · rename_i he
      rw [← he]
      exact prod_pos q hq x ((mul_pos hmp hx).trans_le (dom x)) i
    exact False.elim (lt_irrefl _ hx)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    bit (ha i) hm hh (pos p hp i) (hq i) ht hs supp (h i) (mass i) (norm p normp i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hu
  refine hu.trans (add_le_add_right ?_ _)
  rcases hm.eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (product_kl p q hp normp hq M e dom) hm

theorem tangent_cost {M Z a : ℝ} (hm : 0 ≤ M) (hz : 0 < Z) (ha : 0 < a) :
    M*log (1/M) ≤ M*log (Z/a) - M + a/Z := by
  rcases hm.eq_or_lt with e|e
  · simpa [← e] using (div_pos ha hz).le
  have h := tangent e.le (div_pos ha hz).le (fun _ => div_pos ha hz)
  rw [term, log_div e.ne' (div_pos ha hz).ne', log_div ha.ne' hz.ne'] at h
  rw [log_div one_ne_zero e.ne',log_one,log_div hz.ne' ha.ne']
  linarith

open MeasureTheory Filter

/-- A common reference of total mass Z yields a charge of a log(Z/a).
For the normalized block reference, Z is the reciprocal prior code rate
in probability units, 2^(N−K). -/
theorem average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (M D C : Ω → ℝ) (N : ℝ) (hm : ∀ y, 0 ≤ M y)
    (im : Integrable M μ) (id : Integrable D μ) (ic : Integrable C μ)
    (bound : ∀ y, D y ≤ N*C y + M y*log (1/M y)) :
    let a := ∫ y, M y ∂μ
    (∫ y, D y ∂μ) ≤ N*(∫ y, C y ∂μ) + a*log (μ.real Set.univ/a) := by
  intro a
  have ha : 0 ≤ a := integral_nonneg hm
  rcases ha.eq_or_lt with h|h
  · have h0 : M =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hm im).mp h.symm
    rw [← h, zero_mul, add_zero, ← integral_const_mul]
    apply integral_mono_ae id (ic.const_mul N)
    filter_upwards [h0] with y hy
    change M y = 0 at hy
    simpa [hy] using bound y
  have hμ : μ ≠ 0 := by
    intro he
    unfold a at h
    simp [he] at h
  have hz : 0 < μ.real Set.univ := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top _ _)
  let t := log (μ.real Set.univ/a)
  have h1 : Integrable (fun y => N*C y + M y*t) μ := (ic.const_mul N).add (im.mul_const t)
  have h2 : Integrable (fun y => N*C y + M y*t - M y) μ := h1.sub im
  have h3 : Integrable (fun y => N*C y + M y*t - M y + a/μ.real Set.univ) μ :=
    h2.add (integrable_const _)
  have hi := integral_mono id h3 (fun y => by
    change D y ≤ N*C y + M y*log (μ.real Set.univ/a) - M y + a/μ.real Set.univ
    linarith only [bound y, tangent_cost (hm y) hz h])
  rw [integral_add h2 (integrable_const _), integral_sub h1 im,
    integral_add (ic.const_mul _) (im.mul_const _), integral_const_mul, integral_mul_const,
    integral_const, smul_eq_mul, mul_div_cancel₀ _ hz.ne'] at hi
  change (∫ y, D y ∂μ) ≤ N*(∫ y, C y ∂μ) + a*t - a + a at hi
  rwa [sub_add_cancel] at hi

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Bits

namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
open MeasureTheory
namespace Prefix.Code.Binary
open scoped Classical
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {n : ℕ} (B : Binary ν) (A : Set (Fin n))

include B in
theorem mass : ν.real Set.univ = 2 := by
  have h := integral_add (B.int 0) (B.int 1)
  simp_rw [B.sum, integral_const, smul_eq_mul, mul_one, B.norm] at h
  linarith

include B in
theorem ref_size [IsFiniteMeasure ν] :
    (ref A ν).real Set.univ = 2^(n - Fintype.card A) := by
  have hk : Fintype.card A ≤ n := by
    simpa using Fintype.card_le_of_injective
      (fun i : A => i.val) Subtype.val_injective
  have hu := B.mass
  unfold Measure.real at *
  rw [ref, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, product, Measure.pi_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, hu]
  unfold Info
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    pow_sub₀ (2:ℝ) (by norm_num) hk, mul_comm]

end Prefix.Code.Binary

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
