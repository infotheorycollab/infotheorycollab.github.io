import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.StageOne
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.RankTwo

/-! A two-effect query correction for Theorem 4(c). The shifted signed
observable uses a logarithmic price. Only the second observable needs
a small-expectation guarantee. -/
noncomputable section
open Matrix Finset Real InfoTheory
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.LinearizationAlg
variable {r : ℕ} {η κ ε L γ : ℝ}
local notation "M" => Matrix (Fin r) (Fin r) ℂ

lemma normalize {A : M} (ha : A.PosSemidef) (hL : 0 < L)
    (hb : A ≤ (L:ℂ) • (1:M)) :
    ∃ F : Effect r, ∀ ρ : DensityMatrix r, L * prob ρ F = (A*ρ.mat).trace.re := by
  let T := (↑(L⁻¹):ℂ) • A
  have ht : T.PosSemidef := ha.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hL.le))
  have ht' := (Matrix.le_iff.mp hb).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hL.le))
  rw [smul_sub,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hL.ne',Complex.ofReal_one,
    one_smul] at ht'
  refine ⟨⟨T,ht,ht'⟩,?_⟩
  intro ρ
  change L*(T*ρ.mat).trace.re = _
  rw [show T = (↑(L⁻¹):ℂ) • A from rfl,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    mul_inv_cancel_left₀ hL.ne']

lemma signed_effect {A : M} (hL : 0 < L)
    (ha : ((-L:ℝ):ℂ) • (1:M) ≤ A) (hb : A ≤ (L:ℂ) • (1:M)) :
    ∃ F : Effect r, ∀ ρ : DensityMatrix r, 2*L*prob ρ F-L = (A*ρ.mat).trace.re := by
  let B := A + (L:ℂ) • (1:M)
  have hp : B.PosSemidef := by
    rw [Complex.ofReal_neg,neg_smul] at ha
    exact Matrix.nonneg_iff_posSemidef.mp (neg_le_iff_add_nonneg.mp ha)
  have hb' : B ≤ ((2*L:ℝ):ℂ) • (1:M) := by
    rw [two_mul,Complex.ofReal_add,add_smul]
    exact add_le_add hb le_rfl
  obtain ⟨F,hF⟩ := normalize hp (by positivity) hb'
  refine ⟨F,fun ρ => ?_⟩
  rw [hF]
  simp [B,Matrix.add_mul,Matrix.smul_mul,trace_smul,ρ.trace_one]

lemma correction_error {a b x y : ℝ} (hk : 1 ≤ κ) (hl : 1 ≤ L) (he : ε ≤ 1)
    (hg : 0 ≤ γ) (hprice : 32*(L+√κ)*γ ≤ ε)
    (ha : a ≤ 1) (hb : κ*b ≤ 3)
    (hx : RankTwo.good a γ x) (hy : RankTwo.good b γ y) :
    2*L*|x-a| + κ*|y-b| ≤ 2*ε/3 := by
  have hkp := zero_lt_one.trans_le hk
  have hsp : 1 ≤ √κ := by simpa using sqrt_le_sqrt hk
  have hx' : √a ≤ 1 := by simpa using sqrt_le_sqrt ha
  have hy' : √κ*√b ≤ 2 := by
    rw [← sqrt_mul hkp.le]
    exact (sqrt_le_sqrt hb).trans (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  have hc : √κ*γ ≤ 1 := by nlinarith [mul_nonneg (zero_le_one.trans hl) hg]
  have hc' : γ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hsp hg]
  have hx'' : |x-a| ≤ 2*γ := hx.trans (by nlinarith)
  have hy'' : κ*|y-b| ≤ √κ*γ*3 := by
    apply (mul_le_mul_of_nonneg_left hy hkp.le).trans
    conv_lhs => rw [← sq_sqrt hkp.le]
    calc
      _ = √κ*γ*(√κ*√b+√κ*γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (show √κ*√b+√κ*γ ≤ 3 by linarith) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx'' (zero_le_one.trans hl),hy'',hprice,
    mul_nonneg (sqrt_nonneg κ) hg, mul_nonneg (zero_le_one.trans hl) hg]

/-- After the two coarse estimates are fixed, both binary effects and
the affine readout are independent of all unknown matrix entries. -/
theorem correction_effects (hr : 2 ≤ r) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 0 ≤ γ) (hprice : 32*(2*radius r κ ε+√κ)*γ ≤ ε)
    (x y : DensityMatrix r) :
    ∃ (F G : Effect r) (read : ℝ → ℝ → ℝ),
    ∀ ρ σ : DensityMatrix r, ρ.mat ≤ (κ:ℂ) • σ.mat →
      Near (tolerance r κ ε) x ρ → Near (tolerance r κ ε) y σ →
      ∀ a b, RankTwo.good (prob ρ F) γ a → RankTwo.good (prob σ G) γ b →
        |read a b - entropyD ρ σ| ≤ ε := by
  let t := tolerance r κ ε
  let L := 2*radius r κ ε
  obtain ⟨hb,h,h',hsmall,hbud,_,hl⟩ := tune hr hk he he'
  change 0 < t at h
  change t ≤ 1 at h'
  change log (r/t) ≤ L at hl
  have hL : 1 ≤ L := by unfold L; linarith
  have hLp := zero_lt_one.trans_le hL
  have hk0 := zero_lt_one.trans_le hk
  have hr' : 0 < r := by omega
  let f (s : DensityMatrix r) := smooth hr' s (show 0 ≤ t/4 by positivity) (by linarith)
  obtain ⟨u,v,huv,hprox⟩ := exists_admissible hk h (f x) (f y)
  let A := smooth hr' u h.le h'
  let B := smooth hr' v h.le h'
  have hd : A.mat ≤ (κ:ℂ) • B.mat := smooth_dom hr' hk huv h.le h'
  have ha := smooth_lower hr' u h.le h'
  have hb' := smooth_lower hr' v h.le h'
  have hpd := smooth_posDef hr' v h h'
  have hα : 0 < t/r := div_pos h (by exact_mod_cast hr')
  have hα' : t/r ≤ 1 := (div_le_one (by exact_mod_cast hr')).mpr (h'.trans (by exact_mod_cast hr'))
  have hlog := stateLog_bounds A hα hα' ha
  have hlog' := stateLog_bounds B hα hα' hb'
  rw [show 1/(t/r) = r/t by field_simp] at hlog hlog'
  have hm : ((-L:ℝ):ℂ) • (1:M) ≤ ((-log (r/t):ℝ):ℂ) • (1:M) := by
    rw [Matrix.le_iff,← sub_smul,← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))
  have hlo : ((-L:ℝ):ℂ) • (1:M) ≤ stateLog A-stateLog B := by
    simpa using sub_le_sub (hm.trans hlog.1) hlog'.2
  have hhi : stateLog A-stateLog B ≤ (L:ℂ) • (1:M) := by
    simpa [neg_smul] using sub_le_sub hlog.2 (hm.trans hlog'.1)
  obtain ⟨F,hF⟩ := signed_effect hLp hlo hhi
  obtain ⟨hpos,hle,htr⟩ := O2Mat_pos_and_le A B hpd hd
  obtain ⟨G,hG⟩ := normalize hpos hk0 hle
  refine ⟨F,G,fun a b => 1+(2*L*a-L)-κ*b,?_⟩
  intro ρ σ hdom hρ hσ a b hy hz
  have hnear (s z : DensityMatrix r) (hst : Near t s z) : 1-rootFidelity z (f s) ≤ t := by
    have hu : dist (f s) z ≤ (5/4)*√t := coarse hr' h h' hst
    have hv := pow_le_pow_left₀ (show 0 ≤ dist (f s) z from frob_nn _) hu 2
    rw [rootFidelity_symm]
    nlinarith only [(dist_bounds (f s) z).1,hv,sq_sqrt h.le,h]
  obtain ⟨hux,hvy⟩ := hprox ⟨ρ,σ,hdom,hnear x ρ hρ,hnear y σ hσ⟩
  have hA : 1-rootFidelity A ρ ≤ 17*t := after_projection hr' h h' (coarse hr' h h' hρ) hux
  have hB : 1-rootFidelity B σ ≤ 17*t := after_projection hr' h h' (coarse hr' h h' hσ) hvy
  have h₂ : κ * prob σ G ≤ 3 := by
    rw [hG]
    have hbp := binary_povm_transfer σ B hpos hk0 hle
    rw [htr] at hbp
    change 68*κ*t ≤ 1 at hsmall
    nlinarith only [hbp,hsmall,mul_le_mul_of_nonneg_right hB hk0.le]
  have hcorr := correction_error hk hL he' hg hprice (prob_range ρ F).2 h₂ hy hz
  rw [rootFidelity_symm] at hA hB
  have hlin := linearization_bias hr' ρ σ A B hk h h' hdom hd ha hb' hA hB hbud
  have hlin_eq : linearized ρ σ A B = 1+(2*L*prob ρ F-L)-κ*prob σ G := by
    unfold linearized
    rw [hF,hG,Matrix.trace_mul_comm ρ.mat (stateLog A-stateLog B),← O2Mat_trace_re A B hpd σ.mat]
  rw [hlin_eq] at hlin
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (a-prob ρ F)) hLp.le
  have h₁' := mul_le_mul_of_nonneg_left (neg_le_abs (a-prob ρ F)) hLp.le
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (b-prob σ G)) hk0.le
  have h₃' := mul_le_mul_of_nonneg_left (neg_le_abs (b-prob σ G)) hk0.le
  exact abs_le.mpr ⟨by linarith only [hlin,hcorr,h₁',h₃], by linarith only [hlin,hcorr,h₁,h₃',he]⟩
open scoped Classical

lemma pass_bound {I : Type} [Fintype I] (p f : I → ℝ) (A : I → Prop) (u : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (hu : 0 ≤ u)
    (ha : 11/12 ≤ ∑ i, if A i then p i else 0)
    (hs : ∀ i, A i → u ≤ f i) :
    11/12 * u ≤ ∑ i, p i * f i := by
  apply (mul_le_mul_of_nonneg_right ha hu).trans
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi => exact mul_le_mul_of_nonneg_left (hs i hi) (hp i)
  · rw [zero_mul]; exact mul_nonneg (hp i) (hf i)

variable {Q : ℕ} {E : Type} [Fintype E] [DecidableEq E] {j : Fin r × E}
open Batch (Oracle)

/-- A finite BHMT trial with a known effect. Compiling the effect
into a controlled flag is free in the purified query model. -/
structure EffectTrial (j : Fin r × E) (P : Effect r) (γ : ℝ) (price : ℕ) where
  ticket : Batch.Ticket (Oracle r E j)
  circuit : Batch.Calls ticket
  cost : ticket.cost ≤ price
  pos : ∀ u i, 0 ≤ ticket.pmf u i
  norm : ∀ u, ∑ i, ticket.pmf u i = 1
  hit : ∀ (u : Oracle r E j), 11/12 ≤ ∑ i, if RankTwo.good (prob u.state P) γ (ticket.read i)
    then ticket.pmf u i else 0

/-- The adaptive experiment uses two coarse runs and two binary trials.
Both effects and their readout depend only on the two coarse outcomes.
The price bound is worst-case over every such outcome. -/
theorem correction_queries (hr : 2 ≤ r) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 0 ≤ γ) (hprice : 32*(2*radius r κ ε+√κ)*γ ≤ ε)
    (T : HockeyPlugin.Tomographer r E j Q (tolerance r κ ε/64))
    (ht : ∀ (u : Oracle r E j), 11/12 ≤ ∑ i, if Near (tolerance r κ ε) (T.est i) u.state then T.prob u i else 0)
    {B : ℕ} (trial : ∀ P, EffectTrial j P γ B) :
    ∃ (F G : Fin T.size → Fin T.size → Effect r)
      (read : Fin T.size → Fin T.size → ℝ → ℝ → ℝ),
    (∀ i l, Q+Q+(trial (F i l)).ticket.cost+(trial (G i l)).ticket.cost ≤ 2*Q+2*B) ∧
    ∀ u v : Oracle r E j, u.state.mat ≤ (κ:ℂ) • v.state.mat →
      2/3 ≤ ∑ i, T.prob u i * ∑ l, T.prob v l *
        ∑ a, (trial (F i l)).ticket.pmf u a * ∑ b, (trial (G i l)).ticket.pmf v b *
          (if |read i l ((trial (F i l)).ticket.read a) ((trial (G i l)).ticket.read b) -
            entropyD u.state v.state| ≤ ε then 1 else 0) := by
  choose F G read law using fun i l =>
    correction_effects hr hk he he' hg hprice (T.est i) (T.est l)
  refine ⟨F,G,read,?_,?_⟩
  · intro i l
    have := (trial (F i l)).cost
    have := (trial (G i l)).cost
    omega
  intro u v h
  apply (show (2:ℝ)/3 ≤ 11/12*(11/12*(11/12*(11/12*1))) by norm_num).trans
  have hn (P : Effect r) (w : Oracle r E j) (i) : 0 ≤ (trial P).ticket.pmf w i :=
    (trial P).pos w i
  have ht' := T.pos
  apply pass_bound _ _ (fun i => Near (tolerance r κ ε) (T.est i) u.state) _ (T.pos u) _ (by norm_num) (ht u)
  · intro i hi
    apply pass_bound _ _ (fun l => Near (tolerance r κ ε) (T.est l) v.state) _ (T.pos v) _ (by norm_num) (ht v)
    · intro l hl
      apply pass_bound _ _ (fun a => RankTwo.good (prob u.state (F i l)) γ ((trial (F i l)).ticket.read a))
        _ (hn _ u) _ (by norm_num) ((trial (F i l)).hit u)
      · intro a ha
        apply pass_bound _ _ (fun b => RankTwo.good (prob v.state (G i l)) γ ((trial (G i l)).ticket.read b))
          _ (hn _ v) _ (by norm_num) ((trial (G i l)).hit v)
        · intro b hb
          rw [if_pos (law i l u.state v.state h hi hl _ _ ha hb)]
        · intro b; split <;> norm_num
      · intro a; exact sum_nonneg fun b _ => mul_nonneg (hn _ _ _) (by split <;> norm_num)
    · intro l
      exact sum_nonneg fun a _ => mul_nonneg (hn _ _ _)
        (sum_nonneg fun b _ => mul_nonneg (hn _ _ _) (by split <;> norm_num))
  · intro i
    exact sum_nonneg fun l _ => mul_nonneg (ht' _ _)
      (sum_nonneg fun a _ => mul_nonneg (hn _ _ _)
        (sum_nonneg fun b _ => mul_nonneg (hn _ _ _) (by split <;> norm_num)))

/-- An explicit resolution for BHMT (k=7), one forward and one inverse
per iterate. The other cost input Q is the price at tolerance t/64. -/
theorem correction_resolution (hr : 2 ≤ r) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ 32*(2*radius r κ ε+√κ)*(50/(M₀:ℝ)) ≤ ε ∧
      (4:ℝ)*M₀ ≤ 19204*radius r κ ε*√κ/ε := by
  have hb := (tune hr hk he he').1
  let b := radius r κ ε
  change 2 ≤ b at hb
  have hs : 1 ≤ √κ := Real.one_le_sqrt.mpr hk
  have hpos : 0 < b := by linarith
  let m := ⌈1600*(2*b+√κ)/ε⌉₊
  have hm : 1600*(2*b+√κ)/ε ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < 1600*(2*b+√κ)/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hu : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  refine ⟨m, by exact_mod_cast hu, ?_, ?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hu]
    change 32*(2*b+√κ)*50 ≤ ε*m
    linarith only [(div_le_iff₀ he).mp hm]
  · rw [le_div_iff₀ he]
    have h₁ := mul_le_mul_of_nonneg_left hs hpos.le
    have h₂ := mul_le_mul_of_nonneg_right hb (sqrt_nonneg κ)
    have hm'' : (m:ℝ)-1 < 1600*(2*b+√κ)/ε := by linarith
    change 4*(m:ℝ)*ε ≤ 19204*b*√κ
    linarith only [(lt_div_iff₀ he).mp hm'',h₁,h₂,hb,he']
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.LinearizationAlg
