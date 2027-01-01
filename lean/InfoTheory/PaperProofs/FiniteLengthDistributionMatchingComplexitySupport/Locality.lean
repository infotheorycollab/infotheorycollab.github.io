module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Concentration
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Finset Real Filter

variable {α : Type*} {n k s : ℕ}

def Reads (f : Bits k → α) (S : Finset (Fin k)) :=
  ∀ u v : Bits k, (∀ j ∈ S, u j = v j) → f u = f v

def Local (f : Bits k → Fin n → α) (s : ℕ) := ∀ i, ∃ S : Finset (Fin k),
  S.card ≤ s ∧ Reads (fun u => f u i) S

theorem quantize {f : Bits k → α} {S : Finset (Fin k)} (hr : Reads f S) (a : α) :
    ∃ m : ℕ, out f a = m / (2:ℝ)^S.card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ S) (fun _ => Bool)
  let A := (j : {j // j ∈ S}) → Bool
  let B := (j : {j // j ∉ S}) → Bool
  let g (x : A) := f (e.symm (x, fun _ => false))
  have he (x : A) (y : B) : f (e.symm (x,y)) = g x := by
    apply hr
    intro j hj
    simp [e, Equiv.piEquivPiSubtypeProd, hj]
  let U := univ.filter fun x : A => g x = a
  refine ⟨U.card, ?_⟩
  have hcard : (2:ℝ)^k = 2^S.card * Fintype.card B := by
    have hh : 2^k = 2^S.card * Fintype.card B := by
      simpa [Bits, B] using Fintype.card_congr e
    exact_mod_cast hh
  have hpos : (0:ℝ) < Fintype.card B := by
    have : Nonempty B := ⟨fun _ => false⟩
    positivity
  unfold out
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp_rw [he, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  change (Fintype.card B:ℝ) * (U.card * (1 / (2:ℝ)^k)) = _
  rw [hcard]
  field_simp

variable [Fintype α]

theorem marginal_out (f : Bits k → Fin n → α) (i : Fin n) (a : α) :
    marginal (out f) i a = out (fun u => f u i) a := by
  classical
  unfold marginal
  have h := push_avg f (fun x => if x i = a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, avg, out, sum_div]
  simp [ite_div]

theorem quantize_marginal {f : Bits k → Fin n → α} (hf : Local f s) (i : Fin n) (a : α) :
    ∃ m : ℕ, marginal (out f) i a = m / (2:ℝ)^s := by
  obtain ⟨S,hS,hr⟩ := hf i
  obtain ⟨m,hm⟩ := quantize hr a
  refine ⟨m*2^(s-S.card), ?_⟩
  rw [marginal_out, hm]
  push_cast
  conv_rhs => rhs; rw [show s = S.card + (s-S.card) by omega, pow_add]
  field_simp

def Separated (x d : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ (s m : ℕ), 1 ≤ (2:ℝ)^((s:ℝ)*d) * (|x - m / (2:ℝ)^s| * A)

theorem of_irrational {x : ℝ} (hi : Irrational x) {d : ℝ} (h : ¬LiouvilleWith d x) :
    Separated x d := by
  have he : ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, (1:ℝ)/b^d ≤ |x-a/b| := by
    by_contra! hf
    exact h ⟨1,hf.mono (fun b hb => by
      obtain ⟨a,ha⟩ := hb
      exact ⟨a, by simpa using hi.ne_rational a b, ha⟩)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨(2:ℝ)^((N:ℝ)*d), by positivity, fun s m => ?_⟩
  have h' := hN (2^(s+N)) (by
    have h₁ := Nat.lt_two_pow_self (n := s+N)
    omega) ((m:ℤ) * 2^N)
  push_cast at h'
  rw [pow_add, mul_div_mul_right _ _ (by positivity : (2:ℝ)^N ≠ 0)] at h'
  have hh := (div_le_iff₀ (by positivity)).mp h'
  rw [← pow_add, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
  push_cast at hh
  rw [add_mul, rpow_add (by norm_num : (0:ℝ)<2)] at hh
  linarith only [hh]

theorem of_algebraic {x : ℝ} {F : Polynomial ℤ} (hF : F ≠ 0)
    (hr : Polynomial.eval x (F.map (algebraMap ℤ ℝ)) = 0)
    (hd : 0 < F.natDegree) (hx : ∀ (s m : ℕ), x ≠ m/(2:ℝ)^s) :
    Separated x F.natDegree := by
  by_cases hi : Irrational x
  · obtain ⟨A,hA,h⟩ := Liouville.exists_pos_real_of_irrational_root hi hF hr
    refine ⟨A,hA,fun s m => ?_⟩
    have hb : ((2^s-1:ℕ):ℝ)+1 = 2^s := by
      exact_mod_cast Nat.sub_add_cancel (by exact Nat.two_pow_pos s : 1 ≤ 2^s)
    have he := h m (2^s-1)
    rw [hb, Int.cast_natCast] at he
    rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_natCast, rpow_natCast]
    exact he
  rw [irrational_iff_ne_rational] at hi
  push Not at hi
  obtain ⟨a,b,hb,rfl⟩ := hi
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  refine ⟨|(b:ℝ)|, abs_pos.mpr hb', fun s m => ?_⟩
  have hh : (a:ℝ)/b ≠ m/(2:ℝ)^s := hx s m
  have hn : a*(2:ℤ)^s - m*b ≠ 0 := by
    intro h
    apply hh
    rw [div_eq_div_iff hb' (by positivity)]
    exact_mod_cast sub_eq_zero.mp h
  have h1 : (1:ℝ) ≤ |(a:ℝ)*2^s - m*b| := by
    exact_mod_cast (show (1:ℤ) ≤ |a*2^s - m*b| by
      have := abs_pos.mpr hn
      omega)
  have he : (a:ℝ)*2^s - m*b = (a/(b:ℝ) - m / (2:ℝ)^s) * b * 2^s := by
    field_simp
  rw [he, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^s), mul_comm _ ((2:ℝ)^s)] at h1
  apply h1.trans
  gcongr
  rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_natCast, rpow_natCast]
  exact le_self_pow₀ (one_le_pow₀ (by norm_num)) hd.ne'

theorem separated_bound {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a : α} {d : ℝ} (hsep : Separated (P a) d) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ {n k s : ℕ}, 2 ≤ n → ∀ f : Bits k → Fin n → α, Local f s →
      kl (out f) (joint P n) ≤ c * logb 2 n →
      logb 2 n - logb 2 (logb 2 n) - C ≤ 2*d*s := by
  obtain ⟨A,hA,h⟩ := hsep
  let B := 4*c*log 2*A^2
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨logb 2 B, fun {n k s} hn f hf hkl => ?_⟩
  let r := (2:ℝ)^((s:ℝ)*d)
  have hr : 0 < r := by unfold r; positivity
  have hl (i : Fin n) : 1 ≤ (∑ x, (marginal (out f) i x-P x)^2) * (r*A)^2 := by
    obtain ⟨m,hm⟩ := quantize_marginal hf i a
    have h' : 1 ≤ |marginal (out f) i a-P a| * (r*A) := by
      rw [hm, abs_sub_comm]
      unfold r
      linarith only [h s m]
    have hh := pow_le_pow_left₀ zero_le_one h' 2
    rw [one_pow, mul_pow, sq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun x => (marginal (out f) i x-P x)^2)
        (fun _ _ => sq_nonneg _) (mem_univ a)) (sq_nonneg _))
  have hl' := sum_le_sum (s := univ) fun i _ => hl i
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, ← sum_mul] at hl'
  have hu := hl'.trans (mul_le_mul_of_nonneg_right
    (marginal_error hp hs (out_nonneg f) (out_sum f) hkl) (sq_nonneg _))
  have h₀ : (1:ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < logb 2 n := Real.logb_pos (by norm_num) h₀
  have hu' : (n:ℝ) ≤ B * logb 2 n * r^2 := by
    refine hu.trans_eq ?_
    unfold B logb
    field_simp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hu'
  rw [logb_mul (by positivity) (by positivity), logb_mul hB.ne' hpos.ne', logb_pow] at hlog
  unfold r at hlog
  rw [logb_rpow (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  linarith

/-- A bounded fan-in Boolean output after unrolling shared gates.
Unrolling preserves depth and functional support. -/
inductive Formula (k : ℕ) where
  | const (b : Bool)
  | input (i : Fin k)
  | gate (g : Bool → Bool → Bool) (l r : Formula k)

namespace Formula

def eval (z : Bits k) : Formula k → Bool
  | .const b => b
  | .input i => z i
  | .gate g l r => g (l.eval z) (r.eval z)

def depth : Formula k → ℕ
  | .const _ | .input _ => 0
  | .gate _ l r => max l.depth r.depth + 1

def wires : Formula k → Finset (Fin k)
  | .const _ => ∅
  | .input i => {i}
  | .gate _ l r => l.wires ∪ r.wires

theorem spec (t : Formula k) : t.wires.card ≤ 2^t.depth ∧ Reads (fun z => t.eval z) t.wires := by
  induction t with
  | const b => simp [wires, depth, Reads, eval]
  | input i => simp [wires, depth, Reads, eval]
  | gate g l r ihl ihr =>
    constructor
    · rw [wires, depth, pow_succ]
      have hl := ihl.1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ r.depth))
      have hr := ihr.1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right l.depth _))
      exact (card_union_le _ _).trans (by omega)
    · intro u v h
      rw [wires] at h
      simp only [eval]
      exact congrArg₂ g (ihl.2 u v (fun i hi => h i (mem_union_left _ hi)))
        (ihr.2 u v (fun i hi => h i (mem_union_right _ hi)))
end Formula

def Realized {w : ℕ} (encode : α → Fin w → Bool) (f : Bits k → Fin n → α) (D : ℕ) :=
  ∃ F : Fin n → Fin w → Formula k, (∀ i j, (F i j).depth ≤ D) ∧
    ∀ u i j, (F i j).eval u = encode (f u i) j

omit [Fintype α] in
theorem realized_local {w D : ℕ} {encode : α → Fin w → Bool} (he : Function.Injective encode)
    {f : Bits k → Fin n → α} (h : Realized encode f D) : Local f (w*2^D) := by
  obtain ⟨F,hD,hF⟩ := h
  intro i
  refine ⟨univ.biUnion fun j => (F i j).wires, ?_, ?_⟩
  · apply card_biUnion_le.trans
    have hle (j) := (F i j).spec.1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hD i j))
    simpa using sum_le_sum (s := univ) (fun j _ => hle j)
  · intro u v hv
    apply he
    funext j
    rw [← hF, ← hF]
    exact (F i j).spec.2 u v (fun l hl => hv l (mem_biUnion.mpr ⟨j, mem_univ j, hl⟩))

theorem logb_half {x : ℝ} (hx : 4 ≤ x) : logb 2 x ≤ x/2 := by
  have hp : (0:ℝ) < x := by linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he := log_le_sub_one_of_pos (show 0 < x / 4 by positivity)
  have hh : (1:ℝ)/2 ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  rw [log_div hp.ne' (by norm_num), show log 4 = 2*log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num] at he
  rw [logb, div_le_iff₀ h₂]
  nlinarith

/-- Constants are uniform over all input lengths, matchers and
encodings. w is the bit width of the symbol representation. -/
def Lifting (P : α → ℝ) (d : ℝ) :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (f : Bits k → Fin n → α),
    kl (out f) (joint P n) ≤ c*logb 2 n →
    (∀ s, Local f s →
      (logb 2 n - logb 2 (logb 2 n) - C)/(2*d) ≤ s) ∧
    (∀ (w D : ℕ) (encode : α → Fin w → Bool), 0 < w → Function.Injective encode →
      Realized encode f D →
      logb 2 (logb 2 n) - logb 2 (2*d) - logb 2 (4*w) ≤ D)

theorem lift_noninjective {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a : α} {d : ℝ} (hd : 0 < d) (hsep : Separated (P a) d) : Lifting P d := by
  intro c hc
  obtain ⟨C,hC⟩ := separated_bound hp hs hsep hc
  refine ⟨C, ?_⟩
  have hlim := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (eventually_ge_atTop 4),
    hlim.eventually (eventually_ge_atTop (4*C))] with n hn hl hu
  change 4 ≤ logb 2 n at hl
  change 4*C ≤ logb 2 n at hu
  intro k f hf
  constructor
  · exact fun s h => (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact hC hn f h hf)
  intro w D encode hw he hD
  have hd' := hC hn f (realized_local he hD) hf
  have hineq : logb 2 n ≤ (2*d) * (4*w) * (2:ℝ)^D := by
    push_cast at hd'
    linarith [logb_half hl]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) hineq
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_self_eq_one (by norm_num)] at hlog
  linarith

theorem algebraic_locality {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a : α} {F : Polynomial ℤ} (hF : F ≠ 0)
    (hr : Polynomial.eval (P a) (F.map (algebraMap ℤ ℝ)) = 0)
    (hd : 0 < F.natDegree) (hx : ∀ (s m : ℕ), P a ≠ m/(2:ℝ)^s) :
    Lifting P F.natDegree :=
  lift_noninjective hp hs (by positivity) (of_algebraic hF hr hd hx)

/-- The exponent bound says that for any strictly greater exponent
there is no constant factor with infinitely many good approximations. -/
theorem irrational_locality {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a : α} (hi : Irrational (P a)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hb : ∀ p > μ, ¬ LiouvilleWith p (P a)) {ε : ℝ} (hε : 0 < ε) : Lifting P (μ+ε) :=
  lift_noninjective hp hs (by positivity) (of_irrational hi (hb _ (by linarith)))

open MeasureTheory in
theorem typical_separation {μ : Measure ℝ} (hμ : μ ≪ volume) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → Separated x (2+ε) := by
  have hi : ∀ᵐ x : ℝ, Irrational x := by
    rw [ae_iff]
    simpa [Irrational, Set.range] using (Set.countable_range (fun q : ℚ => (q:ℝ))).measure_zero
      (volume : Measure ℝ)
  apply Filter.Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hμ)
  filter_upwards [hi, ae_not_liouvilleWith] with x hx h
  exact fun ε hε => of_irrational hx (h _ (by linarith))

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Finset Real Filter

theorem exponent_two {x : ℝ} (hx : Irrational x) : LiouvilleWith 2 x := by
  refine ⟨1,frequently_atTop.mpr ?_⟩
  intro N
  let d (k : ℕ) := |(k:ℝ)*x-round ((k:ℝ)*x)|
  have h₀ (k : ℕ) (hk : 0 < k) : x ≠ (round ((k:ℝ)*x):ℝ)/k := by
    simpa using hx.ne_rat ((round ((k:ℝ)*x):ℚ)/k)
  have hd (k : ℕ) (hk : 0 < k) : 0 < d k := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr fun he => h₀ k hk ((eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans he))
  obtain ⟨i,hi,hmin⟩ := (Icc 1 (N+1)).exists_min_image d ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have hi' := hd i (mem_Icc.mp hi).1
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d i)
  have hn' : 0 < n := by exact_mod_cast (one_div_pos.mpr hi').trans hn
  obtain ⟨k,hk,hkn,hk'⟩ := Real.exists_nat_abs_mul_sub_round_le x hn'
  have ht : 1/((n:ℝ)+1) < d i := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hi'] at hn
    linarith
  have hh : N ≤ k := by
    by_contra! h
    exact (hk'.trans_lt ht).not_ge (hmin k (mem_Icc.mpr ⟨hk,by omega⟩))
  refine ⟨k,hh,round ((k:ℝ)*x),h₀ k hk,?_⟩
  have hv : (k:ℝ) ≤ n := by exact_mod_cast hkn
  rw [Real.rpow_two,← mul_lt_mul_iff_right₀ (show 0 < (k:ℝ) by positivity)]
  rw [←abs_of_pos (show 0 < (k:ℝ) by positivity),←abs_mul,abs_of_pos (show 0 < (k:ℝ) by positivity),
    mul_sub,mul_div_cancel₀ _ (by positivity)]
  apply lt_of_le_of_lt hk'
  field_simp
  linarith

open MeasureTheory

def chart {ι : Type*} [Fintype ι] (x : ι → ℝ) : Option ι → ℝ
  | none => 1-∑ i, x i
  | some i => x i

/-- Lebesgue measure in the M−1 free coordinates of the simplex. -/
theorem simplex {ι : Type*} [Fintype ι] (i : ι) :
    ∀ᵐ x : ι → ℝ ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))),
      (∀ a, 0 < x a) → ∑ a, x a < 1 →
      Irrational (x i) ∧ IsGreatest {p | LiouvilleWith p (x i)} 2 ∧
      ∀ ε : ℝ, 0 < ε → Lifting (chart x) (2+ε) := by
  have hi : ∀ᵐ x : ℝ, Irrational x := by
    rw [ae_iff]
    simpa [Irrational,Set.range] using (Set.countable_range (fun q : ℚ => (q:ℝ))).measure_zero
      (volume : Measure ℝ)
  have hm := Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure ℝ)) i
  filter_upwards [hm.ae hi,hm.ae ae_not_liouvilleWith] with x hx ht
  intro hp hs
  change Irrational (x i) at hx
  change ∀ p > (2:ℝ), ¬LiouvilleWith p (x i) at ht
  refine ⟨hx,⟨exponent_two hx,fun p h => le_of_not_gt (fun he => ht p he h)⟩,?_⟩
  intro ε hε
  have h₀ : ∀ a, 0 < chart x a := by
    rintro (_|a)
    · exact sub_pos.mpr hs
    exact hp a
  have h₁ : ∑ a, chart x a = 1 := by rw [Fintype.sum_option];simp [chart]
  exact irrational_locality h₀ h₁ (a := some i) hx (by norm_num : (0:ℝ) ≤ 2) ht hε

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Sampler

open Finset

abbrev Alphabet := Fin 3
abbrev Source (n : ℕ) := Fin n → Bool × Bool
abbrev Wire (n : ℕ) := Fin n × Bool

def sample (u : Bool × Bool) : Alphabet :=
  if u.1 then if u.2 then 2 else 1 else 0

def code (a : Alphabet) : Bool × Bool := (decide (a ≠ 0), decide (a = 2))

def logTwo (x : ℝ) := Real.log x / Real.log 2
def target (a : Alphabet) : ℝ := if a = 0 then 1/2 else 1/4
def info (a : Alphabet) := -logTwo (target a)
def entropy := ∑ a, target a * info a
def variance := ∑ a, target a * (info a - entropy)^2

theorem target_parameters :
    (∑ a, target a) = 1 ∧ (∀ a, a ≠ 0 → target a < target 0) ∧ variance = 1/4 := by
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have h₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  refine ⟨by norm_num [target, Fin.sum_univ_succ], ?_, ?_⟩
  · intro a ha
    norm_num [target, ha]
  · norm_num [variance, entropy, info, target, logTwo, Fin.sum_univ_succ,
      one_div, Real.log_inv, h₄]
    simp only [one_div, Real.log_inv, h₄]
    field_simp
    ring

variable {n : ℕ}

def sampler (u : Source n) (i : Fin n) := sample (u i)

theorem sample_mass (a : Alphabet) :
    (∑ b : Bool × Bool, if sample b = a then (1:ℝ)/4 else 0) = target a := by
  fin_cases a <;> norm_num [Fintype.sum_prod_type, sample, target]

def mass (x : Fin n → Alphabet) : ℝ := by
  classical
  exact ∑ u : Source n, if sampler u = x then (1:ℝ)/Fintype.card (Source n) else 0

theorem sampler_mass (x : Fin n → Alphabet) :
    mass x = ∏ i, target (x i) := by
  classical
  unfold mass
  simp_rw [← sample_mass]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : sampler u = x
  · have ha (i : Fin n) : sample (u i) = x i := congrFun h i
    simp [ha, h, Source]
  · have hex : ∃ i, sample (u i) ≠ x i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hex
    rw [ite_eq_right h, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem divergence_zero (n : ℕ) :
    (∑ x : Fin n → Alphabet, mass x * logTwo (mass x / ∏ i, target (x i))) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  rw [← sampler_mass]
  by_cases h : mass x = 0
  · simp [h]
  · simp [div_self h, logTwo]

theorem noninjective (n : ℕ) (hn : 0 < n) :
    ¬ Function.Injective (sampler (n := n)) := by
  intro h
  have he : (fun _ : Fin n => (false,false)) = (fun _ => (false,true)) := h rfl
  exact Bool.false_ne_true (congrArg Prod.snd (congrFun he ⟨0, hn⟩))

/-- A paired presentation of 2n binary inputs. -/
def readWire (u : Source n) (j : Wire n) : Bool :=
  if j.2 then (u j.1).2 else (u j.1).1

theorem input_count (n : ℕ) : Fintype.card (Wire n) = 2*n := by
  simp [Nat.mul_comm]

inductive Gate (n : ℕ)
  | tap (w : Wire n)
  | and2 (left right : Gate n)

def Gate.eval (u : Source n) : Gate n → Bool
  | .tap w => readWire u w
  | .and2 l r => l.eval u && r.eval u

def Gate.depth : Gate n → ℕ
  | .tap _ => 0
  | .and2 l r => max l.depth r.depth + 1

def circuit (i : Fin n) : Gate n × Gate n :=
  (.tap (i,false), .and2 (.tap (i,false)) (.tap (i,true)))

theorem depth_one (i : Fin n) :
    max (circuit i).1.depth (circuit i).2.depth = 1 ∧
    ∀ u : Source n, ((circuit i).1.eval u, (circuit i).2.eval u) = code (sampler u i) := by
  refine ⟨rfl, fun u => ?_⟩
  rcases h : u i with ⟨a,b⟩

  cases a <;> cases b <;> simp [circuit, Gate.eval, readWire, code, sampler, sample, h]

def depends (i : Fin n) (j : Wire n) : Prop :=
  ∃ u v : Source n, (∀ w, w ≠ j → readWire u w = readWire v w) ∧ sampler u i ≠ sampler v i

theorem depends_iff (i : Fin n) (j : Wire n) : depends i j ↔ j.1 = i := by
  rcases j with ⟨k,b⟩
  constructor
  · rintro ⟨u,v,h,hne⟩
    by_contra hn
    have h0 := h (i,false) (by simp [Ne.symm hn])
    have h1 := h (i,true) (by simp [Ne.symm hn])
    exact hne (congrArg sample (Prod.ext h0 h1))
  · change k = i → _
    rintro rfl
    refine ⟨fun _ => (true,false),
      fun l => if l = k then (b,b) else (true,false), ?_, ?_⟩
    · rintro ⟨j,c⟩ hw
      cases b <;> cases c <;> by_cases hj : j = k <;> simp_all [readWire]
    · cases b <;> simp [sampler, sample]

open scoped Classical in
theorem locality (i : Fin n) : #(univ.filter (depends i)) = 2 := by
  have he : univ.filter (depends i) = {(i,false),(i,true)} := by
    ext ⟨k,b⟩
    cases b <;> simp [depends_iff]
  simp [he]

open scoped Classical in
theorem fanout (j : Wire n) : #(univ.filter fun i => depends i j) = 1 := by
  have he : (univ.filter fun i => depends i j) = {j.1} := by
    ext i
    simp [depends_iff, eq_comm]
  simp [he]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Sampler
end
