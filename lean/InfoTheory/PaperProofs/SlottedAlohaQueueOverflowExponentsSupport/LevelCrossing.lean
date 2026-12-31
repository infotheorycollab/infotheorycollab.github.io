module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ServiceRoot
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Level crossings of a queue with iid batch arrivals and Bernoulli service.
The downwards crossing has size one. The two possible upward kernels account
for empty and busy slots, respectively. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.ArrivalLaw

open Set Filter Topology

variable (B : ArrivalLaw)

def above (k : ℕ) := ∑' n, if k < n then B.pmf n else 0

def up (c : ℝ) (k : ℕ) := B.above k - c * B.pmf (k+1)

def down (c : ℝ) := c * B.pmf 0

lemma pmf_sum : HasSum B.pmf 1 := by
  have h : Summable B.pmf := by simpa using B.summable_mgf 1 zero_le_one B.one_lt_radius
  exact h.hasSum_iff.mpr B.pmf_tsum_one

lemma above_sum (k : ℕ) :
    HasSum (fun n => if k < n then B.pmf n else 0) (B.above k) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun n => by split <;> simp [B.pmf_nonneg])
    (fun n => by split <;> simp [B.pmf_nonneg]) B.pmf_sum.summable

lemma above_zero : B.above 0 = 1-B.pmf 0 := by
  have hs := B.pmf_sum.sub (B.above_sum 0)
  have he : 1-B.above 0 = B.pmf 0 := by
    rw [← hs.tsum_eq,tsum_eq_single 0]
    · simp
    intro n hn
    simp [Nat.pos_of_ne_zero hn]
  linarith

lemma above_succ (k : ℕ) : B.above (k+1) = B.above k - B.pmf (k+1) := by
  have hs := (B.above_sum k).sub (B.above_sum (k+1))
  have he : B.above k-B.above (k+1) = B.pmf (k+1) := by
    rw [← hs.tsum_eq,tsum_eq_single (k+1)]
    · simp
    intro n hn
    split_ifs <;> (try omega) <;> simp
  linarith

lemma above_nonneg (k : ℕ) : 0 ≤ B.above k :=
  tsum_nonneg fun n => by split <;> simp [B.pmf_nonneg]

lemma above_pos : 0 < B.above 0 := by
  obtain ⟨n,hn,hp⟩ := B.exists_pos_pmf
  have he := (B.above_sum 0).summable.le_tsum n (fun j _ => by split <;> simp [B.pmf_nonneg])
  rw [ite_eq_left (show 0 < n from hn)] at he
  exact hp.trans_le he

lemma up_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (1-c)*B.above k ≤ B.up c k := by
  unfold up
  have h := B.above_nonneg (k+1)
  rw [above_succ] at h
  nlinarith

lemma up_nonneg {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (k : ℕ) :
    0 ≤ B.up c k :=
  (mul_nonneg (sub_nonneg.mpr hc') (B.above_nonneg k)).trans (B.up_le hc k)

lemma down_pos {c : ℝ} (hc : B.mean < c) (hc' : c ≤ 1) :
    0 < B.down c := by
  apply mul_pos (B.mean_pos.trans hc)
  have hs : Summable (fun k : ℕ => (k:ℝ)*B.pmf k) := by
    simpa using B.summable_mgfDeriv 1 zero_le_one B.one_lt_radius
  have h : B.above 0 ≤ B.mean := by
    rw [← B.mean_eq]
    refine Summable.tsum_le_tsum ?_ (B.above_sum 0).summable hs
    intro n
    split
    · next hn => exact le_mul_of_one_le_left (B.pmf_nonneg n) (by exact_mod_cast hn)
    · exact mul_nonneg (Nat.cast_nonneg _) (B.pmf_nonneg n)
  rw [above_zero] at h
  linarith

lemma above_pgf {x : ℝ} (hx : 1 ≤ x) (hr : ↑x < B.radius) :
    HasSum (fun k => B.above k * x^k) (B.slope x) := by
  have hp := zero_lt_one.trans_le hx
  let f := fun n k : ℕ => (if k < n then B.pmf n else 0) * x^k
  have hf (n : ℕ) : HasSum (f n) (B.slopeTerm n x) := by
    have he : ∑ k ∈ Finset.range n, f n k = B.slopeTerm n x := by
      unfold slopeTerm
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by simp [f, Finset.mem_range.mp hk]
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (fun k hk => by simp [f, ← Finset.mem_range, hk])
  have hn : 0 ≤ Function.uncurry f := by
    rintro ⟨n,k⟩
    change 0 ≤ f n k
    unfold f
    split <;> simp [mul_nonneg (B.pmf_nonneg n) (pow_nonneg hp.le k)]
  have h : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun n => (hf n).summable,?_⟩
    simpa only [Function.uncurry_apply_pair,(hf _).tsum_eq] using B.slope_summable hx hr
  have he (k : ℕ) : ∑' n, f n k = B.above k*x^k := (B.above_sum k).mul_right _ |>.tsum_eq
  have hs := ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f p.2 p.1)
    (fun p => hn (p.2,p.1))).mp h.prod_symm).2.hasSum
  have hc := h.tsum_comm (f := f)
  simp only [he,(hf _).tsum_eq] at hs hc
  rw [hc] at hs
  exact hs

lemma up_pgf (c : ℝ) {x : ℝ} (hx : 1 ≤ x) (hr : ↑x < B.radius) :
    HasSum (fun k => B.up c k * x^(k+1)) (B.down c + (B.score c x - c)) := by
  have ht := (B.summable_mgf x (zero_le_one.trans hx) hr).hasSum
  rw [← hasSum_nat_add_iff' 1] at ht
  simp only [Finset.sum_range_one,pow_zero,mul_one] at ht
  have hs := ((B.above_pgf hx hr).mul_right x).sub (ht.mul_left c)
  convert hs using 1
  · funext n; unfold up; ring
  · unfold down score
    change _ = _ - c*(B.mgf x - B.pmf 0)
    linarith [congrArg (fun z : ℝ => z*c) (B.slope_mul hx hr)]


/-- Stationary flow at level n+1, split by pre-slot occupancy 0 and n-k. -/
def Flow (c : ℝ) (p : ℕ → ℝ) :=
  ∀ n : ℕ, B.down c * p (n+1) =
    p 0 * B.above n + ∑ k ∈ Finset.range n, B.up c k * p (n-k)

variable {B} {c : ℝ} {p : ℕ → ℝ}

theorem Flow.weighted (f : B.Flow c p) (x : ℝ) (n : ℕ) :
    B.down c * (p (n+1) * x^(n+1)) =
    p 0 * (B.above n * x^(n+1)) +
      ∑ k ∈ Finset.range n, (B.up c k * x^(k+1)) * (p (n-k) * x^(n-k)) := by
  rw [← mul_assoc, f,add_mul,mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have he : k+1+(n-k) = n+1 := by have := Finset.mem_range.mp hk; omega
  rw [← he,pow_add]
  ring

lemma up_pos {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hb : c < 1 ∨ B.batch) :
    0 < B.up c 0 := by
  rcases hc'.lt_or_eq with h|rfl
  · exact (mul_pos (sub_pos.mpr h) B.above_pos).trans_le (B.up_le hc 0)
  obtain ⟨k,hk,hp⟩ := hb.resolve_left (lt_irrefl _)
  rw [up,one_mul,← above_succ]
  have he := (B.above_sum 1).summable.le_tsum k
    (fun j _ => by split <;> simp [B.pmf_nonneg])
  rw [ite_eq_left (show 1 < k from hk),(B.above_sum _).tsum_eq] at he
  exact hp.trans_le he

theorem Flow.pos (f : B.Flow c p) (hc : B.mean < c) (hc' : c ≤ 1) (hb : c < 1 ∨ B.batch)
    (hn : ∀ n, 0 ≤ p n) (ht : HasSum p 1) : ∀ n, 0 < p n := by
  have hd := B.down_pos hc hc'
  have hp := B.mean_pos.trans hc
  have hu := B.up_nonneg hp hc'
  have h0 : 0 < p 0 := by
    by_contra! h
    have he : ∀ n, p n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero => exact le_antisymm h (hn _)
        | succ n =>
          apply (mul_eq_zero.mp (show B.down c * p (n+1) = 0 from ?_)).resolve_left hd.ne'
          rw [f,ih 0 (by omega),zero_mul,zero_add]
          exact Finset.sum_eq_zero fun k _ => by rw [ih (n-k) (by omega),mul_zero]
    have := ht.tsum_eq
    simp [he] at this
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply pos_of_mul_pos_right _ hd.le
    rw [f]
    cases n with
    | zero => simpa using mul_pos h0 B.above_pos
    | succ n =>
      refine add_pos_of_nonneg_of_pos (mul_nonneg h0.le (B.above_nonneg _)) ?_
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hu _) (hn _))
      refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
      exact mul_pos (up_pos hp hc' hb) ih

def UpperFlow (B : ArrivalLaw) (c : ℝ) (p : ℕ → ℝ) :=
  ∀ n : ℕ, B.down c * p (n+1) ≤
    p 0 * B.above n + ∑ k ∈ Finset.range n, B.up c k * p (n-k)

def LowerFlow (B : ArrivalLaw) (c : ℝ) (p : ℕ → ℝ) :=
  ∀ n : ℕ, (∑ k ∈ Finset.range n, B.up c k * p (n-k)) ≤ B.down c * p (n+1)

lemma weighted_sum (B : ArrivalLaw) (c x : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, B.up c k * p (n-k))*x^(n+1) =
      ∑ k ∈ Finset.range n, (B.up c k * x^(k+1)) * (p (n-k) * x^(n-k)) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have he : k+1+(n-k) = n+1 := by have := Finset.mem_range.mp hk; omega
  rw [← he,pow_add]
  ring

theorem UpperFlow.upper (f : B.UpperFlow c p) (hc : B.mean < c) (hc' : c ≤ 1)
    (h0 : 0 < p 0) {x : ℝ} (hx : 1 < x) (hr : ↑x < B.radius) (hs : B.score c x = c) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, p n*x^n ≤ U := by
  have hd := B.down_pos hc hc'
  have hp := B.mean_pos.trans hc
  have hu := B.up_nonneg hp hc'
  have hx' := zero_lt_one.trans hx
  have ht := B.up_pgf c hx.le hr
  rw [hs,sub_self,add_zero] at ht
  let a := fun k : ℕ => B.above k * x^k * (p 0*x/B.down c)
  let C := fun n => p 0 + ∑ k ∈ Finset.range n, a k
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg
    (mul_nonneg (B.above_nonneg k) (pow_nonneg hx'.le _)) (by positivity)
  have hm : Monotone C := monotone_nat_of_le_succ fun n => by
    simp only [C,Finset.sum_range_succ]
    linarith [ha n]
  have hC (n : ℕ) : 0 < C n := add_pos_of_pos_of_nonneg h0 (Finset.sum_nonneg fun k _ => ha k)
  have hs' : Summable a := (B.above_pgf hx.le hr).summable.mul_right _
  refine ⟨p 0 + ∑' k, a k,add_pos_of_pos_of_nonneg h0 (tsum_nonneg ha),?_⟩
  intro n
  suffices p n * x^n ≤ C n from this.trans
    (add_le_add_right (hs'.sum_le_tsum _ (fun i _ => ha i)) _)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [C]
    | succ n =>
      apply le_of_mul_le_mul_left _ hd
      rw [← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right (f n) (pow_nonneg hx'.le _)) ?_
      rw [add_mul,weighted_sum,mul_assoc]
      have hsum := ht.summable.sum_le_tsum (Finset.range n)
        (fun k _ => mul_nonneg (hu k) (pow_nonneg hx'.le _))
      rw [ht.tsum_eq] at hsum
      have he : C (n+1) = C n + a n := by simp [C,Finset.sum_range_succ,add_assoc]
      rw [he,mul_add,add_comm (B.down c * C n)]
      apply add_le_add
      · apply le_of_eq
        unfold a
        field_simp; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (hC n).le)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        ((ih (n-k) (by omega)).trans (hm (Nat.sub_le n k)))
        (mul_nonneg (hu k) (pow_nonneg hx'.le _))

theorem LowerFlow.lower (f : B.LowerFlow c p) (hc : B.mean < c) (hc' : c ≤ 1)
    (hpos : ∀ n, 0 < p n) {x : ℝ} (hx : 1 < x) (hr : ↑x < B.radius) (hs : c < B.score c x) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, L ≤ p n*x^n := by
  have hd := B.down_pos hc hc'
  have hp := B.mean_pos.trans hc
  have hu := B.up_nonneg hp hc'
  have hx' := zero_lt_one.trans hx
  have ht := (B.up_pgf c hx.le hr).tendsto_sum_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (lt_mem_nhds (lt_add_of_pos_right (B.down c) (sub_pos.mpr hs))))
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.range (N+1)) (fun n => p n*x^n)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let L := p j*x^j
  have hL : 0 < L := mul_pos (hpos j) (pow_pos hx' j)
  refine ⟨L,hL,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ N
    · exact hj n (Finset.mem_range.mpr (by omega))
    cases n with
    | zero => omega
    | succ n =>
      apply le_of_mul_le_mul_left _ hd
      conv_rhs => rw [← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (f n) (pow_nonneg hx'.le _))
      rw [weighted_sum]
      refine le_trans (mul_le_mul_of_nonneg_right (le_of_lt (hN n (by omega))) hL.le) ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih (n-k) (by omega))
        (mul_nonneg (hu k) (pow_nonneg hx'.le _))


def rightTail (p : ℕ → ℝ) (n : ℕ) := ∑' j, if n ≤ j then p j else 0

lemma rightTail_sum (hn : ∀ n, 0 < p n) (ht : HasSum p 1) (n : ℕ) :
    HasSum (fun j => if n ≤ j then p j else 0) (rightTail p n) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun j => by split <;> simp [(hn j).le])
    (fun j => by split <;> simp [(hn j).le]) ht.summable

lemma rightTail_bounds (hn : ∀ n, 0 < p n) (ht : HasSum p 1)
    {r U : ℝ} (hr : 1 < r) (hu : ∀ n : ℕ, p n * r^n ≤ U) (n : ℕ) :
    p n ≤ rightTail p n ∧ rightTail p n * r^n ≤ U*(1-r⁻¹)⁻¹ := by
  have hs := rightTail_sum hn ht n
  constructor
  · have := hs.summable.le_tsum n (fun j _ => by split <;> simp [(hn j).le])
    simpa [hs.tsum_eq] using this
  · rw [← hasSum_nat_add_iff' n] at hs
    have hz : ∑ j ∈ Finset.range n, (if n ≤ j then p j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [not_le.mpr (Finset.mem_range.mp hj)]
    rw [hz,sub_zero] at hs
    have hr' := zero_lt_one.trans hr
    have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hr'.le)
      (inv_lt_one_of_one_lt₀ hr)).mul_left U
    refine hasSum_le ?_ (hs.mul_right (r^n)) hg
    intro j
    simp only [Nat.le_add_left,ite_true,inv_pow,← div_eq_mul_inv]
    rw [le_div_iff₀ (pow_pos hr' j),mul_assoc,← pow_add,add_comm n j]
    exact hu (j+n)

lemma comparison_rate {r U : ℝ} (_hr : 0 < r) (_hU : 0 < U) :
    Tendsto (fun n : ℕ => Real.log r - (n:ℝ)⁻¹*Real.log U) atTop (𝓝 (Real.log r)) := by
  simpa using (tendsto_const_nhds (x := Real.log r)).sub
    (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const (Real.log U))

lemma comparison_iff {r U T : ℝ} (hr : 0 < r) (hU : 0 < U) (hT : 0 < T)
    (n : ℕ) (hn : 0 < n) :
    (Real.log r - (n:ℝ)⁻¹*Real.log U ≤ -((n:ℝ)⁻¹*Real.log T) ↔ T*r^n ≤ U) ∧
    (-((n:ℝ)⁻¹*Real.log T) ≤ Real.log r - (n:ℝ)⁻¹*Real.log U ↔ U ≤ T*r^n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := mul_pos hT (pow_pos hr n)
  rw [← Real.log_le_log_iff h hU,← Real.log_le_log_iff hU h,Real.log_mul hT.ne' (pow_pos hr n).ne',
    Real.log_pow]
  constructor <;> rw [← mul_le_mul_iff_right₀ hp] <;> field_simp <;> constructor <;> intro <;> linarith

theorem sandwich_rate {w : ℕ → ℝ} (f : B.UpperFlow c p) (g : B.LowerFlow c w)
    (hw : ∀ n, 0 < w n) (hwp : ∀ n, w n ≤ p n) (hc : B.mean < c) (hc' : c ≤ 1) (hbranch : c < 1 ∨ B.batch)
    (ht : HasSum p 1)
    {r : ℝ} (hr : 1 < r) (hR : ↑r < B.radius) (he : B.mgf r*(1-c*(1-r⁻¹)) = 1) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (rightTail p n))) atTop (𝓝 (Real.log r)) := by
  have hpos : ∀ n, 0 < p n := fun n => (hw n).trans_le (hwp n)
  have hrp := zero_lt_one.trans hr
  have hg := B.score_identity c hr hR
  rw [he,sub_self,zero_mul] at hg
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right (sub_pos.mpr hr).ne')
  obtain ⟨U,hU',hu⟩ := f.upper hc hc' (hpos 0) hr hR hs
  have hb := rightTail_bounds hpos ht hr hu
  have htail : ∀ n, 0 < rightTail p n := fun n => (hpos n).trans_le (hb n).1
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have hU := mul_pos hU'
      (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)))
    filter_upwards [(comparison_rate hrp hU).eventually (lt_mem_nhds ha),
      eventually_gt_atTop 0] with n h hn
    exact lt_of_lt_of_le h ((comparison_iff hrp hU (htail n) n hn).1.mpr (hb n).2)
  intro b hb'
  have ht' : r < Real.exp b := (Real.log_lt_iff_lt_exp hrp).mp hb'
  obtain ⟨x,hx,hb'',hxR⟩ : ∃ x : ℝ, r < x ∧ x < Real.exp b ∧ ↑x < B.radius := by
    cases hh : B.radius with
    | top =>
      obtain ⟨x,hx,h⟩ := exists_between ht'
      exact ⟨x,hx,h,WithTop.coe_lt_top _⟩
    | coe t =>
      rw [hh,WithTop.coe_lt_coe] at hR
      obtain ⟨x,hx,h⟩ := exists_between (lt_min ht' hR)
      exact ⟨x,hx,h.trans_le (min_le_left _ _),WithTop.coe_lt_coe.mpr (h.trans_le (min_le_right _ _))⟩
  have hxp := hrp.trans hx
  have hscore := B.score_strict_cases hc' hbranch hr.le hx hxR
  rw [hs] at hscore
  obtain ⟨L,hL,hl⟩ := g.lower hc hc' hw (hr.trans hx) hxR hscore
  have hlog := (Real.log_lt_iff_lt_exp hxp).mpr hb''
  filter_upwards [(comparison_rate hxp hL).eventually (gt_mem_nhds hlog),
    eventually_gt_atTop 0] with n h hn
  exact lt_of_le_of_lt ((comparison_iff hxp hL (htail n) n hn).2.mpr
    ((hl n).trans (mul_le_mul_of_nonneg_right (hwp n) (pow_nonneg hxp.le _)) |>.trans (mul_le_mul_of_nonneg_right (hb n).1 (pow_nonneg hxp.le _)))) h

theorem Flow.general_rate (f : B.Flow c p) (hc : B.mean < c) (hc' : c ≤ 1) (hb : c < 1 ∨ B.batch)
    (hn : ∀ n, 0 ≤ p n) (ht : HasSum p 1)
    {r : ℝ} (hr : 1 < r) (hR : ↑r < B.radius) (he : B.mgf r*(1-c*(1-r⁻¹)) = 1) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (rightTail p n))) atTop (𝓝 (Real.log r)) := by
  have hp := f.pos hc hc' hb hn ht
  refine sandwich_rate (fun n => (f n).le : B.UpperFlow c p) ?_ hp (fun _ => le_rfl)
    hc hc' hb ht hr hR he
  intro n
  rw [f]
  exact le_add_of_nonneg_left (mul_nonneg (hn 0) (B.above_nonneg n))

theorem Flow.rate (f : B.Flow c p) (hc : B.mean < c) (hc' : c < 1)
    (hn : ∀ n, 0 ≤ p n) (ht : HasSum p 1)
    {r : ℝ} (hr : 1 < r) (hR : ↑r < B.radius) (he : B.mgf r*(1-c*(1-r⁻¹)) = 1) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (rightTail p n))) atTop (𝓝 (Real.log r)) :=
  f.general_rate hc hc'.le (Or.inl hc') hn ht hr hR he

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.ArrivalLaw
