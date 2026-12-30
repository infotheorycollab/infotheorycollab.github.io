module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Assembly
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Primal
/-! # Asymptotic choice of Hadamard orders and column counts -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Signs
open Line

def DenseOrders := ∃ φ : ℝ → ℕ, (∀ᶠ x in atTop, Had (φ x) ∧ φ x ≤ x) ∧
    Tendsto (fun x => (φ x:ℝ)/x) atTop (𝓝 1)
def Dyadic := ∀ k : ℕ, Had (2^k)
def target (a d s : ℝ) := 4*s^2 - (d-12*a)*s
variable {a d : ℝ} {N n R P : ℕ}

theorem ratio {g : ℝ → ℕ} {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : Tendsto (fun s => f s / s) atTop (𝓝 b))
    (hg : Tendsto (fun x => (g x:ℝ)/x) atTop (𝓝 1)) :
    Tendsto f atTop atTop ∧ Tendsto (fun s => (g (f s):ℝ)/s) atTop (𝓝 b) := by
  have ht : Tendsto f atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_id.const_mul_atTop (half_pos hb))
    filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self hb)),eventually_gt_atTop 0] with s hs hp
    exact ((lt_div_iff₀ hp).mp hs).le
  refine ⟨ht,?_⟩
  have h := (hg.comp ht).mul hf
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with s hs
  exact div_mul_div_cancel₀ hs.ne'

theorem length_limits (hD : DenseOrders) (ha : 0 < a) (ha' : a ≤ 1/10)
    (hn : 0 < n) (hp : 0 < P) :
    ∃ B K u : ℝ → ℕ,
      Tendsto (fun s => n*(B s:ℝ)/s) atTop (𝓝 a) ∧
      Tendsto (fun s => ((u s * P:ℕ):ℝ)/s) atTop (𝓝 (4*n/a-4)) ∧
      Tendsto (fun s => (K s:ℝ)*(B s:ℝ)/s^2) atTop (𝓝 4) ∧
      Tendsto (fun s => (K s:ℝ)/s^2) atTop (𝓝 0) ∧
      (∀ᶠ s in atTop, Had (B s) ∧ Had (K s) ∧ n*(B s:ℝ)/s ≤ a ∧
        (K s:ℝ)*(B s:ℝ) ≤ 4*s^2-8*s ∧ (u s*P:ℕ) ≤ (K s:ℝ)-4*s) := by
  obtain ⟨φ,hφ,hφ'⟩ := hD
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : 0 < 4*(n:ℝ)/a-4 := by rw [sub_pos,lt_div_iff₀ ha];linarith
  let f (s : ℝ) := a*s/n
  let g (s : ℝ) := 4*n/a*(s-2)
  let B (s : ℝ) := φ (f s)
  let K (s : ℝ) := φ (g s)
  let z (s : ℝ) := ((K s:ℝ)-4*s)/P
  let u (s : ℝ) := ⌊z s⌋₊
  have hf : Tendsto (fun s => f s/s) atTop (𝓝 (a/n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold f; field_simp
  have hg : Tendsto (fun s => g s/s) atTop (𝓝 (4*n/a)) := by
    have hh := (show Tendsto (fun s : ℝ => (2:ℝ)/s) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).const_sub 1
    have ht := hh.const_mul (4*n/a)
    rw [sub_zero,mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold g; field_simp
  obtain ⟨hf',hb⟩ := ratio (f := f) (by positivity) hf hφ'
  obtain ⟨hg',hk⟩ := ratio (f := g) (by positivity) hg hφ'
  have hz : Tendsto (fun s => z s/s) atTop (𝓝 ((4*n/a-4)/P)) := by
    apply ((hk.sub_const 4).div_const P).congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold z K;field_simp
  obtain ⟨hz',hu⟩ := ratio (f := z) (by positivity) hz tendsto_nat_floor_div_atTop
  refine ⟨B,K,u,?_,?_,?_,?_,?_⟩
  · simpa only [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] using!
      hb.const_mul (n:ℝ)
  · have h := hu.mul_const (P:ℝ)
    rw [div_mul_cancel₀ _ (by positivity)] at h
    simpa only [Nat.cast_mul,div_mul_eq_mul_div] using! h
  · have h := hk.mul hb
    rw [show 4*n/a*(a/n) = 4 by field_simp] at h
    simpa only [div_mul_div_comm,sq] using! h
  · simpa only [div_div,sq] using! hk.div_atTop (g := id) tendsto_id
  · filter_upwards [hf'.eventually hφ,hg'.eventually hφ,hz'.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 2] with s hb hk hz hs
    have hB : (B s:ℝ) ≤ a*s/n := hb.2
    have hK : (K s:ℝ) ≤ 4*n/a*(s-2) := hk.2
    have hs' : 0 < s := by linarith
    refine ⟨hb.1,hk.1,?_,?_,?_⟩
    · rw [div_le_iff₀ hs',mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hB
    · apply (mul_le_mul hK hB (by positivity) (by positivity)).trans
      apply le_of_eq
      field_simp;ring
    · rw [Nat.cast_mul]
      exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le hz.le)

theorem choose_q (ha : 0 < a) :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, (∃ k : ℕ, 0 < k ∧ q = 2^k) ∧
      3*(q:ℝ) ≤ a*s ∧ 2*s^2 < (q:ℝ)^3 ∧ (a/8)^2*s^2 ≤ (q:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop (2/(a/8)^3),eventually_gt_atTop (1/(a/8))] with s hs hs'
  have hp : 0 < s := lt_trans (by positivity) hs
  have he := (div_lt_iff₀ (by positivity)).mp hs'
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near he.le (show (1:ℝ)<2 by norm_num)
  refine ⟨2^(k+1),⟨_,Nat.succ_pos _,rfl⟩,?_,?_,?_⟩
  · push_cast
    rw [pow_succ]
    linarith
  · push_cast
    have h1 := (div_lt_iff₀ (by positivity)).mp hs
    apply lt_trans _ (pow_lt_pow_left₀ hk' (by positivity) (by norm_num : 3 ≠ 0))
    linarith only [mul_lt_mul_of_pos_right h1 (show 0 < s^2 by positivity)]
  · push_cast
    rw [← mul_pow,mul_comm]
    exact pow_le_pow_left₀ (by positivity) hk'.le _

theorem sizes (hD : DenseOrders) (hY : Dyadic) (ha : 0 < a) (ha' : a ≤ 1/10)
    (hd : d ≤ 4) (hn : 0 < n) (hc : CellBound n a d) :
    ∀ᶠ s : ℝ in atTop, ∀ t : ℕ, s^2 = t → Works t ⌈target a d s⌉₊ := by
  obtain ⟨R,P,G,hR,hP,hg,h⟩ := hc
  obtain ⟨B,K,u,hb,hu,hbk,hk,he⟩ := length_limits hD ha ha' hn hP
  let ε := (a/8)^2/2
  have hε : 0 < ε := by unfold ε;positivity
  have hu' := hu.eventually (Metric.ball_mem_nhds _ ha)
  have hb' := hb.eventually (lt_mem_nhds (sub_lt_self a
    (show 0 < a/R by positivity)))
  have hbk' := (hbk.sub hk).eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [he,hu',hb',hbk',choose_q ha,eventually_gt_atTop 2,
      eventually_gt_atTop ((1-(d-12*a))/ε)] with s hs hfit hw hclose hq hs2 hl
  obtain ⟨hB,hK,hB',hk',hu''⟩ := hs
  obtain ⟨q,hpow,hqs,hq3,hq2⟩ := hq
  have hs' : 0 < s := by linarith
  have hhn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hε' : ε < 1 := by unfold ε;nlinarith
  have hf : (4-ε)*s^2 < (K s:ℝ)*B s-K s := by
    change 4-0-ε < (K s:ℝ)*B s/s^2 - (K s:ℝ)/s^2 at hclose
    rw [sub_zero,← sub_div,lt_div_iff₀ (by positivity)] at hclose
    exact hclose
  have ht : (B s:ℝ) ≤ s := by
    have h1 := (div_le_iff₀ hs').mp hB'
    nlinarith [Nat.cast_nonneg (α := ℝ) (B s)]
  have ha2 : 2 ≤ a*s := by
    have h1 := hq3
    have hqh : (1:ℝ) ≤ q := by
      obtain ⟨k,hk,rfl⟩ := hpow
      exact_mod_cast (show 1 ≤ 2^k from Nat.one_le_pow _ _ (by decide))
    linarith
  intro t hst
  have hwork : 2*t + B s < K s*B s := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    rw [← hst]
    nlinarith [mul_lt_mul_of_pos_right hε' (show 0 < s^2 by positivity),
      Nat.cast_nonneg (α := ℝ) (K s)]
  have hy : Had q := by obtain ⟨k,_,rfl⟩ := hpow;exact hY k
  have hq' : 2*t < q^3 := by rw [hst] at hq3;exact_mod_cast hq3
  have hr := Nat.le_ceil (target a d s)
  have hpos : 0 ≤ target a d s := by
    unfold target;nlinarith [mul_le_mul_of_nonneg_right hd hs'.le]
  have hb1 := hB.1
  have hlen : K s*(B s-1)+u s*P ≤ ⌈target a d s⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ B s from hb1),Nat.cast_one]
    rw [Nat.cast_mul] at hu''
    unfold target at hr ⊢
    nlinarith [mul_le_mul_of_nonneg_right hd hs'.le]
  apply assemble hB hK hwork hy hpow hq' hs' ha hd ha2 hqs hn hR hP
    (le_of_lt hw) hB' _ hu'' hg h _ hlen
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sub hlen,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hb1,Nat.cast_one,Nat.cast_pow]
    have hu1 := Nat.ceil_lt_add_one hpos
    have hx := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hl) hs'
    unfold target at hu1 ⊢
    rw [show (a/8)^2 = ε * 2 by unfold ε;ring] at hq2
    nlinarith [Nat.cast_nonneg (α := ℝ) (u s*P)]
  · exact (Metric.mem_ball.mp hfit).le.trans_eq (by rfl)
  · rw [← hst];exact hr

theorem unit (hD : DenseOrders) (hY : Dyadic) (hN : 10 ≤ N) :
    ∀ᶠ t : ℕ in atTop, Works t ⌈4*(t:ℝ)-(D N-12/N)*√t⌉₊ := by
  have hp : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have ha : 0 < 1/(N:ℝ) := by positivity
  have ha' : 1/(N:ℝ) ≤ 1/10 := by gcongr
  have hw : ((N^2:ℕ):ℝ)*(1/N)^2=1 := by push_cast;field_simp
  have hm : 0 < N^2 := by nlinarith
  have hd := sdp_max hN
  obtain ⟨n,⟨v⟩⟩ := design hN hd
  let k := 2*n+1
  have hk : 2*n+1 < 2^k := Nat.lt_two_pow_self
  have hk' : 2 ≤ 2^k := by omega
  have hbig : 4*n/(1/(N:ℝ)) ≤ 2*(1/N)*((2^k-1)*N^2:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_pow (m := N)]
    have h1 : 2*(n:ℝ) ≤ ((2^k-1:ℕ):ℝ) := by exact_mod_cast (show 2*n ≤ 2^k-1 by omega)
    field_simp
    linarith
  have h := v.cell_bound hm (hY k) ha ha' hw hd.1.2 hk' hbig
  have he := sizes hD hY ha ha' hd.1.2 (lt_trans Nat.one_pos v.hn) h
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually he] with t ht
  simpa only [Function.comp_apply,target,Real.sq_sqrt (Nat.cast_nonneg t),
    show (12:ℝ)*(1/N) = 12/N by ring] using ht t (Real.sq_sqrt (Nat.cast_nonneg t))
