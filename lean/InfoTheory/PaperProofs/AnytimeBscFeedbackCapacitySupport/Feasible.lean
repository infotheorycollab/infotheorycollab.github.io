import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Service
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Prefix

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter
noncomputable section

def tilted (γ : ℝ) (n : ℕ) : Weights (Command n) :=
  ⟨fun u => match u with
    | none => (2 : ℝ)^((1+γ)*n)
    | some _ => 1,
   fun u => by cases u <;> simp <;> positivity⟩

lemma rival_tilted (γ : ℝ) (n : ℕ) {η : ℝ} (h : (1+γ)*η = 1) :
    rival η none (tilted γ n) = 1 ∧
    (∀ i, rival η (some i) (tilted γ n) ≤ (2 : ℝ)^((n : ℝ)+1)) ∧
    rival 1 none (tilted γ n) = (2 : ℝ)^(-γ*n) := by
  have hnone (a : ℝ) : rival a none (tilted γ n) =
      (2 : ℝ)^((n : ℝ) + -(1+γ)*n*a) := by
    let f := fun v : Command n => ((tilted γ n).val v / (tilted γ n).val none)^a
    have hq := Finset.add_sum_erase Finset.univ f (Finset.mem_univ none)
    rw [Fintype.sum_option] at hq
    change (∑ v ∈ Finset.univ.erase none, f v) = _
    rw [add_left_cancel hq]
    simp only [f,tilted,one_div,← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Finset.sum_const,Finset.card_univ,
      Packet,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hnone, show (n : ℝ) + -(1+γ)*n*η = 0 by linarith [congrArg (fun z : ℝ => z*n) h],
      Real.rpow_zero]
  · refine le_trans (Finset.sum_le_univ_sum_of_nonneg (fun j => Real.rpow_nonneg
        (div_nonneg ((tilted γ n).property j).le ((tilted γ n).property (some i) ).le) η)) ?_
    rw [Fintype.sum_option]
    simp only [tilted, div_one,Real.one_rpow,Finset.sum_const,Finset.card_univ,
      Packet,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (1+γ)*(n : ℝ)*η = n by linarith [congrArg (fun z : ℝ => z*n) h],
      Real.rpow_add (by norm_num),Real.rpow_one,Real.rpow_natCast]
    push_cast
    linarith
  · rw [hnone]; exact le_antisymm
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

def thresholds (n : ℕ) (a b : ℝ) : Command n → ℝ
  | none => b
  | some _ => a

lemma initially_active {γ a b : ℝ} {n : ℕ} (hg : 0 ≤ γ) (ha : 0 < a)
    (hb : γ * n < b) : ¬packetStop (thresholds n a b) (tilted γ n) := by
  rintro ⟨u, hu⟩
  cases u with
  | none =>
    have hr := (rival_tilted γ n (η := 1 / (1+γ)) (by field_simp; try ring)).2.2
    rw [thresholds,hr,log2_two_rpow] at hu
    linarith
  | some i =>
    have hr : 1 ≤ rival 1 (some i) (tilted γ n) := by
      have hm : (none : Command n) ∈ Finset.univ.erase (some i) := by simp
      refine le_trans ?_ (Finset.single_le_sum (f := fun v =>
        ((tilted γ n).val v / (tilted γ n).val (some i))^(1 : ℝ))
        (fun v _ => Real.rpow_nonneg (div_nonneg ((tilted γ n).property v).le
          ((tilted γ n).property _).le) _) hm)
      simp only [tilted,div_one,Real.rpow_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    have hh := log2_le_log2 one_pos hr
    rw [log2_one] at hh
    rw [thresholds] at hu
    linarith

lemma packet_service {q ρ s t γ a b A D : ℝ} {k : ℕ}
    (hq : 0 < q) (hq' : q < 1/2)
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) (hsρ : s ≤ ρ)
    (ht : 0 < t) (he : t < E_cut q ρ s) (hg : 0 ≤ γ) (hgη : (1+γ)*(s/ρ) = 1)
    (ha : ell_bsc q ≤ a) (hb : ell_bsc q ≤ b) (hba : γ * ((k : ℝ)+1) < b)
    (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hsmall :
      let m := (k : ℝ)+1
      let l := lambda2_bsc q t
      let g := (2 : ℝ)^(-γ*m)
      let P := momentCoeff s l (ell_bsc q) b
      let U := momentCoeff s l (ell_bsc q) a * (2 : ℝ)^((m+1)*ρ)
      (D⁻¹ + A*(2 : ℝ)^(γ*m-b))*P + (A⁻¹ + D*(2 : ℝ)^(-a))*U ≤ 1/2) :
    ∃ (X : Type) (p : Round k X) (c : ℝ), 0 < c ∧ p.Valid q A D c ((2 : ℝ)^(-t)) := by
  let m := (k : ℝ)+1
  let g := (2 : ℝ)^(-γ*m)
  let l := lambda2_bsc q t
  let P := momentCoeff s l (ell_bsc q) b
  let U := momentCoeff s l (ell_bsc q) a * (2 : ℝ)^((m+1)*ρ)
  let B := thresholds (k+1) U P
  let T := thresholds (k+1) a b
  let cut := fun w : Weights (Command (k+1)) => greedyCut (fun i => w.val i ^ (s/ρ))
  have hh (u : Command (k+1)) : ell_bsc q ≤ T u := by cases u; exact hb; exact ha
  have hm (u) (w) := packet_mgf hq hq' hρ hs hs1 hsρ ht he T hh cut
    (fun v => prop_greedy _ (fun i => Real.rpow_pos_of_pos (v.property i) _)) u w
  let r : ChannelRound (Command (k+1)) := ⟨q,hq,hq',cut,T,t,ht,fun u w => ⟨_,hm u w⟩⟩
  let π : Active r := ⟨tilted γ (k+1), initially_active hg ((ell_bsc_pos hq hq').trans_le ha)
    (by push_cast; exact hba)⟩
  have hv (i) : π.val.val (some i) = 1 := rfl
  have hg0 : 0 < g := by unfold g; positivity
  have hg1 : g ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold m; positivity))
  have hπ0 : π.val.val none = (2 : ℝ)^((1+γ)*m) := by
    change (2 : ℝ)^((1+γ)*((k+1 : ℕ) : ℝ)) = _
    push_cast; rfl
  have hn : π.val.val none*g = (2 : ℝ)^(k+1 : ℕ) := by
    rw [hπ0]
    unfold g m
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    push_cast
    congr 1; ring
  have hbound (u) : PacketMomentLE r.q r.t r.hq r.hq' r.threshold r.cut u π.val (B u) := by
    intro n
    refine (hm u π.val n).trans ?_
    obtain ⟨hnone, hsome, _⟩ := rival_tilted γ (k+1) hgη
    change rival (s/ρ) none π.val = _ at hnone
    cases u with
    | none =>
      rw [hnone,Real.one_rpow,max_self,mul_one]
      exact le_rfl
    | some i =>
      have hpos : 0 < momentCoeff s l (ell_bsc q) a := by
        obtain ⟨hD',hls,hsl⟩ := lem_root_order_b hq hq' hρ hs hs1 ht he
        have h := (lambda2_spec hq hq' ht hD').1.1
        have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ)<2)
          (mul_neg_of_neg_of_pos (by unfold l; linarith : -(1-s-l)<0) (ell_bsc_pos hq hq'))
        exact mul_pos (div_pos (by positivity) (sub_pos.mpr hr)) (by positivity)
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hpos.le
      · exact Real.one_le_rpow (by norm_num) (by unfold m; positivity)
      have hh' := Real.rpow_le_rpow (rival_pos _ _ _).le (hsome i) hρ.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh'
      push_cast at hh'
      exact hh'
  have htotal : (∑ u, π.val.val u * budget A D g T u * B u) ≤ (2 : ℝ)^k := by
    rw [Fintype.sum_option]
    have hpop : π.val.val none * budget A D g T none =
        (2 : ℝ)^(k+1 : ℕ) * (D⁻¹ + A*(2 : ℝ)^(γ*m-b)) := by
      change π.val.val none * (g*D⁻¹ + A*(2 : ℝ)^(-b)) = _
      rw [← hn, ← show g*(2 : ℝ)^(γ*m-b) = (2 : ℝ)^(-b) by
          unfold g; rw [← Real.rpow_add (by norm_num)]; congr 1; ring] <;> ring
    rw [hpop]
    change _ + (∑ _i : Packet (k+1), (1 : ℝ)*(A⁻¹ + D*(2 : ℝ)^(-a))*U) ≤ _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,one_mul]
    push_cast
    change (D⁻¹ + A*(2 : ℝ)^(γ*m-b))*P + (A⁻¹ + D*(2 : ℝ)^(-a))*U ≤ 1/2 at hsmall
    change _ * P + _ ≤ _
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (2 : ℝ)^k)]
  exact ⟨_, valid_of_budget hg0 hg1 hA hD r π hn hv B hbound htotal⟩

private lemma large_k {m : ℝ} (hm : 0 < m) (b : ℝ) :
    ∀ᶠ k : ℕ in atTop, b < m*k := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b/m)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (div_lt_iff₀' hm).mp (hn.trans_le (Nat.cast_le.mpr hk))

private lemma small_k {m : ℝ} (hm : m < 0) (b : ℝ) :
    ∀ᶠ k : ℕ in atTop, (2 : ℝ)^(m*k+b) ≤ 1/8 := by
  filter_upwards [large_k (neg_pos.mpr hm) (b+3)] with k hk
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith : m*k+b ≤ -3)).trans ?_
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma cost_small {x y a b γ s l d ρ : ℝ}
    (h1 : -x+ρ+l*a < 0) (h2 : y-a+ρ+l*a < 0)
    (h3 : x+γ-b+l*b < 0) (h4 : -y+l*b < 0)
    (hd : 0 < d) (hsl : s+l < 1) :
    ∀ᶠ k : ℕ in atTop,
      let m := (k : ℝ)+1
      let A := (2 : ℝ)^(x*k)
      let D := (2 : ℝ)^(y*k)
      let P := momentCoeff s l d (b*k)
      let U := momentCoeff s l d (a*k) * (2 : ℝ)^((m+1)*ρ)
      (D⁻¹ + A*(2 : ℝ)^(γ*m-b*k))*P + (A⁻¹ + D*(2 : ℝ)^(-(a*k)))*U ≤ 1/2 := by
  let C := (2 : ℝ)^((2*s-l)*d)/(1-(2 : ℝ)^(-(1-s-l)*d))
  have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ)<2)
    (mul_neg_of_neg_of_pos (by linarith : -(1-s-l)<0) hd)
  have hc : 0 < C := div_pos (by positivity) (sub_pos.mpr hr)
  have hlog : C = (2 : ℝ)^log2 C := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),log2,mul_div_cancel₀ _ log2_pos_denom.ne',
      Real.exp_log hc]
  filter_upwards [small_k h1 (log2 C + 2*ρ), small_k h2 (log2 C + 2*ρ),
    small_k h3 (log2 C + γ), small_k h4 (log2 C)] with k ha hb he hf
  dsimp only [momentCoeff]
  have h2p : (0 : ℝ) < 2 := by norm_num
  rw [show (2 : ℝ)^((2*s-l)*d)/(1-(2 : ℝ)^(-(1-s-l)*d)) = (2 : ℝ)^log2 C from hlog]
  simp only [add_mul, ← Real.rpow_neg h2p.le, ← Real.rpow_add h2p]
  have hsum := add_le_add (add_le_add hf he) (add_le_add ha hb)
  norm_num at hsum
  convert hsum using 1 <;> ring_nf

theorem stack_code_indiv {q R θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hθ : 0 < θ) (hF : θ < F3_bsc q) (hR : 0 < R) (h : R < R_WC_bsc q θ) :
    IsAnytimeAchievableIndivPrefix q R θ := by
  obtain ⟨t, ht, htF, _, ρ, s, hρ, hs, hs', hE, hslack⟩ := wc_open hq hq' hθ hF hR h
  have ht0 := hθ.trans ht
  obtain ⟨hsρ,hs1⟩ := le_min_iff.mp hs'
  have hslt : s < 1 := by
    refine hs1.lt_of_ne ?_
    rintro rfl
    have hh := log2_le_log2 (A_cut_pos hq (by linarith) 1) (le_max_left _ (B_cut q ρ 1))
    rw [A_cut_one hq (by linarith),log2_one] at hh
    unfold E_cut at hE
    rw [A_cut_one hq (by linarith)] at hE
    linarith
  obtain ⟨hD,hls,hsl⟩ := lem_root_order_b hq hq' hρ hs hslt ht0 hE
  obtain ⟨⟨hl,hl'⟩,_⟩ := lambda2_spec hq hq' ht0 hD
  let l := lambda2_bsc q t
  let γ := ρ/s-1
  let x := θ/R
  have hx : 0 < x := div_pos hθ hR
  have hg : 0 ≤ γ := sub_nonneg.mpr ((one_le_div hs).mpr hsρ)
  have hgη : (1+γ)*(s/ρ) = 1 := by unfold γ; field_simp; ring
  have hc : ρ*(1-l)+l^2*γ < (1-2*l)*x := by
    unfold x
    rw [← mul_div_assoc, lt_div_iff₀ hR,
      show ρ*(1-l)+l^2*γ = ρ * (1-l+l^2/s) - l^2 by unfold γ; ring]
    exact hslack
  obtain ⟨y,a,b,hy,ha,hb,h1,h2,h3,h4⟩ := choose_stack_parameters hx hρ hg hl hl' hc
  have hd := ell_bsc_pos hq hq'
  obtain ⟨k,hsmall,hak,hbk,hgk⟩ := ((cost_small h1 h2 h3 h4 hd hsl).and
    ((large_k ha (ell_bsc q)).and ((large_k (hg.trans_lt hb) (ell_bsc q)).and
      (large_k (sub_pos.mpr hb) γ)))).exists
  have hd' : 1 ≤ (2 : ℝ)^(y*k) := Real.one_le_rpow (by norm_num) (by positivity)
  have ha' : 1 ≤ (2 : ℝ)^(x*k) := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨X,p,c,hc,hvalid⟩ := packet_service (k := k) hq hq' hρ hs hslt hsρ
    ht0 hE hg hgη hak.le hbk.le (by linarith) ha' hd' hsmall
  rw [show x*k = θ*k/R by unfold x; ring] at hvalid
  exact p.achieve hq hq' hR hθ hd' hc (by positivity)
    (by rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) hvalid

theorem stack_code {q θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hθ : 0 < θ) (hF : θ < F3_bsc q) :
    0 < R_WC_bsc q θ ∧
    (∀ R : ℝ, 0 < R → R < R_WC_bsc q θ → IsAnytimeAchievableIndivPrefix q R θ) ∧
    R_WC_bsc q θ ≤ anytimeCapacity q θ := by
  have hp := (stack_bounds hq hq' hθ hF).2.1
  refine ⟨hp, fun R => stack_code_indiv hq hq' hθ hF, ?_⟩
  by_contra! hlt
  obtain ⟨R,hR,hr⟩ := exists_between (max_lt hp hlt)
  have hach := isAnytimeAchievable_of_indivPrefix hq.le (by linarith)
    (stack_code_indiv hq hq' hθ hF ((le_max_left _ _).trans_lt hR) hr)
  exact ((le_max_right _ _).trans_lt hR).not_ge (le_csSup (anytimeCapacity_bddAbove hq hq') hach)

end
end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
