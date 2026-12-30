module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.OddRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The non-minimal correction

Allocate equal rates to the symmetric differences between the
even-weight plane and all coordinate flats of the selected order.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r d l : ℕ}

theorem superset_count (x : Cube m) (l : ℕ) :
    m.choose x.card * ((layer m l).filter (fun I => x ⊆ I)).card =
      m.choose l * l.choose x.card := by
  have hs : layer m l = powersetCard l univ := by ext; simp [layer]
  by_cases h : x.card ≤ l
  · rw [hs,card_filter_powersetCard_subset _ _ _ (subset_univ x) h,card_univ,Fintype.card_fin]
    exact (Nat.choose_mul h).symm
  have he : (layer m l).filter (fun I => x ⊆ I) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro I hi
    obtain ⟨hI,hx⟩ := mem_filter.mp hi
    exact h ((card_le_card hx).trans (mem_filter.mp hI).2.le)
  rw [he,card_empty,Nat.choose_eq_zero_of_lt (lt_of_not_ge h),mul_zero,mul_zero]

noncomputable def evenLoad (m l : ℕ) (g : ℝ) (x : Cube m) :=
  ∑ I ∈ layer m l, cost (evenRoute I) (g/(m.choose l:ℝ)) x

theorem evenLoad_le {g : ℝ} (hg : 0 ≤ g) (hl : l ≤ m) (x : Cube m) :
    evenLoad m l g x ≤ g := by
  have hp : (0:ℝ) < m.choose l := Nat.cast_pos.mpr (Nat.choose_pos hl)
  apply le_trans (sum_le_sum (s := layer m l) (fun I _ =>
    show cost (evenRoute I) (g/(m.choose l:ℝ)) x ≤ g/(m.choose l:ℝ) from by
      unfold cost; split <;> first | exact le_rfl | positivity))
  rw [sum_const,nsmul_eq_mul,layer_card,mul_div_cancel₀ _ hp.ne']

theorem evenLoad_formula (hl : l ≤ m) (g : ℝ) (x : Cube m) :
    m.choose x.card * evenLoad m l g x =
    if (x.card : ZMod 2) = 0 then ((m.choose x.card:ℝ) - l.choose x.card)*g
    else (l.choose x.card:ℝ)*g := by
  have hp : (0:ℝ) < m.choose l := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have hs : (m.choose x.card:ℝ) * ((layer m l).filter (fun I => x ⊆ I)).card =
      (m.choose l:ℝ) * l.choose x.card := by exact_mod_cast superset_count x l
  have he : (m.choose x.card:ℝ) * ∑ I ∈ layer m l, cost I.powerset (g/(m.choose l:ℝ)) x =
      (l.choose x.card:ℝ)*g := by
    simp only [cost,mem_powerset,← sum_filter,sum_const,nsmul_eq_mul]
    rw [← mul_assoc,hs,mul_comm (m.choose l:ℝ),mul_assoc,mul_div_cancel₀ _ hp.ne']
  split
  · rename_i h
    have hx (I : Cube m) : cost (evenRoute I) (g/(m.choose l:ℝ)) x =
        (g/(m.choose l:ℝ)) - cost I.powerset (g/(m.choose l:ℝ)) x := by
      by_cases hI : x ⊆ I <;> simp [cost,evenRoute,mem_symmDiff,plane,dot_eq,h,hI]
    unfold evenLoad
    simp_rw [hx]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,layer_card,mul_div_cancel₀ _ hp.ne',mul_sub,he,sub_mul]
  · rename_i h
    simpa [evenLoad,cost,evenRoute,mem_symmDiff,plane,dot_eq,h] using he

theorem even_serve (hm : r+2 = m) (hl : l ≤ r) {g : ℝ} (hg : 0 ≤ g) :
    g ∈ Totals (monomial r m) (evenLoad m l g) := by
  let J (I : Cube m) : Object r m := if h : I.card ≤ r then ⟨I,h⟩ else origin r m
  have hp : (0:ℝ) < m.choose l := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h (I : Cube m) (hi : I ∈ layer m l) : Serves (monomial r m)
      (cost (evenRoute I) (g/(m.choose l:ℝ))) (request (J I) (g/(m.choose l:ℝ))) := by
    have he : (J I).val = I := by
      simp only [J,dite_eq_left (show I.card ≤ r by rw [(mem_filter.mp hi).2]; exact hl)]
    apply serve_one _ (by positivity)
    have hh := even_route_valid hm (J I)
    rwa [he] at hh
  refine ⟨_,Serves.sum _ _ _ h,?_⟩
  rw [sum_comm]
  simp [request,layer_card,mul_div_cancel₀ _ hp.ne']

theorem corrected_serve (hm : r+2 = m) (hl : l ≤ r)
    {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hc : ∀ x : Cube m, x ≠ ∅ → evenLoad m l g x +
        (x.card*(m-(x.card:ℝ))*a+x.card*((x.card:ℝ)-1)*b) ≤ 1) :
    1+g+(m:ℝ)*(m-1:ℝ)*(a+b) ∈ Totals (monomial r m) (fun _ => 1) := by
  let μ (t : Fin m × Fin m) (x) :=
    cost (translateFlat (missingPair hm t).val {t.1}) a x +
    cost (translateFlat (missingPair hm t).val {t.1,t.2}) b x
  let c (t : Fin m × Fin m) (i) :=
    request (missingPair hm t) a i + request (missingPair hm t) b i
  have h (t) (ht : t ∈ distinctPairs m) : Serves (monomial r m) (μ t) (c t) :=
    ((small_one (small_shift hm ht).1 ha).add (small_one (small_shift hm ht).2 hb)).toServes hm
  have hz := serve_one (standard_recovery (origin r m)) (zero_le_one (α := ℝ))
  obtain ⟨f,hf,hs⟩ := even_serve hm hl hg
  refine ⟨_,((hz.add hf).add (Serves.sum _ _ _ h)).mono ?_,?_⟩
  · intro x
    unfold μ
    rw [shift_charge hm]
    by_cases hx : x = ∅
    · simp [hx,cost,origin,evenLoad,evenRoute,mem_symmDiff,plane,dot_eq]
    simpa [cost,origin,hx] using hc x hx
  rw [sum_add_distrib,sum_add_distrib,hs,sum_comm (s := univ) (t := distinctPairs m)]
  simp [c,request,sum_add_distrib,distinctPairs,offDiag_card,Nat.cast_sub (Nat.le_mul_self _)]
  ring

noncomputable def side (d l : ℕ) : ℝ := l.choose (d-1) + (l.choose (d+1):ℝ)
noncomputable def denom (m d l : ℕ) : ℝ :=
  2*d^2*(m.choose d:ℝ) - d*(d+1:ℝ)*side d l - 2*(d^2-1:ℝ)*l.choose d
noncomputable def numer (d l : ℕ) : ℝ :=
  d*(d+1:ℝ)*side d l - 2*(3*d^2-2*d+1:ℝ)*l.choose d

noncomputable def gain (m d l : ℕ) := numer d l / ((d:ℝ)^2 * denom m d l)

theorem denom_bound (hm : r+2=m) (hn : m+1=2*d) (hd : 3 ≤ d) (hl : l ≤ r) :
    (d:ℝ)^2*(m.choose d:ℝ) ≤ denom m d l ∧ 0 < denom m d l := by
  have h : l.choose (d-1) + l.choose (d+1) + 2*l.choose d ≤ m.choose (d+1) := by
    have h' := Nat.choose_le_choose (d+1) (show l+2 ≤ m by omega)
    rw [Nat.choose_succ_succ',Nat.choose_succ_succ' l d] at h'
    have hh : (l+1).choose d = l.choose (d-1)+l.choose d := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using Nat.choose_succ_succ' l (d-1)
    rw [hh] at h'
    omega
  have h' : side d l + 2*(l.choose d:ℝ) ≤ m.choose (d+1) := by unfold side; exact_mod_cast h
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < m.choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hh : (d:ℝ)^2*(m.choose d:ℝ) ≤ denom m d l := by
    unfold denom
    have hk := mul_le_mul_of_nonneg_left h' (show 0 ≤ d*(d+1:ℝ) by positivity)
    have hj := congrArg (fun x => x*(d:ℝ)) (middle_counts hn hd).2
    linarith [mul_nonneg (show 0 ≤ (d+1:ℝ) by positivity)
      (show 0 ≤ (l.choose d:ℝ) by positivity),
      mul_nonneg (show (0:ℝ) ≤ d by positivity) hp.le]
  have hdp : (0:ℝ) < d := by linarith
  exact ⟨hh,lt_of_lt_of_le (by positivity) hh⟩

theorem positive_gain (hm : r+2=m) (hn : m+1=2*d) (hd : 3 ≤ d) :
    0 < gain m d (d-1) ∧
    gain m d (d-1) =
      1/((d:ℝ)^2 * ((d:ℝ)*(((2*d).choose d:ℝ)/(d+1:ℝ))-1)) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have h := (denom_bound hm hn hd (show d-1 ≤ r by omega)).2
  have he : numer d (d-1) = d*(d+1:ℝ) := by
    simp [numer,side,Nat.choose_eq_zero_of_lt (show d-1 < d by omega),
      Nat.choose_eq_zero_of_lt (show d-1 < d+1 by omega)]
  have he' : denom m d (d-1) = 2*d^2*(m.choose d:ℝ) - d*(d+1:ℝ) := by
    simp [denom,side,Nat.choose_eq_zero_of_lt (show d-1 < d by omega),
      Nat.choose_eq_zero_of_lt (show d-1 < d+1 by omega)]
  have hh : (2*d).choose d = 2*m.choose d := by
    rw [← hn]
    have hx := Nat.choose_succ_succ' m (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d),(middle_counts hn hd).1] at hx
    omega
  rw [gain,he]
  refine ⟨by positivity,?_⟩
  have hx : 0 < (d:ℝ)*(((2*d).choose d:ℝ)/(d+1:ℝ))-1 := by
    rw [hh,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,sub_pos,lt_div_iff₀ (by positivity)]
    rw [he'] at h
    apply lt_of_mul_lt_mul_left _ hdp.le
    linarith
  rw [div_eq_div_iff (by positivity) (by positivity),hh,he']
  push_cast
  field_simp


theorem growth_bound (hd : 15 ≤ d) (hl : 4*l ≤ 5*d) :
    8*d^2*5^l ≤ 16^(d-1) := by
  have h (n : ℕ) (hn : 15 ≤ n) : (8*n^2)^4 * (5^5)^n ≤ (16^4)^(n-1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h₁ : ((8*(n+1)^2)^4)*5^5 ≤ (8*n^2)^4*16^4 := by
        have h₂ := Nat.pow_le_pow_left (show 3*(n+1) ≤ 4*n by omega) 8
        rw [mul_pow,mul_pow 4] at h₂
        rw [mul_pow 8,mul_pow 8 (n^2),← pow_mul,← pow_mul n]
        norm_num at h₂ ⊢
        omega
      rw [show n+1-1=n-1+1 by omega,pow_succ (16^4),pow_succ (5^5)]
      linarith only [Nat.mul_le_mul_right ((5^5)^n) h₁,ih]
  by_contra! h'
  have hu := Nat.pow_lt_pow_left h' (by decide : 4 ≠ 0)
  rw [mul_pow,← pow_mul 5,← pow_mul 16,mul_comm (d-1) 4,pow_mul 16] at hu
  have hb : 5^(l*4) ≤ (5^5)^d := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt.mpr ((Nat.mul_le_mul_left _ hb).trans (h d hd))) hu

theorem gain_support (hm : r+2=m) (hn : m+1=2*d) (hd : 15 ≤ d)
    (hl : l ≤ r) (hl' : d-1 ≤ l) (hg : 0 < numer d l) :
    4*l < 5*d ∧ 5*(l.choose d:ℝ) < side d l ∧
    (l.choose (d+1):ℝ) ≤ l.choose d ∧ 4*d*side d l ≤ (m.choose d:ℝ) := by
  have hd' : (15:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ (l.choose d:ℝ) := by positivity
  have hq' : 5*(l.choose d:ℝ) < side d l := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d*(d+1:ℝ) by positivity)
    unfold numer at hg
    linarith [mul_nonneg (show 0 ≤ (d:ℝ)^2-9*d+2 by nlinarith) hq]
  have hk : (l.choose (d+1):ℝ) ≤ l.choose d := by
    have hh : l.choose (d+1)*(d+1) ≤ l.choose d * (d+1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast Nat.le_of_mul_le_mul_right hh (Nat.succ_pos _)
  have hx : 4*(l.choose d:ℝ) < l.choose (d-1) := by unfold side at hq'; linarith
  have he : 4*l < 5*d := by
    by_contra! h
    have h₁ := Nat.choose_succ_right_eq l (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h₁
    have h₂ : l.choose (d-1) ≤ 4*l.choose d := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
      rw [mul_assoc,h₁,mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (not_le.mpr hx) (by exact_mod_cast h₂)
  refine ⟨he,hq',hk,?_⟩
  have hc : 4^(d-1) ≤ d * m.choose d := by
    have h := Nat.four_pow_le_add_one_mul_choose (d-1)
    rw [show 2*(d-1)+1=m by omega,Nat.sub_add_cancel (by omega : 1 ≤ d),
      (middle_counts hn (by omega)).1] at h
    exact h
  have hb : 4^(d-1)*l.choose (d-1) ≤ 5^l := by
    have h := single_le_sum (f := fun i => (4:ℕ)^i * 1^(l-i)*l.choose i)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (show d-1 < l+1 by omega))
    have hsum := add_pow (4:ℕ) 1 l
    simpa using h.trans_eq (by simpa using hsum.symm : (∑ i ∈ range (l+1), (4:ℕ)^i * 1^(l-i)*l.choose i) = 5^l)
  have hu : 8*d*l.choose (d-1) ≤ m.choose d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d * 4^(d-1) by positivity)
    have h := growth_bound hd he.le
    rw [show (16:ℕ) = 4*4 by decide,mul_pow] at h
    linarith only [Nat.mul_le_mul_left (8*d^2) hb,h,Nat.mul_le_mul_left (4^(d-1)) hc]
  have he' : 8*d*(l.choose (d-1):ℝ) ≤ m.choose d := by exact_mod_cast hu
  unfold side
  linarith [mul_le_mul_of_nonneg_left (show (l.choose (d+1):ℝ) ≤ l.choose (d-1) by
    linarith) (show (0:ℝ) ≤ d by positivity)]

noncomputable def skew (d l : ℕ) : ℝ :=
  2*d^2*(l.choose (d-1):ℝ)-d*(d+1:ℝ)*side d l-(4*d-2:ℝ)*l.choose d

theorem skew_control (hm : r+2=m) (hn : m+1=2*d) (hd : 15 ≤ d)
    (hl : l ≤ r) (hl' : d-1 ≤ l) (hg : 0 < numer d l) :
    0 ≤ skew d l ∧ skew d l + 4*d*(l.choose d:ℝ) ≤ denom m d l ∧
    m*skew d l ≤ denom m d l ∧ numer d l ≤ denom m d l / 2 := by
  obtain ⟨_,hq,hk,hp⟩ := gain_support hm hn hd hl hl' hg
  have h := (denom_bound hm hn (by omega) hl).1
  have hq' : 0 ≤ (l.choose d:ℝ) := by positivity
  have hd' : (15:ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : 0 < side d l := by linarith
  have h₁ : 0 ≤ skew d l := by
    have hh : 4*side d l ≤ 5*(l.choose (d-1):ℝ) := by unfold side at *; linarith
    unfold skew
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left hq.le (show 0 ≤ 4*(d:ℝ)-2 by linarith),
      mul_nonneg (show 0 ≤ 3*(d:ℝ)^2-9*d+2 by nlinarith) h₀.le]
  have h₂ : skew d l + 4*d*(l.choose d:ℝ) ≤ 2*(d:ℝ)^2*side d l := by
    have hh : (l.choose (d-1):ℝ) ≤ side d l := le_add_of_nonneg_right (by positivity)
    unfold skew
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ)^2 by positivity),
      mul_nonneg (show 0 ≤ d*(d+1:ℝ)-1 by nlinarith) h₀.le]
  have h₃ : 2*(d:ℝ)*(2*(d:ℝ)^2*side d l) ≤ denom m d l := by
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (d:ℝ)^2 by positivity)]
  have hu : 2*(2*(d:ℝ)^2*side d l) ≤ denom m d l := by
    linarith [mul_le_mul_of_nonneg_right (show 2 ≤ 2*(d:ℝ) by linarith)
      (show 0 ≤ 2*(d:ℝ)^2*side d l by positivity)]
  refine ⟨h₁,by linarith [show 0 ≤ 2*(d:ℝ)^2*side d l by positivity],?_,?_⟩
  · have hm' : (m:ℝ)+1=2*d := by exact_mod_cast hn
    have hw : skew d l ≤ 2*(d:ℝ)^2*side d l := by
      linarith [show 0 ≤ (d:ℝ)*l.choose d by positivity]
    linarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ m by positivity),
      congrArg (fun x => x*(2*(d:ℝ)^2*side d l)) hm',show 0 ≤ 2*(d:ℝ)^2*side d l by positivity]
  · unfold numer
    linarith [mul_nonneg (show 0 ≤ 3*(d:ℝ)^2-2*d+1 by nlinarith) hq',
      mul_nonneg (show 0 ≤ (d:ℝ)^2-d by nlinarith) h₀.le]

theorem saturation {m d M J Q K H V g : ℝ} (hm : m+1=2*d)
    (hH : H = 2*d^2*M - d*(d+1)*(J+K)-2*(d^2-1)*Q)
    (hV : V = 2*d^2*J-d*(d+1)*(J+K)-(4*d-2)*Q) (hg : g*H=2*M) :
    let U := m*H+V
    let W := H-V-4*d*Q
    let B := (m-1)*d^2*H
    (∀ e : ℝ, e*H = 2*(M-J) →
      e*B+((d-1)*(m-(d-1))*U+(d-1)*(d-2)*W) = B) ∧
    (∀ e : ℝ, e*H = 2*Q → e*B+(d*(m-d)*U+d*(d-1)*W) = B) ∧
    (∀ e : ℝ, e*H*(d-1) = 2*((d-1)*M-(d+1)*K) →
      e*B+((d+1)*(m-(d+1))*U+(d+1)*d*W) = B) ∧
    (∀ j : ℝ, j*(m-j)*U+j*(j-1)*W =
      B - (j-d)^2*(m-1)*H+j*(m-j)*V-j*(j-1)*(V+4*d*Q)) ∧
    (1+g)*B+m*(m-1)*(U+W) =
      (5*d^2-m)*(m-1)*H+(m-1)*(d*(d+1)*(J+K)-2*(3*d^2-2*d+1)*Q) := by
  dsimp only
  rw [show m=2*d-1 by linarith]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    rw [show e*((2*d-1-1)*d^2*H)= (2*d-1-1)*d^2*(2*(M-J)) by rw [← he]; ring,hH,hV]
    ring
  · intro e he
    rw [show e*((2*d-1-1)*d^2*H)= (2*d-1-1)*d^2*(2*Q) by rw [← he]; ring,hH,hV]
    ring
  · intro e he
    rw [show e*((2*d-1-1)*d^2*H)= 2*d^2*(2*((d-1)*M-(d+1)*K)) by rw [← he]; ring,hH,hV]
    ring
  · intro j; ring
  rw [add_mul,show g*((2*d-1-1)*d^2*H)= (2*d-1-1)*d^2*(2*M) by rw [← hg]; ring,hH]
  ring

theorem correction_primal (hm : r+2=m) (hn : m+1=2*d) (hd : 15 ≤ d) (ho : Odd d)
    (hl : l ≤ r) (hl' : d-1 ≤ l) (hg : 0 < numer d l) :
    amin m + gain m d l ∈ Totals (monomial r m) (fun _ => 1) := by
  let H := denom m d l
  let V := skew d l
  let J : ℝ := l.choose (d-1)
  let Q : ℝ := l.choose d
  let K : ℝ := l.choose (d+1)
  let M : ℝ := m.choose d
  let U := m*H+V
  let W := H-V-4*d*Q
  let B := (m-1:ℝ)*d^2*H
  let g := 2*M/H
  have hH : 0 < H := (denom_bound hm hn (by omega) hl).2
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn' : (m:ℝ)+1=2*d := by exact_mod_cast hn
  have hd' : (15:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hmp : 0 < (m:ℝ)-1 := by linarith
  have hB : 0 < B := by unfold B; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hg' : g*H=2*M := div_mul_cancel₀ _ hH.ne'
  have hg₀ : 0 ≤ g := by unfold g; positivity
  have hv : 0 ≤ V ∧ V + 4*d*Q ≤ H ∧ m*V ≤ H ∧ numer d l ≤ H/2 :=
    skew_control hm hn hd hl hl' hg
  obtain ⟨hv₀,hv₁,hv₂,_⟩ := hv
  have hU : 0 ≤ U := by unfold U; positivity
  have hW : 0 ≤ W := by unfold W; linarith
  have hs := saturation (M := M) (H := H) (J := J) (K := K) (Q := Q) (V := V) hn' rfl rfl hg'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  have he : 1+g+(m:ℝ)*(m-1:ℝ)*(U/B+W/B) = amin m + gain m d l := by
    rw [← add_div,← mul_div_assoc,add_div' _ _ _ hB.ne',div_eq_iff hB.ne']
    change (1+g)*B + m*(m-1:ℝ)*(U+W) = _
    rw [h₅]
    change (5*(d:ℝ)^2-m)*(m-1:ℝ)*H+(m-1:ℝ)*numer d l = _
    rw [amin,gain,hn']
    change _ = (5-4*m/(2*d:ℝ)^2 + numer d l/((d:ℝ)^2*H))*B
    unfold B
    field_simp
    ring
  rw [← he]
  apply corrected_serve hm hl (div_nonneg hU hB.le) (div_nonneg hW hB.le) hg₀
  intro x hx
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,add_div' _ _ _ hB.ne',div_le_iff₀ hB,one_mul]
  have hm₀ : (d:ZMod 2) = 1 := by
    obtain ⟨i,hi⟩ := ho
    rw [hi,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,show (2:ZMod 2) = 0 by decide]
    simp
  have hE := evenLoad_formula (by omega : l ≤ m) g x
  by_cases hj : x.card = d-1
  · rw [hj,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,show (d:ℝ)-1-1=d-2 by ring]
    rw [hj,(middle_counts hn (by omega)).1,Nat.cast_sub (by omega : 1 ≤ d),hm₀,
      Nat.cast_one,sub_self,ite_eq_left rfl] at hE
    change M*evenLoad m l g x=(M-J)*g at hE
    apply le_of_eq
    apply h₁
    apply mul_left_cancel₀ hM.ne'
    rw [← mul_assoc,hE,mul_assoc,hg']
    ring
  by_cases hj' : x.card = d
  · rw [hj']
    rw [hj',hm₀,ite_eq_right (by decide : (1:ZMod 2) ≠ 0)] at hE
    change M*evenLoad m l g x=Q*g at hE
    apply le_of_eq
    apply h₂
    apply mul_left_cancel₀ hM.ne'
    rw [← mul_assoc,hE,mul_assoc,hg']
    ring
  by_cases hj'' : x.card = d+1
  · rw [hj'',Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [hj'',Nat.cast_add,hm₀,Nat.cast_one,CharTwo.add_self_eq_zero,ite_eq_left rfl] at hE
    let Z : ℝ := m.choose (d+1)
    change Z*evenLoad m l g x=(Z-K)*g at hE
    have hZ : Z*(d+1:ℝ)=M*(d-1:ℝ) := (middle_counts hn (by omega)).2
    apply le_of_eq
    apply h₃
    apply mul_left_cancel₀ hM.ne'
    linarith only [congrArg (fun t => t*H*(d+1:ℝ)) hE,
      congrArg (fun t => t*evenLoad m l g x*H) hZ,congrArg (fun t => t*(2*M)) hZ,
      congrArg (fun t => t*(Z-K)*(d+1:ℝ)) hg']
  have hw : (4:ℝ) ≤ ((x.card:ℝ)-d)^2 := by
    rcases (show x.card+2 ≤ d ∨ d+2 ≤ x.card by omega) with h|h
    · have hh : (x.card:ℝ)+2 ≤ d := by exact_mod_cast h
      nlinarith
    · have hh : (d:ℝ)+2 ≤ x.card := by exact_mod_cast h
      nlinarith
  have hx' : (1:ℝ) ≤ x.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hx)
  have hm' : (x.card:ℝ) ≤ m := by exact_mod_cast (show x.card ≤ m by simpa using card_le_univ x)
  have hv₃ := mul_le_mul_of_nonneg_left hv₂ hmp.le
  have hv₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul hm' (show (m:ℝ)-x.card ≤ m-1 by linarith)
      (sub_nonneg.mpr hm') (Nat.cast_nonneg m)) hv₀
  have hv₅ := mul_nonneg (mul_nonneg (Nat.cast_nonneg x.card : (0:ℝ) ≤ _)
    (sub_nonneg.mpr hx')) (show 0 ≤ V+4*d*Q by positivity)
  have hv₆ := mul_le_mul_of_nonneg_right hw (mul_nonneg hmp.le hH.le)
  have hcap : g*B ≤ 2*((m:ℝ)-1)*H := by
    unfold B
    rw [show g*((m-1:ℝ)*d^2*H)=2*(m-1:ℝ)*((d:ℝ)^2*M) by linarith only [congrArg (fun t => t*(m-1:ℝ)*d^2) hg']]
    exact mul_le_mul_of_nonneg_left (denom_bound hm hn (by omega) hl).1 (by positivity)
  have hstep : (x.card:ℝ)*(m-x.card:ℝ)*U+x.card*(x.card-1:ℝ)*W =
      B - ((x.card:ℝ)-d)^2*(m-1:ℝ)*H+x.card*(m-x.card:ℝ)*V-
        x.card*(x.card-1:ℝ)*(V+4*d*Q) := h₄ x.card
  rw [hstep]
  linarith only [mul_le_mul_of_nonneg_right (evenLoad_le hg₀ (by omega : l ≤ m) x) hB.le,
    hcap,hv₃,hv₄,hv₅,hv₆,mul_nonneg hmp.le hH.le]

theorem correction_dual (hm : r+2=m) (hn : m+1=2*d) (hd : 15 ≤ d) (ho : Odd d)
    (hl : l ≤ r) (hl' : d-1 ≤ l) (hg : 0 < numer d l)
    (hmax : ∀ i, d-1 ≤ i → i ≤ r → gain m d i ≤ gain m d l) :
    ∀ z ∈ Totals (monomial r m) (fun _ => 1), z ≤ amin m + gain m d l := by
  let H := denom m d l
  let M : ℝ := m.choose d
  let u := numer d l/H
  let a := (d+1:ℝ)*(1+u)/(2*d*M)
  let b := (2*m-2*(d-1:ℝ)*a*M)/(d*M)
  have hH : 0 < H := (denom_bound hm hn (by omega) hl).2
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn' : (m:ℝ)+1=2*d := by exact_mod_cast hn
  have hd' : (15:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hu : 0 < u := div_pos hg hH
  have hu' : u ≤ 1/2 := by
    unfold u
    rw [div_le_iff₀ hH]
    have hv : numer d l ≤ H/2 := (skew_control hm hn hd hl hl' hg).2.2.2
    linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : 2*d*M*a = (d+1:ℝ)*(1+u) := mul_div_cancel₀ _ (by positivity)
  have hb' : (d:ℝ)*M*b = 2*m-2*(d-1:ℝ)*a*M := mul_div_cancel₀ _ (by positivity)
  have he : M * (2*(d-1:ℝ)*a+d*b) = 2*m*1 := by linarith
  have hb : 2*a ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)*M by positivity)
    linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ (d+1:ℝ) by positivity),mul_nonneg hM.le ha]
  have hu₁ : a*((m.choose (d-1):ℝ)+m.choose (d+1)) = 1+u := by
    rw [(middle_counts hn (by omega)).1]
    change a*(M+_) = _
    have h : (m.choose (d+1):ℝ)*(d+1:ℝ)=M*(d-1:ℝ) := (middle_counts hn (by omega)).2
    apply mul_right_cancel₀ (show d+1 ≠ (0:ℝ) by positivity)
    linarith [congrArg (fun t => a*t) h]
  have hep (I : Object r m) : 1 ≤ ∑ x ∈ evenRoute I.val, price3 d a b x := by
    rw [even_route_mass hn (by omega) ho,mul_sub,hu₁]
    let i := I.val.card
    change 1 ≤ 1+u-a*side d i+b*i.choose d
    by_cases hi : d-1 ≤ i
    · have hmax' : numer d i ≤ u * denom m d i := by
        have h := hmax i hi I.property
        have he' : gain m d l = u/(d:ℝ)^2 := by
          unfold gain u H
          rw [div_div,mul_comm (denom m d l)]
        rw [he',gain,div_le_div_iff₀ (mul_pos (by positivity) (denom_bound hm hn (by omega) I.property).2)
          (by positivity)] at h
        apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
        linarith
      have hh : u*denom m d i - numer d i =
          2*(d:ℝ)^2*M*(u-a*side d i+b*i.choose d) := by
        unfold denom numer
        change u*(2*d^2*M - _ - _) - _ = _
        linarith only [congrArg (fun x => x*(d:ℝ)*side d i) ha',
          congrArg (fun x => x*(d-1:ℝ)*(i.choose d:ℝ)) ha',
          congrArg (fun x => x*(d:ℝ)*(i.choose d:ℝ)) hb',
          congrArg (fun x => x*(d:ℝ)*(i.choose d:ℝ)) hn']
      have ht : 0 ≤ u-a*side d i+b*i.choose d := by
        apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(d:ℝ)^2*M by positivity)
        linarith
      linarith
    · unfold side
      rw [Nat.choose_eq_zero_of_lt (show i < d-1 by omega),
        Nat.choose_eq_zero_of_lt (show i < d+1 by omega),Nat.choose_eq_zero_of_lt (show i < d by omega)]
      simp
      linarith
  let w (x : Cube m) := (if x = ∅ then 1 else 0) + price3 d a b x
  have hnn x : 0 ≤ price3 d a b (x : Cube m) := price3_nonneg ha (by linarith) x
  have hw x : 0 ≤ w x := add_nonneg (by split <;> norm_num) (hnn x)
  have hdual : Dual (monomial r m) w (fun _ => 1) := by
    intro I R hR
    unfold w
    rw [sum_add_distrib,sum_ite_eq']
    by_cases hz : ∅ ∈ R
    · rw [ite_eq_left hz]
      exact le_add_of_nonneg_right (sum_nonneg (fun x _ => hnn x))
    rw [ite_eq_right hz,zero_add]
    obtain ⟨A,rfl⟩ := cod_route_form hm hR hz
    by_cases hA : A.card < m
    · exact (triple_route hm hn (by omega) ha hb he hA I).1
    have hA' : A = univ := eq_of_subset_of_card_le (subset_univ A) (by
      rw [card_univ,Fintype.card_fin]; omega)
    subst A
    exact hep I
  rintro _ ⟨f,hf,rfl⟩
  have h := hdual.bound hw hf
  simp only [w,one_mul,mul_one,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
  apply h.trans
  apply le_of_eq
  have h₁ : ∑ x : Cube m, price3 d a b x = (1+u)+b*M := by
    have he' := price3_count d a b (univ : Cube m)
    simpa only [powerset_univ,card_univ,Fintype.card_fin,hu₁] using he'
  have h₂ : gain m d l = u/(d:ℝ)^2 := by unfold gain u H; rw [div_div,mul_comm (denom m d l)]
  rw [h₁,h₂,amin,hn']
  field_simp
  linarith only [congrArg (fun x => x*(d:ℝ)) hb',
    congrArg (fun x => x*(d-1:ℝ)) ha',congrArg (fun x => x*(d:ℝ)) hn',hn']

theorem odd_aggregate (hm : r+2=m) (hn : m+1=2*d) (hd : 15 ≤ d) (ho : Odd d) :
    ∃ l, d-1 ≤ l ∧ l ≤ r ∧ (∀ i, d-1 ≤ i → i ≤ r → gain m d i ≤ gain m d l) ∧
      IsGreatest (Totals (monomial r m) (fun _ => 1)) (amin m + gain m d l) ∧
      1/((d:ℝ)^2 * ((d:ℝ)*(((2*d).choose d:ℝ)/(d+1:ℝ))-1)) ≤ gain m d l := by
  have h0 : d-1 ∈ Icc (d-1) r := mem_Icc.mpr ⟨le_rfl,by omega⟩
  obtain ⟨l,hl,hmax⟩ := (Icc (d-1) r).exists_max_image (gain m d) ⟨_,h0⟩
  have hm' (i) (hi : d-1 ≤ i) (hi' : i ≤ r) := hmax i (mem_Icc.mpr ⟨hi,hi'⟩)
  obtain ⟨hl',hl⟩ := mem_Icc.mp hl
  have h := positive_gain hm hn (by omega)
  have hg := h.1.trans_le (hmax _ h0)
  have hn₀ : 0 < numer d l := by
    rw [gain,lt_div_iff₀ (mul_pos (by positivity) (denom_bound hm hn (by omega) hl).2),zero_mul] at hg
    exact hg
  exact ⟨l,hl',hl,hm',⟨correction_primal hm hn hd ho hl hl' hn₀,
    correction_dual hm hn hd ho hl hl' hn₀ hm'⟩,h.2.symm.le.trans (hmax _ h0)⟩

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
