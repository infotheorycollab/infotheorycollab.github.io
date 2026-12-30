module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Asymptotic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Adaptive

open Real Finset Cuts
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {n : ℕ}

def admits (n : ℕ) (A : Finset K) :=
  ∃ v : K → K, (∀ x ∈ A, v x ≠ 0) ∧ SelfDualGRS A (n/2) v

def number (K : Type*) [Field K] [DecidableEq K] [Fintype K] (n : ℕ) :=
  ((univ.powersetCard n : Finset (Finset K)).filter (admits n)).card

theorem event (hn : 2 ≤ n) (hd : 4 ∣ n) (a : Fin n ↪ K) :
    admits n (univ.map a) ↔ sign a = (fun _ => 1) ∨ sign a = (fun _ => -1) := by
  have hc : (univ.map a).card = 2*(n/2) := by rw [card_map,card_univ,Fintype.card_fin]; omega
  unfold admits
  rw [grs_criterion hc]
  constructor
  · intro h
    let i : Fin n := ⟨0,by omega⟩
    have he (j) : sign a j = sign a i := by
      rw [lag_sign,lag_sign,chi,chi,h _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩) _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)]
    rcases sq_eq_one_iff.mp (sign_sq a i) with h1|h1
    · exact .inl (funext fun j => (he j).trans h1)
    exact .inr (funext fun j => (he j).trans h1)
  intro h x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  have he : sign a i = sign a j := by rcases h with h|h <;> rw [h]
  rw [lag_sign,lag_sign] at he
  unfold chi at he
  exact_mod_cast he

theorem prob_count (hn : 2 ≤ n) (hd : 4 ∣ n) (hq : n ≤ Fintype.card K) :
    (number K n:ℝ) / (Fintype.card K).choose n =
      probability K (fun _ : Fin n => 1) + probability K (fun _ : Fin n => -1) := by
  let f (A : Finset K) := if admits n A then (1:ℝ) else 0
  have hh : (number K n:ℝ) / (Fintype.card K).choose n = avg (univ.powersetCard n) f := by
    unfold avg f number
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ]
  rw [hh,← tuple_avg hq]
  unfold probability avg
  rw [← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [f,event hn hd]
  have hne : (fun _ : Fin n => (1:ℝ)) ≠ (fun _ => -1) := by
    intro he
    have := congrFun he ⟨0,by omega⟩
    norm_num at this
  split_ifs <;> grind

theorem uniform_count {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℝ, ∀ (K : Type*) [Field K] [DecidableEq K] [Fintype K],
      DistinctWeil K → TupleWeil K → Q ≤ Fintype.card K →
      ∀ n : ℕ, 4 ≤ n → 4 ∣ n → (n:ℝ) ≤ ceiling (Fintype.card K) →
      |(2:ℝ)^(n-2)*number K n/(Fintype.card K).choose n - 1| < η ∧
        ∃ A ∈ (univ.powersetCard n : Finset (Finset K)), admits n A := by
  obtain ⟨Q,hQ⟩ := uniform_error (lt_min hη zero_lt_one)
  refine ⟨Q,?_⟩
  intro K _ _ _ hw ht hq n hn hd hu
  obtain ⟨h,he⟩ := hQ _ hq n (by omega) hu
  have hp : Even (n.choose 2) := by
    obtain ⟨j,hj⟩ := hd
    rw [Nat.choose_two_right,hj,mul_assoc,show 4 = 2*2 by decide,mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact even_two_mul _
  have hpow : tau K ^ n.choose 2 = 1 := by
    obtain ⟨j,hj⟩ := hp
    rw [hj,← two_mul,pow_mul,tau_sq,one_pow]
  have hn' : Even n := by rw [Nat.even_iff]; omega
  have ha := (finite_error h hw ht (fun _ => 1) (by simp) (by simp [hpow])).trans_lt he
  have hb := (finite_error h hw ht (fun _ => -1) (by simp) (by simp [hpow,hn'.neg_one_pow])).trans_lt he
  have hc : |(2:ℝ)^(n-2)*number K n/(Fintype.card K).choose n - 1| < min η 1 := by
    rw [mul_div_assoc,prob_count (by omega) hd h.small]
    rw [show n-1 = n-2+1 by omega,pow_succ] at ha hb
    rw [abs_lt] at ha hb ⊢
    constructor <;> linarith
  refine ⟨hc.trans_le (min_le_left _ _),?_⟩
  have hz : 0 < number K n := by
    by_contra! h0
    rw [show number K n = 0 by omega] at hc
    norm_num at hc
  obtain ⟨A,hA⟩ := card_pos.mp hz
  exact ⟨A,mem_filter.mp hA⟩

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Adaptive
