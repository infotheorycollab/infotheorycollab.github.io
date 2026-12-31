module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.ChangeLaw

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J X : Type} [Fintype J] [Fintype X]
variable {P q l : J → ℝ} {L : X → J → ℝ} {R S ε : ℝ} {n : ℕ}

def blockBase (P l : J → ℝ) (R : ℝ) (n : ℕ) :=
  base (mass P) (mass (n := n) l) (exp (n*R))

theorem missing_base (hp : law P) (hl : ∀ j, 0 ≤ l j) {j : J} (hj : l j = 0)
    (R : ℝ) (n : ℕ) : P j ≤ blockBase P l R (n+1) := by
  let f (i : Fin (n+1) → J) := mass P i * share (exp (((n+1:ℕ):ℝ)*R)) (mass l i)
  have hf i : 0 ≤ f i := mul_nonneg (mass_nonneg hp.1 _)
    (share_props (exp_pos _) (mass_nonneg hl _)).1.le
  let e := Fin.consEquiv fun _ : Fin (n+1) => J
  change P j ≤ ∑ i, f i
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun k => ∑ i : Fin n → J, f (e (k,i)))
    (fun k _ => sum_nonneg fun i _ => hf _) (mem_univ j))
  have he (i : Fin n → J) : f (e (j,i)) = P j * mass P i := by
    simp [f,e,share,mass, Fin.consEquiv, Fin.prod_univ_succ,hj]
  simp_rw [he, ← mul_sum,(mass_law hp n).2,mul_one]
  exact le_rfl

theorem base_lower (hp : law P) (hl : ∀ j, 0 ≤ l j) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-n*(F P l R + ε)) ≤ blockBase P l R n := by
  by_cases hs : supported P l
  case neg =>
    unfold supported at hs
    push Not at hs
    obtain ⟨j,hj,hz⟩ := hs
    have he : l j = 0 := le_antisymm hz (hl j)
    have hu : F P l R = 0 := F_missing hp (fun h => (h j hj).ne' he) R
    filter_upwards [poly_small hε 0 (P j)⁻¹,eventually_gt_atTop 0] with n hh hn
    rw [hu, zero_add, neg_mul, exp_neg]
    rw [pow_zero,mul_one] at hh
    apply (inv_le_comm₀ (exp_pos _) hj).mpr hh |>.trans
    cases n with
    | zero => omega
    | succ n => exact missing_base hp hl he R n
  obtain ⟨q,hq,hu,hh⟩ := F_attained hp l R
  have hq' : supported q l := fun j hj => hs j (hu j hj)
  rw [penalty,ite_eq_left hq'] at hh
  let f := likelihood q P
  let g (j : J) := log (l j)
  let H (i : Bool) (j : J) := if i then f j + g j else f j
  refine laplace_lower hq H (fun n i => mass P i * share (exp (n*R)) (mass l i))
    (F P l R) 0 2 (by norm_num) (fun n _ i => ?_) hε
  rw [pow_zero,mul_one]
  rcases (mass_nonneg hq.1 i).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact mul_nonneg (by norm_num) (mul_nonneg (mass_nonneg hp.1 _)
      (share_props (exp_pos _) (mass_nonneg hl _)).1.le)
  have hk k : 0 < q (i k) := (hq.1 _).lt_of_ne (fun he =>
    hz.ne' (prod_eq_zero (mem_univ k) he.symm))
  have he := mass_lower (i := i) l (fun k => hq' _ (hk k))
  have hf₀ := fluct_ge q H false i
  have hf₁ := fluct_ge q H true i
  have ht₀ : total f i - n*divergence q P ≤ fluct q H i := hf₀
  have ht₁ : total f i + total g i - n*(divergence q P + average q g) ≤ fluct q H i := by
    have hv : total (H true) i = total f i + total g i := by simp [H,total,sum_add_distrib]
    have hw : average q (H true) = divergence q P + average q g := by
      simp [H,average,mul_add,sum_add_distrib]; rfl
    rwa [hv,hw] at hf₁
  change divergence q P + max 0 (R + average q g) = F P l R at hh
  have ha : divergence q P ≤ F P l R := by linarith [le_max_left (0:ℝ) (R+average q g)]
  have hb : divergence q P + R + average q g ≤ F P l R := by
    linarith [le_max_right (0:ℝ) (R+average q g)]
  rw [change_likelihood hq hu hz, share, he, ← mul_assoc (2:ℝ), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_assoc, mul_assoc, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.1 _)
  rw [← mul_assoc,← exp_add,← exp_add, mul_add, mul_one, ← exp_add]
  change exp (total f i + (-(n*F P l R) - fluct q H i)) +
    exp (total f i + (-(n*F P l R) - fluct q H i) + (n*R+total g i)) ≤ 2
  exact (add_le_add (exp_le_one_iff.mpr (by
      linarith only [ht₀,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]))
    (exp_le_one_iff.mpr (by
      linarith only [ht₁,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]))).trans
      (by norm_num)

variable [DecidableEq J]

theorem type_volume (hn : 0 < n) :
    ∑ i : Fin n → J, mass (freq i) i ≤ (n+1:ℝ)^Fintype.card J := by
  rw [← sum_fiberwise_of_maps_to (g := bins (J := J) (n := n)) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : J → Fin (n+1), (1 : ℝ) := by
      refine sum_le_sum fun b _ => ?_
      by_cases he : ∃ i, bins i = b
      · obtain ⟨i,rfl⟩ := he
        have hq := freq_law hn i
        have h k (hk : k ∈ univ.filter (fun k => bins k = bins i)) :
            mass (freq k) k = mass (freq i) k := by
          have hf : freq k = freq i := by
            funext j
            rw [freq, (mem_filter.mp hk).2, freq]
          rw [hf]
        rw [sum_congr rfl h]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ =>
          mass_nonneg hq.1 k)).trans_eq ((Fintype.sum_pow (freq i) n).symm.trans
            (by rw [hq.2, one_pow]))
      · have hz : univ.filter (fun i => bins i = b) = ∅ := by
          ext i; simp [show bins i ≠ b from fun h => he ⟨i,h⟩]
        simp [hz]
    _ = _ := by simp

theorem block_upper (hp : law P) (hl : ∀ x j, 0 ≤ L x j)
    (h : safe P L R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, blockCost P L R n ≤ (n+1:ℝ)^Fintype.card J * exp (-n*(R-ε)) := by
  have hb := eventually_all.mpr (fun x => base_lower hp (hl x) R hε)
  filter_upwards [hb,eventually_gt_atTop 0] with n hh hn
  let b x := blockBase P (L x) R n
  let B (x : X) (i : Fin n → J) := mass (L x) i
  have hB x i : 0 ≤ B x i := mass_nonneg (hl x) _
  have hb' x : 0 < b x := (exp_pos _).trans_le (hh x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (type_volume (J := J) hn) (exp_pos _).le)
  rw [sum_mul]
  change ∑ i, mass P i * scalarMin B b i ≤ _
  refine sum_le_sum fun i _ => ?_
  have hq := freq_law hn i
  have hq' := mass_nonneg hq.1 i
  obtain ⟨ht,h₁,hx,_⟩ := scalarMin_spec hB hb' i
  rcases (mass_nonneg hp.1 i).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]; positivity
  have hs := (mass_pos_iff hn i hp.1).mp hz
  rw [change_mass hn i hs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq'
  rcases h _ hq hs with hd|⟨x,hx'⟩
  · exact (mul_le_of_le_one_right (exp_pos _).le h₁).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by simp)))
  · by_cases hu : supported (freq i) (L x)
    · apply le_of_mul_le_mul_right _ (exp_pos (-(n:ℝ)*(F P (L x) R+ε)))
      rw [mul_assoc]
      have he : B x i = exp (n * average (freq i) (fun j => log (L x j))) := mass_exp hn i hu
      apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hh x) ht).trans
        (hx x)) (exp_pos _).le).trans
      rw [he,← exp_add,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (hx' hu) (Nat.cast_nonneg (α := ℝ) n)]
    · have hz' : B x i = 0 := le_antisymm
        (not_lt.mp (mt (mass_pos_iff hn i (hl x)).mp hu)) (hB x i)
      have hk : scalarMin B b i ≤ 0 := nonpos_of_mul_nonpos_left
        ((hx x).trans_eq hz') (hb' x)
      exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hk).trans (exp_pos _).le

omit [DecidableEq J] in
theorem unsafe_witness (hp : law P) (h : ¬safe P L R) :
    ∃ q A, law q ∧ supported q P ∧ (∀ x, supported q (L x)) ∧ A < R ∧
      divergence q P ≤ A ∧
      ∀ x, divergence q P ≤ A + F P (L x) R + average q (fun j => log (L x j)) := by
  have hc : commonLetter P L := by by_contra hh; exact h (safe_all hh _)
  obtain ⟨q,hq,hq',hx⟩ := (saddle (masked_nonneg hp L) (masked_pos hp hc) (costs P L R)).2
  obtain ⟨hu,hv⟩ := supported_masked.mp hq'
  have hk (x : Option X) : divergence q P + average q (costs P L R x) ≤ gamma P L R := by
    rw [← divergence_masked hq hv]
    exact hx x
  refine ⟨q,gamma P L R,hq,hu,hv,lt_of_not_ge (mt (gamma_safe hp hc).mpr h),?_,fun x => ?_⟩
  · simpa [average,costs] using hk none
  · have hh := hk (some x)
    rw [cost_average hq] at hh
    linarith

theorem block_lower (hp : law P) (hl : ∀ x j, 0 ≤ L x j) (h : ¬safe P L R) :
    ∃ S : ℝ, S < R ∧ ∀ᶠ n : ℕ in atTop, exp (-n*S) ≤ blockCost P L R n := by
  obtain ⟨q,A,hq,hu,hv,ha,hd,hx⟩ := unsafe_witness hp h
  let H (x : Option X) (j : J) := likelihood q P j - x.elim 0 (fun x => log (L x j))
  let B (n : ℕ) (x : X) (i : Fin n → J) := mass (L x) i
  let b (n : ℕ) (x : X) := blockBase P (L x) R n
  let T (n : ℕ) (i : Fin n → J) := scalarMin (B n) (b n) i
  refine ⟨A+(R-A)/2,by linarith,laplace_lower hq H (fun n i => mass P i * T n i)
    A (Fintype.card J) 1 one_pos (fun n hn i => ?_) (by linarith)⟩
  have hb x : 0 < b n x := base_pos (mass_law hp n) (mass_nonneg (hl x)) (exp_pos _)
  have ht : 0 ≤ T n i := (scalarMin_spec (L := B n) (fun x i => mass_nonneg (hl x) i) hb i).1
  rw [one_mul]
  rcases (mass_nonneg hq.1 i).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (mass_nonneg hp.1 _) ht)
  let d := (n+1:ℝ)^Fintype.card J
  have hd' : 1 ≤ d := one_le_pow₀ (by simp)
  let U := total (likelihood q P) i + (-(n*A) - fluct q H i)
  have hu' : exp U / d ≤ T n i := by
    apply scalarMin_intro hb
    · rw [div_le_iff₀ (zero_lt_one.trans_le hd'), one_mul]
      apply le_trans _ hd'
      have hh := fluct_ge q H none i
      have he : H none = likelihood q P := by funext j; simp [H]
      rw [he,avg_likelihood] at hh
      unfold U
      exact exp_le_one_iff.mpr (by linarith only [hh,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)])
    intro x
    have hqk := (mass_pos_iff hn i hq.1).mp hz
    have he : B n x i = exp (total (fun j => log (L x j)) i) :=
      mass_lower (L x) (fun k => hv x _ (hqk _ ((freq_pos hn i _).mpr ⟨k,rfl⟩)))
    have hh := fluct_ge q H (some x) i
    change total (fun j => likelihood q P j - log (L x j)) i -
      n*average q (fun j => likelihood q P j - log (L x j)) ≤ _ at hh
    rw [total_diff,avg_diff,avg_likelihood] at hh
    have hk : b n x ≤ d * exp (-n*F P (L x) R) := by
      simpa only [b,blockBase,base,share,div_eq_mul_inv] using type_bound hn hp (hl x) R
    apply (mul_le_mul_of_nonneg_left hk (div_nonneg (exp_pos _).le (zero_le_one.trans hd'))).trans
    rw [← mul_assoc, div_mul_cancel₀ _ (zero_lt_one.trans_le hd').ne', he, ← exp_add,exp_le_exp]
    unfold U
    linarith only [hh,mul_le_mul_of_nonneg_left (hx x) (Nat.cast_nonneg (α := ℝ) n)]
  rw [change_likelihood hq hu hz, mul_assoc, ← exp_add, mul_left_comm d]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans_le hd')).mp hu' |>.trans_eq
    (mul_comm _ _)) (mass_nonneg hp.1 _)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
