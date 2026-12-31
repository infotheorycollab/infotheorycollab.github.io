module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Postselection
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Domination

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ}
variable {t : ℝ}
variable {σ : X → Op J} {R S T : ℝ}

theorem split_cost {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q)
    (ht : 0 < t) (B : ℝ) :
    p ≤ exp B * q + exp (-(t*B))*contribution t p q := by
  have hb := mul_nonneg (exp_pos B).le hq
  rcases le_or_gt p (exp B*q) with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (contribution_pos hp _ _)))
  have he := hb.trans_lt h
  have hk := log_lt_log (mul_pos (exp_pos _) (hs he)) h
  rw [log_mul (exp_pos _).ne' (hs he).ne',log_exp] at hk
  apply le_add_of_nonneg_of_le hb
  rw [contribution,mul_left_comm,← exp_add]
  exact le_mul_of_one_le_right hp (one_le_exp_iff.mpr (by nlinarith))

theorem sep_cost (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (ht : 0 < t)
    {N : Op (Fin n → J)} (hs : sepEffect N) (hn : N ≤ 1) (S : ℝ) :
    Q N (copies n a) ≤ exp (n*S)*obs (tensor n A) N +
      exp (-n * (t*(S-measuredR t A a))) := by
  obtain ⟨Y,i,E,hE,rfl⟩ := hs
  let := i
  have hh := product_moment ha hA ht hE hn
  rw [Q_sum,obs_sum]
  change ∑ y, Q (multi (E y)) (wordVec (fun _ => a)) ≤ _
  calc
    _ ≤ ∑ y, (exp (n*S)*obs (tensor n A) (multi (E y)) +
        exp (-(t*(n*S)))*contribution t (Q (multi (E y)) (copies n a)) (obs (tensor n A) (multi (E y)))) := by
      refine sum_le_sum fun y _ => ?_
      have h₀ : (multi (E y)).PosSemidef := by
        let F k := CFC.sqrt (E y k)
        have he : multi (E y) = (multi F)ᴴ * multi F := by
          have hk : (multi F)ᴴ = multi F := by
            ext j l
            simp only [multi,conjTranspose_apply,of_apply,star_prod]
            exact prod_congr rfl fun k _ => congrArg (fun B : Op J => B (j k) (l k))
              (sqrt_adj (E y k))
          rw [hk,multi_mul]
          exact congrArg multi (funext fun k => (CFC.sqrt_mul_sqrt_self _ (hE y k).nonneg).symm)
        rw [he]; exact posSemidef_conjTranspose_mul_self _
      have hu : star (copies n a) ⬝ᵥ copies n a = 1 := by rw [copies_inner,ha,one_pow]
      exact split_cost (Q_nonneg h₀ _) (obs_nonneg (tensor_psd hA.posSemidef) h₀)
        (likelihood_positive hu (tensor_pd hA) h₀) ht _
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq
        (by rw [← exp_add]; congr 1; ring)

theorem measured_choice (ha : star a ⬝ᵥ a = 1) (hσ : ∀ x, (σ x).PosDef)
    (hT : ∀ x, (σ x).trace = 1) (hd : ∀ x, measured (σ x) a < T) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, measuredR t (σ x) a < T := by
  have hh := eventually_all.mpr fun x => (measured_limit ha (hσ x) (hT x)).eventually (gt_mem_nhds (hd x))
  exact ((eventually_mem_nhdsWithin (α := ℝ) (a := 0) (s := Set.Ioi 0)).and hh).exists

theorem measured_inf [Nonempty X] (ha : star a ⬝ᵥ a = 1) (hσ : ∀ x, (σ x).PosDef)
    (hT : ∀ x, (σ x).trace = 1) :
    IsGLB {E | ∃ t, 0 < t ∧ IsGreatest (Set.range (fun x => measuredR t (σ x) a)) E}
      (univ.sup' univ_nonempty (fun x => measured (σ x) a)) := by
  constructor
  · rintro R ⟨t,ht,_,hu⟩
    exact sup'_le _ _ (fun x _ => (measured_le_R (hσ x) ha (hT x) ht).trans (hu ⟨x,rfl⟩))
  intro R h
  by_contra! h₀
  have hk x : measured (σ x) a < R :=
    (le_sup' (fun i => measured (σ i) a) (mem_univ x)).trans_lt h₀
  obtain ⟨t,ht,hh⟩ := measured_choice ha hσ hT hk
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => measuredR t (σ x) a) univ_nonempty
  exact (hh x).not_ge (h (show measuredR t (σ x) a ∈ _ from
    ⟨t,ht,⟨x,rfl⟩,by rintro _ ⟨y,rfl⟩; exact hx y (mem_univ _)⟩))

theorem sep_weak (ha : star a ⬝ᵥ a = 1) (hσ : ∀ x, (σ x).PosDef)
    (hT : ∀ x, (σ x).trace = 1) (hR : 0 < R) (hd : ∀ x, measured (σ x) a < R) :
    ∀ᶠ n : ℕ in atTop, ∀ M ∈ feasible X (Fin n → J), (∀ x, sepEffect (M x)) →
      exp (-n*R) ≤ risk (copies n a) (tensor n ∘ σ) 1 (fun _ => 1) M := by
  obtain ⟨t,ht,hx⟩ := measured_choice ha hσ hT hd
  let r : ℝ := Fintype.card X
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let ε := (4*(r+1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hu x : ∀ᶠ n : ℕ in atTop, ∀ N : Op (Fin n → J), sepEffect N → N ≤ 1 →
      obs (tensor n (σ x)) N ≤ exp (-n*R) → Q N (copies n a) ≤ 2*ε := by
    obtain ⟨S,h₁,h₂⟩ := exists_between (hx x)
    filter_upwards [strict_absorb (sub_pos.mpr h₂) ε⁻¹,
      strict_absorb (mul_pos ht (sub_pos.mpr h₁)) ε⁻¹] with n hn hk N hN he hv
    rw [mul_zero,exp_zero,inv_mul_lt_iff₀ hε,mul_one] at hn hk
    apply (sep_cost ha (hσ x) ht hN he S).trans
    have hl := mul_le_mul_of_nonneg_left hv (exp_pos ((n:ℝ)*S)).le
    rw [← exp_add,show (n:ℝ)*S + -n*R = -n*(R-S) by ring] at hl
    linarith
  filter_upwards [eventually_all.mpr hu,strict_absorb hR ε⁻¹] with n hn ht' M hM hs
  rw [mul_zero,exp_zero,inv_mul_lt_iff₀ hε,mul_one] at ht'
  by_contra! h
  obtain ⟨h₀,hh⟩ := risk_parts hM (copies n a) (ρ := tensor n ∘ σ)
    (fun x => tensor_psd (hσ x).posSemidef)
  have hm : ∑ x, Q (M x) (copies n a) ≤ r * (2*ε) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using (sum_le_sum (s := univ)
      fun x _ => hn x _ (hs x) (member_le hM x) ((hh x).trans h.le))
  have he : Q (1:Op (Fin n → J)) (copies n a) = 1 := size_unit (by rw [copies_inner,ha,one_pow])
  rw [remainder,Q_sub,he,Q_sum] at h₀
  have he' : 4*(r+1)*ε = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
