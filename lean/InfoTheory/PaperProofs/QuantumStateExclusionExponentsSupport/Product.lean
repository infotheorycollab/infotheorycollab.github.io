module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.FixedPoint

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J X : Type} [Fintype J] [Fintype X]
variable {P q : J → ℝ} {L : X → J → ℝ} {R S E : ℝ}

def jointCost (L : X → J → ℝ) (x : X) (j : J) := -log (L x j)

def productMoment (P : J → ℝ) (L : X → J → ℝ) (s : X → ℝ) :=
  ∑ j, masked P L j * ∏ x, (L x j) ^ (s x)

def jointValue (P : J → ℝ) (L : X → J → ℝ) :=
  saddleValue (masked P L) (jointCost L)

omit [Fintype J] in
theorem product_exp {j : J} (hl : ∀ x, 0 < L x j) (s : X → ℝ) :
    ∏ x, (L x j) ^ (s x) = exp (-1 * blend (jointCost L) s j) := by
  rw [blend,mul_sum,exp_sum]
  refine prod_congr rfl fun x _ => ?_
  rw [rpow_def_of_pos (hl x),jointCost]
  congr 1
  ring

theorem product_partition (P : J → ℝ) (L : X → J → ℝ) (s : X → ℝ) :
    productMoment P L s = partitionSum (masked P L) (blend (jointCost L) s) 1 := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hl : ∀ x, 0 < L x j
  · rw [product_exp hl]
  · simp [masked,hl]

theorem product_pos (hp : law P) (h : commonLetter P L) (s : X → ℝ) :
    0 < productMoment P L s := by
  rw [product_partition]
  exact partition_pos (masked_nonneg hp L) (masked_pos hp h) _ _

theorem gamma_dual (hp : law P) (h : commonLetter P L) (R : ℝ) :
    IsGreatest ((fun s : Option X → ℝ =>
      -(∑ x, s (some x) * F P (L x) R) - log (productMoment P L (s ∘ some))) ''
      probabilityLaws (Option X)) (gamma P L R) := by
  have he (s : Option X → ℝ) : pressure (masked P L) (costs P L R) s =
      -(∑ x, s (some x)*F P (L x) R) - log (productMoment P L (s ∘ some)) := by
    have hh : partitionSum (masked P L) (blend (costs P L R) s) 1 =
        exp (∑ x, s (some x)*F P (L x) R) * productMoment P L (s ∘ some) := by
      rw [product_partition,partitionSum,partitionSum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm,← exp_add]
      congr 2
      simp [blend,costs,jointCost,Fintype.sum_option,mul_sub,sum_sub_distrib]
    rw [pressure,hh,log_mul (exp_pos _).ne' (product_pos hp h _).ne',log_exp]
    ring
  have hg := (saddle (masked_nonneg hp L) (masked_pos hp h) (costs P L R)).1
  rwa [funext he] at hg

theorem joint_dual [Nonempty X] (hp : law P) (h : commonLetter P L) :
    IsGreatest ((fun s => -log (productMoment P L s)) '' probabilityLaws X) (jointValue P L) := by
  simp only [product_partition]
  exact (saddle (masked_nonneg hp L) (masked_pos hp h) (jointCost L)).1

omit [Fintype X] in
theorem joint_average (L : X → J → ℝ) (q : J → ℝ) (x : X) :
    average q (jointCost L x) = -average q (fun j => log (L x j)) := by
  simp [average,jointCost]

theorem gamma_simple [Nonempty X] (hp : law P) (h : commonLetter P L)
    (hl : ∀ x j, L x j ≤ 1) (hf : ∀ x, F P (L x) R = 0) :
    gamma P L R = jointValue P L := by
  have he (S : ℝ) : S ≤ gamma P L R ↔ S ≤ jointValue P L := by
    rw [gamma_iff hp h,jointValue,saddle_iff (masked_nonneg hp L) (masked_pos hp h)]
    simp only [supported_masked,and_imp]
    refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun _ =>
      forall_congr' fun hv => ?_
    rw [divergence_masked hq hv]
    simp_rw [joint_average,hf,add_zero]
    constructor
    · rintro (hk|⟨x,hx⟩)
      · let x := Classical.arbitrary X
        have hh : average q (fun j => log (L x j)) ≤ 0 := by
          apply sum_nonpos
          intro j _
          rcases (hq.1 j).eq_or_lt with hj|hj
          · simp [← hj]
          exact mul_nonpos_of_nonneg_of_nonpos hj.le (log_nonpos (hv x _ hj).le (hl x j))
        exact ⟨x,by linarith⟩
      · exact ⟨x,by linarith⟩
    · rintro ⟨x,hx⟩
      exact Or.inr ⟨x,by linarith⟩
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem simple_formula [Nonempty X] (hp : law P) (h : commonLetter P L)
    (hl : ∀ x j, L x j ≤ 1) (he : gamma P L E = E)
    (hu : ∀ x, supported P (L x) → E ≤ average P (jointCost L x)) :
    E = jointValue P L := by
  apply he.symm.trans
  refine gamma_simple hp h hl (fun x => ?_)
  by_cases hs : supported P (L x)
  · apply F_vanish hp
    have hh := hu x hs
    rw [joint_average] at hh
    linarith
  · exact F_missing hp hs _

theorem full_mask (hs : ∀ x, supported P (L x)) (hp : law P) : masked P L = P := by
  funext j
  rcases (hp.1 j).eq_or_lt with h|h
  · simp [masked,← h]
  · simp [masked,show ∀ x, 0 < L x j from fun x => hs x j h]

omit [Fintype X] in
theorem common_full (hs : ∀ x, supported P (L x)) (hp : law P) : commonLetter P L := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < P j := by
    by_contra! h
    have hk := sum_nonpos (s := univ) (fun j _ => h j)
    linarith [hp.2]
  exact ⟨j,hj,fun x => hs x j hj⟩

theorem pressure_eq_iff (hp : law P) (H : X → J → ℝ) (s : X → ℝ)
    (he : average P (blend H s) = E) :
    pressure P H s = E ↔ ∀ j, 0 < P j → blend H s j = E := by
  have ht := partition_pos hp.1 (by rw [hp.2]; norm_num) (blend H s) 1
  have hh : pressure P H s = E ↔ ∑ j, P j * exp (E-blend H s j) = 1 := by
    have hx : ∑ j, P j * exp (E-blend H s j) = exp E * partitionSum P (blend H s) 1 := by
      rw [partitionSum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm,← exp_add,neg_one_mul,sub_eq_add_neg]
    rw [hx,← exp_log ht, ← exp_add,← exp_zero,exp_injective.eq_iff,exp_zero]
    rw [pressure]; constructor <;> intro <;> linarith
  rw [hh]
  constructor
  · intro hv j hj
    by_contra hn
    have hk : (∑ i, P i * ((E-blend H s i)+1)) < ∑ i, P i * exp (E-blend H s i) :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (hp.1 i))
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr (Ne.symm hn))) hj⟩
    unfold average at he
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,hp.2,he,hv] at hk
    linarith
  · intro ha
    refine Eq.trans (sum_congr rfl (g := P) fun j _ => ?_) hp.2
    rcases (hp.1 j).eq_or_lt with h|h
    · simp [← h]
    · simp [ha j h]

/-- The scalar-product criterion for an exact log-Euclidean exponent.
D₀ is the common pure-versus-mixed divergence. -/
theorem equal_divergence [Nonempty X] (hp : law P) (hs : ∀ x, supported P (L x))
    (hl : ∀ x j, L x j ≤ 1) (he : gamma P L E = E)
    {D₀ : ℝ} (hd : ∀ x, average P (jointCost L x) = D₀) :
    E ≤ D₀ ∧ (E = D₀ ↔ ∃ s ∈ probabilityLaws X, ∃ c : ℝ,
      ∀ j, 0 < P j → ∏ x, (L x j) ^ (s x) = c) := by
  have h := common_full hs hp
  have hu : E ≤ D₀ := by
    rcases (gamma_iff hp h).mp he.ge P hp (fun _ h => h) hs with h₀|⟨x,hx⟩
    · rw [divergence_self] at h₀
      let x := Classical.arbitrary X
      rw [← hd x]
      exact h₀.trans (sum_nonneg fun j _ => by
        rcases (hp.1 j).eq_or_lt with hj|hj
        · simp [← hj]
        exact mul_nonneg hj.le (neg_nonneg.mpr (log_nonpos (hs x j hj).le (hl x j))))
    · have hk := hd x
      rw [joint_average] at hk
      rw [divergence_self] at hx
      linarith [F_nonneg hp (L x) E]
  have hv := simple_formula hp h hl he (fun x _ => hu.trans_eq (hd x).symm)
  rw [jointValue,full_mask hs hp] at hv
  have hg := (saddle hp.1 (by rw [hp.2]; norm_num) (jointCost L)).1
  rw [← hv] at hg
  have hk s (hs' : s ∈ probabilityLaws X) : average P (blend (jointCost L) s) = D₀ := by
    rw [average_blend]
    simp only [hd,← sum_mul,hs'.2,one_mul]
  refine ⟨hu,?_⟩
  constructor
  · intro ht
    obtain ⟨s,hs',hh⟩ := hg.1
    have ha := (pressure_eq_iff hp _ _ (hk s hs')).mp (hh.trans ht)
    exact ⟨s,hs',exp (-1*D₀),fun j hj => (product_exp (fun x => hs x _ hj) s).trans
      (by rw [ha j hj])⟩
  · rintro ⟨s,hs',c,hc⟩
    obtain ⟨i,hi,_⟩ := h
    have hh j (hj : 0 < P j) : blend (jointCost L) s j = blend (jointCost L) s i := by
      have he' := (hc j hj).trans (hc i hi).symm
      rw [product_exp (fun x => hs x _ hj),product_exp (fun x => hs x _ hi),
        exp_injective.eq_iff] at he'
      linarith
    have hi' : blend (jointCost L) s i = D₀ := by
      rw [← hk s hs', ← average_const hp (blend (jointCost L) s i)]
      refine sum_congr rfl fun j _ => ?_
      rcases (hp.1 j).eq_or_lt with hj|hj
      · simp [← hj]
      · rw [hh j hj]
    have hv' := (pressure_eq_iff hp _ _ (hk s hs')).mpr fun j hj => (hh j hj).trans hi'
    exact le_antisymm hu (hg.2 ⟨s,hs',hv'⟩)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
