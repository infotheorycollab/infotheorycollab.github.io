import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorGame

/-! The pointwise one-step estimate tensorizes over the output word. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real Set
variable {p : ℝ} {n : ℕ}

def step (p : ℝ) (x z b : Bool) : ℝ :=
  if x=z then (if b=x then 1-p else p) else 1/2

theorem first (hp : 0 < p ∧ p < 1/2) (x : Bool) (T : Bool → ℝ) :
    ∃ g : Bool → ℝ, (∀ b, g b ∈ Icc (0:ℝ) 1) ∧ ∀ z : Bool,
      ∑ b, step p x z b*(T b-slope (criticalBias p)*score x z (g b)) ≤
      logMix p (T x) (T (!x)) + bernCost (criticalBias p) p := by
  obtain ⟨a,ha,b,hb,h₁,h₂⟩ := strategy hp (T x) (T (!x))
  refine ⟨fun u => if u=x then a else b,fun u => by dsimp only; split <;> assumption,fun z => ?_⟩
  unfold agree at h₁
  unfold differ at h₂
  cases x <;> cases z <;> norm_num [step,score,Fintype.sum_bool] at h₁ h₂ ⊢ <;>
    linarith only [h₁,h₂]

def cost (p : ℝ) (x : Word n) (φ : Word n → ℝ) :=
  log (∑ y, wordKernel p x y * exp (φ y))

theorem cost_succ (hp : 0 < p ∧ p < 1/2) (x : Word (n+1)) (φ : Word (n+1) → ℝ) :
    let T := fun b => cost p (Fin.tail x) (fun y => φ (Fin.cons b y))
    cost p x φ = logMix p (T (x 0)) (T (!(x 0))) := by
  intro T
  have h (b : Bool) : exp (T b) =
      ∑ y, wordKernel p (Fin.tail x) y * exp (φ (Fin.cons b y)) := by
    apply exp_log
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro y _
    refine mul_pos (Finset.prod_pos fun i _ => ?_) (exp_pos _)
    split <;> linarith [hp.1,hp.2]
  rw [cost,logMix,h,h,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  have he (b : Bool) (y : Word n) :
      wordKernel p x (Fin.cons b y) = (if b=x 0 then 1-p else p)*wordKernel p (Fin.tail x) y := by
    rw [wordKernel,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rfl
  simp only [Fin.consEquiv_apply,he,mul_assoc,← Finset.mul_sum]
  cases x 0 <;> simp [add_comm]

def pay (p : ℝ) (x z : Word n) (φ : Word n → ℝ) (F : Word n → Fin n → ℝ) :=
  ∑ y, midpointKernel p x z y *
    (φ y-slope (criticalBias p)*∑ k, score (x k) (z k) (F y k))

theorem pay_succ (p : ℝ) (x z : Word (n+1)) (φ : Word (n+1) → ℝ)
    (g : Bool → ℝ) (F : Bool → Word n → Fin n → ℝ) :
    pay p x z φ (fun y => Fin.cons (g (y 0)) (F (y 0) (Fin.tail y))) =
    ∑ b, step p (x 0) (z 0) b *
      (pay p (Fin.tail x) (Fin.tail z) (fun y => φ (Fin.cons b y)) (F b)
        - slope (criticalBias p)*score (x 0) (z 0) (g b)) := by
  rw [pay,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  let c := slope (criticalBias p)*score (x 0) (z 0) (g b)
  have hh : slope (criticalBias p)*score (x 0) (z 0) (g b) = ∑ y, midpointKernel p (Fin.tail x) (Fin.tail z) y*c := by
    rw [← Finset.sum_mul,midpoint_mass,one_mul]
  rw [pay,hh,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : midpointKernel p x z (Fin.cons b y) =
      step p (x 0) (z 0) b*midpointKernel p (Fin.tail x) (Fin.tail z) y := by
    rw [midpointKernel,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rfl
  simp only [Fin.consEquiv_apply,he,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.tail_cons]
  dsimp [c,Fin.tail]
  ring

theorem tensor (hp : 0 < p ∧ p < 1/2) (x : Word n) (φ : Word n → ℝ) :
    ∃ F : Word n → Fin n → ℝ, (∀ y k, F y k ∈ Icc (0:ℝ) 1) ∧
      ∀ z : Word n, pay p x z φ F ≤ cost p x φ + n*bernCost (criticalBias p) p := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0,by simp,fun z => ?_⟩
    simp [pay,cost,wordKernel,midpointKernel]
  | succ n ih =>
    let φ' := fun (b : Bool) (y : Word n) => φ (Fin.cons b y)
    let T := fun b => cost p (Fin.tail x) (φ' b)
    let E := bernCost (criticalBias p) p
    choose F hf hF using fun b => ih (Fin.tail x) (φ' b)
    obtain ⟨g,hg,hg'⟩ := first hp (x 0) T
    refine ⟨fun y => Fin.cons (g (y 0)) (F (y 0) (Fin.tail y)),?_,fun z => ?_⟩
    · intro y k
      cases k using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hg (y 0)
      | succ k => simpa only [Fin.cons_succ] using hf (y 0) (Fin.tail y) k
    rw [pay_succ,cost_succ hp]
    let w := fun b => step p (x 0) (z 0) b
    let a := fun b => slope (criticalBias p)*score (x 0) (z 0) (g b)
    have hw : ∑ b, w b = 1 := by
      cases hx : x 0 <;> cases hz : z 0 <;> norm_num [w,step,hx,hz,Fintype.sum_bool]
    calc
      _ ≤ ∑ b, w b * (T b-a b+n*E) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ?_
        · change pay p _ _ (φ' b) (F b)-a b ≤ _
          have h : pay p (Fin.tail x) (Fin.tail z) (φ' b) (F b) ≤ T b+n*E := hF b (Fin.tail z)
          linarith only [h]
        · dsimp [w,step]
          split_ifs <;> linarith [hp.1,hp.2]
      _ = (∑ b, w b*(T b-a b))+n*E := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul]
      _ ≤ _ := by
        have h : ∑ b, w b*(T b-a b) ≤ logMix p (T (x 0)) (T (!(x 0))) + E := hg' (z 0)
        change _ ≤ logMix p (T (x 0)) (T (!(x 0))) + ((n+1:ℕ):ℝ)*E
        push_cast
        linarith only [h]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``first,``cost_succ,``pay_succ,``tensor] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
