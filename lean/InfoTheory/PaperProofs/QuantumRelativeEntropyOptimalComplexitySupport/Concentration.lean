module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Telescope
/-! Second-moment concentration of both empirical averages. -/
@[expose] public section
noncomputable section
open Finset Real Function
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Lobatto
variable {μ : Law} {I : Type} [DecidableEq I]

lemma law_mono (h : Atoms μ) {f g : ℝ → ℝ}
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 2, f x ≤ g x) : μ f ≤ μ g := by
  induction h with
  | point x hx => exact hp x hx
  | add h h' ih ih' => exact add_le_add ih ih'
  | scale c hc h ih => exact mul_le_mul_of_nonneg_left ih hc

lemma law_const (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (c : ℝ) : μ (fun _ => c) = c := by
  simpa [hμ] using law_linear h (fun _ => 1) id c 0

lemma law_sum (h : Atoms μ) (f g : ℝ → ℝ) :
    μ (fun x => f x+g x)=μ f+μ g := by simpa using law_linear h f g 1 1

lemma product_linear (h : Atoms μ) (f g : (I → ℝ) → ℝ) (a b : ℝ) (l : List I) (x : I → ℝ) :
    independent μ (fun y => a*f y + b*g y) l x =
      a*independent μ f l x+b*independent μ g l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [independent,ih]
    exact law_linear h _ _ _ _

lemma product_mono (h : Atoms μ) {f g : (I → ℝ) → ℝ} (l : List I) (x : I → ℝ)
    (hx : inRange x) (hp : ∀ y, inRange y → f y ≤ g y) :
    independent μ f l x ≤ independent μ g l x := by
  induction l generalizing x with
  | nil => exact hp x hx
  | cons i l ih =>
    rw [independent,independent]
    exact law_mono h fun z hz => ih _ (update_good hx i hz)

lemma product_const (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (c : ℝ)
    (l : List I) (x : I → ℝ) : independent μ (fun _ => c) l x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [independent,ih,law_const h hμ]

variable [Fintype I]
def residual (f : ℝ → ℝ) (l : List I) (x : I → ℝ) :=
  ∑ j ∈ l.toFinsetᶜ, f (x j)

lemma residual_step (f : ℝ → ℝ) {l : List I} {i : I} (hi : i ∉ l) (x : I → ℝ) (z : ℝ) :
    residual f l (update x i z)=residual f (i::l) x+f z := by
  have he : (i::l).toFinsetᶜ = l.toFinsetᶜ.erase i := by ext; simp [and_comm]
  unfold residual
  rw [he, ← sum_erase_add _ _ (show i ∈ l.toFinsetᶜ by simpa using hi),update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

lemma variance (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (f : ℝ → ℝ)
    (hf : μ f = 0) {L : ℝ} (hb : ∀ z ∈ Set.Icc (0:ℝ) 2, |f z| ≤ L)
    {l : List I} (hl : l.Nodup) (x : I → ℝ) :
    independent μ (fun y => (∑ j, f (y j))^2) l x ≤ (residual f l x)^2 + l.length * L^2 := by
  induction l generalizing x with
  | nil => simp [independent,residual]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [independent]
    let a := residual f (i::l) x
    let c := a^2 + (i::l).length * L^2
    have he : μ (fun z => 1*c + (2*a)*f z)=c := by
      rw [law_linear h (fun _ => c) f,law_const h hμ,hf];ring
    refine le_trans (b:=μ (fun z => 1*c + (2*a)*f z)) (law_mono h ?_) he.le
    intro z hz
    apply (ih hl (update x i z)).trans
    rw [residual_step f hi]
    change (a+f z)^2 + _ ≤ 1*c+_
    unfold c
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith [sq_le_sq.mpr ((hb z hz).trans (le_abs_self L))]

variable {B : ℕ}
def draws (B : ℕ) := (univ : Finset (Fin B)).toList
def meanLaw (B : ℕ) (μ : Law) (f : (Fin B → ℝ) → ℝ) :=
  independent μ f (draws B) (fun _ => 1)

lemma moment_bound (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (f : ℝ → ℝ)
    (hf : μ f = 0) {L : ℝ} (hb : ∀ z ∈ Set.Icc (0:ℝ) 2, |f z| ≤ L) :
    meanLaw B μ (fun y => (∑ j, f (y j))^2) ≤ B * L^2 := by
  simpa [meanLaw,draws,residual] using
    variance h hμ f hf hb (nodup_toList (univ : Finset (Fin B))) (fun _ => 1)

def phi (a z : ℝ) := log (1+a*z)

lemma log_diff {a x y : ℝ} (ha : 0 ≤ a) (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    phi a x-phi a y ≤ 2*|x-y| := by
  have hp : 0 < 1+a*x := by nlinarith
  have hq : 0 < 1+a*y := by nlinarith
  unfold phi
  rw [← Real.log_div hp.ne' hq.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  have hu := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) ha
  have hv := mul_le_mul_of_nonneg_right (show a ≤ 2*(1+a*y) by nlinarith) (abs_nonneg (x-y))
  nlinarith

def score (P : ℕ) (a r : ℝ) (x : Fin B → ℝ) :=
  ((∑ i, phi a (x i)) + P * phi a ((r-∑ i, x i)/P))/r

def target (B P : ℕ) (a r : ℝ) (μ : Law) :=
  (B * μ (phi a) + P * phi a 1)/r

def cost (a : ℝ) (μ : Law) (x : Fin B → ℝ) :=
  2*(∑ i, (phi a (x i) - μ (phi a)))^2 + 8*(∑ i, (x i-1))^2

variable {a r : ℝ} {P : ℕ}

lemma deviation_sq (ha : 0 ≤ a) (hp : 0 < P) (hp' : 2*B ≤ P)
    (hr : r = (B:ℝ)+P) {x : Fin B → ℝ} (hx : inRange x) :
    (r*(score P a r x - target B P a r μ))^2 ≤ cost a μ x := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp
  have hR : 0 < r := by rw [hr];positivity
  let y := (r-∑ i, x i)/P
  have hy : 1/2 ≤ y := by
    have ht : ∑ i, x i ≤ 2*(B:ℝ) :=
      (sum_le_sum (g:=fun _ => (2:ℝ)) (fun i _ => (hx i).2)).trans (by simp [mul_comm])
    have hu : 2*(B:ℝ) ≤ P := by exact_mod_cast hp'
    exact (le_div_iff₀ hP).mpr (by linarith)
  have hl : |phi a y - phi a 1| ≤ 2*|y-1| := by
    refine abs_sub_le_iff.mpr ⟨log_diff ha hy (by norm_num),?_⟩
    rw [abs_sub_comm y]
    exact log_diff ha (by norm_num) hy
  have he : (P:ℝ)*(y-1) = -(∑ i, (x i-1)) := by
    unfold y
    rw [mul_sub,mul_div_cancel₀ _ hP.ne',sum_sub_distrib]
    simp [hr];ring
  have hb : |(P:ℝ)*(phi a y-phi a 1)| ≤ |2*(∑ i, (x i-1))| := by
    rw [abs_mul,abs_of_pos hP,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul_of_nonneg_left hl hP.le).trans
    rw [mul_left_comm,← abs_of_pos hP,← abs_mul,he,abs_neg]
  have heq : r*(score P a r x - target B P a r μ) =
      (∑ i, (phi a (x i)-μ (phi a))) + P*(phi a y-phi a 1) := by
    unfold score target y
    rw [mul_sub,mul_div_cancel₀ _ hR.ne',mul_div_cancel₀ _ hR.ne',sum_sub_distrib]
    simp;ring
  rw [heq]
  unfold cost
  nlinarith only [sq_le_sq.mpr hb,
    sq_nonneg ((∑ i, (phi a (x i)-μ (phi a))) - P*(phi a y-phi a 1))]

lemma cost_bound (ha : 0 ≤ a) (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (hm : μ id=1) :
    meanLaw B μ (cost a μ) ≤ B*(2*(phi a 2)^2 + 8) := by
  have hz (z : ℝ) (h : z ∈ Set.Icc (0:ℝ) 2) : 0 ≤ phi a z ∧ phi a z ≤ phi a 2 := by
    unfold phi
    have ht := mul_nonneg ha h.1
    exact ⟨log_nonneg (by linarith),log_le_log (by linarith)
      (add_le_add_right (mul_le_mul_of_nonneg_left h.2 ha) _)⟩
  have hu : 0 ≤ μ (phi a) := (law_const h hμ 0).symm.le.trans (law_mono h fun z h => (hz z h).1)
  have hv : μ (phi a) ≤ phi a 2 :=
    (law_mono h (g:=fun _ => phi a 2) (fun z h => (hz z h).2)).trans (law_const h hμ _).le
  have he : μ (fun z => phi a z - μ (phi a))=0 := by
    simpa [law_const h hμ,sub_eq_add_neg] using law_linear h (phi a) (fun _ => μ (phi a)) 1 (-1)
  have he' : μ (fun z => z - 1)=0 := by
    simpa [hm,hμ,sub_eq_add_neg] using law_linear h id (fun _ => 1) 1 (-1)
  have h₁ := moment_bound (B:=B) h hμ _ he (L:=phi a 2)
    (fun z h => abs_le.mpr ⟨by linarith [(hz z h).1],by linarith [(hz z h).2]⟩)
  have h₂ := moment_bound (B:=B) h hμ _ he' (L:=1)
    (fun z h => abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
  unfold meanLaw cost at *
  rw [product_linear h]
  linarith


lemma mean_error (ha : 0 ≤ a) (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (hm : μ id=1)
    (hp : 0 < P) (hp' : 2*B ≤ P) (hr : r = (B:ℝ)+P)
    (hc : B*(2*(phi a 2)^2+8) ≤ (r/1000)^2/24)
    (f : (Fin B → ℝ) → ℝ)
    (hb : ∀ x, inRange x → f x ≤ 1)
    (hf : ∀ x, inRange x → |score P a r x-target B P a r μ| ≤ 1/1000 → f x ≤ 5/12) :
    meanLaw B μ f ≤ 11/24 := by
  have hr' : 0 < r := by rw [hr];positivity
  have hn : 0 < (r/1000)^2 := by positivity
  have he (x : Fin B → ℝ) (hx : inRange x) :
      f x ≤ 1*(5/12)+((r/1000)^2)⁻¹ * cost a μ x := by
    have hs := deviation_sq (μ:=μ) ha hp hp' hr hx
    by_cases e : |score P a r x-target B P a r μ| ≤ 1/1000
    · apply (hf x hx e).trans
      rw [one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((sq_nonneg _).trans hs))
    have hl : (r/1000)^2 ≤ cost a μ x := by
      apply le_trans _ hs
      apply sq_le_sq.mpr
      rw [abs_of_pos (by positivity : 0 < r/1000),abs_mul,abs_of_pos hr']
      linarith [mul_le_mul_of_nonneg_left ((lt_of_not_ge e).le) hr'.le]
    have hu : 1 ≤ ((r/1000)^2)⁻¹ * cost a μ x := by
      rw [inv_mul_eq_div,le_div_iff₀ hn];simpa using hl
    linarith [hb x hx]
  have hi : inRange (fun _ : Fin B => (1:ℝ)) := fun _ => by constructor <;> norm_num
  refine (product_mono h (draws B) _ hi he).trans ?_
  rw [product_linear h (fun _ => 5/12) (cost a μ), product_const h hμ]
  have hq := (cost_bound (B:=B) ha h hμ hm).trans hc
  have hu : ((r/1000)^2)⁻¹ * meanLaw B μ (cost a μ) ≤ 1/24 := by
    rw [inv_mul_eq_div,div_le_iff₀ hn];linarith
  unfold meanLaw at hu
  linarith
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
