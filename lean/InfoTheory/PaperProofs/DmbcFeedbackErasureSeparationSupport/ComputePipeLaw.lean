import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectPipe
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Model

/-! Embedded blocks of an independent experiment have the prescribed block law. -/
namespace InfoTheory.PaperProofs.Dmbc.Direct
open Finset Bridge Function
open scoped Classical
noncomputable section
variable {A B T : Type} [Fintype A] [Fintype B] {n N L : ℕ}

theorem embedded_law (μ : ProbDist A) (e : Fin n → Fin N) (he : Injective e) :
    HasLaw (iid μ N) (fun z => z ∘ e) (iidDist μ n) := by
  have fiber (u : Fin n → A) :
      ∑ z : Fin N → A, (iid μ N).pmf z * flag (z ∘ e = u) = (iidDist μ n).pmf u := by
    let g := extend e (fun i a => flag (a = u i)) (fun _ _ => (1:ℝ))
    have gg (i : Fin n) (a : A) : g (e i) a = flag (a = u i) := by
      unfold g; rw [he.extend_apply]
    have go (i : Fin N) (hi : i ∉ univ.image e) : ∀ a, g i a = 1 := by
      have : ¬∃ j, e j = i := by simpa using hi
      unfold g; rw [extend_apply' _ _ _ this]; intro a; rfl
    have fac (z : Fin N → A) : flag (z ∘ e = u) = ∏ i, g i (z i) := by
      rw [← prod_subset (subset_univ (univ.image e)) (fun i _ hi => go i hi _),
        prod_image he.injOn]
      by_cases h : z ∘ e = u
      · have hx (i) : z (e i) = u i := congrFun h i
        simp [gg,hx,flag,h]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      rw [flag,if_neg h]
      exact (prod_eq_zero (mem_univ j) (by rw [gg,flag,if_neg (show z (e j) ≠ u j from hj)])).symm
    simp only [iid,fac,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => μ.pmf a * g i a)]
    rw [← prod_subset (subset_univ (univ.image e)) (by
      intro i _ hi; simp [go i hi,μ.sum_one]),prod_image he.injOn]
    simp [gg,flag,iidDist]
  intro f
  rw [avg,avg]
  simp only [← fiber, sum_mul]
  rw [sum_comm (s := univ (α := Fin n → A))]
  refine sum_congr rfl fun z _ => ?_
  simp [flag]

def experiment [Nonempty B] (μ : ProbDist A) (N : ℕ) :
    ProbDist (B × (Fin N → A)) :=
  (ProbDist.uniform (α := B)).prod (iid μ N)

theorem experiment_avg [Nonempty B] (μ : ProbDist A) (N : ℕ) (f : B × (Fin N → A) → ℝ) :
    avg (experiment μ N) f =
      (∑ b, ∑ z, (iid μ N).pmf z * f (b,z)) / Fintype.card B := by
  rw [avg,Fintype.sum_prod_type]
  simp only [experiment,ProbDist.prod,ProbDist.uniform,one_mul,mul_assoc,
    ← mul_sum,div_eq_inv_mul]

theorem experiment_law [Nonempty B] (μ : ProbDist A) (e : Fin n → Fin N) (he : Injective e) :
    HasLaw (experiment (B := B) μ N) (fun a => a.2 ∘ e) (iidDist μ n) := by
  intro f
  rw [experiment_avg]
  change (∑ _ : B, avg (iid μ N) (f ∘ (fun z => z ∘ e))) / Fintype.card B = _
  rw [embedded_law μ e he f,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem avg_fail {J : Type} [Fintype J] (p : ProbDist A) (G : J → A → Prop)
    (δ : ℝ) (h : ∀ j, avg p (fun a => flag (¬ G j a)) ≤ δ) :
    avg p (fun a => flag (¬ ∀ j, G j a)) ≤ Fintype.card J * δ := by
  have aux (a : A) : flag (¬ ∀ j, G j a) ≤ ∑ j, flag (¬ G j a) := by
    by_cases h' : ∀ j, G j a
    · simp [flag,h']
    obtain ⟨j,hj⟩ := not_forall.mp h'
    have t := single_le_sum (f := fun j => flag (¬ G j a)) (fun j _ => flag_nn _) (mem_univ j)
    simpa [flag,hj,h'] using t
  refine (avg_le p aux).trans ?_
  rw [avg_sum p (fun j a => flag (¬ G j a))]
  simpa using sum_le_sum (s := univ) (fun j _ => h j)

variable {I X Y Z : Type} {M Xp Yp Zp : I → Type}
    [Fintype I] [Fintype Z] [∀ i, Fintype (Zp i)] [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]

theorem experiment_error (μ : ProbDist (Bundle Z Zp)) (φ : X → Z ≃ Y)
    (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
    (e : Enc M (Bundle Z Zp) (Bundle X Xp) N) (d : Dec M Y Yp N) :
    error φ ψ μ e d = avg (experiment μ N)
      (fun a => flag (¬success φ ψ e d a.1 a.2)) := by
  rw [experiment_avg,error]
  congr 1
  refine sum_congr rfl fun m _ => sum_congr rfl fun z _ => ?_
  by_cases h : success φ ψ e d m z <;> simp [flag,h]

end

run_cmd do
  for result in #[``embedded_law, ``experiment_law, ``experiment_error, ``avg_fail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc.Direct

