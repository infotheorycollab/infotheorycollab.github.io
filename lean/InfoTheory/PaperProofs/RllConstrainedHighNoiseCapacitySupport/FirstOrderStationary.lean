import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLaw

/-! Stationarity and legality of the finite-dimensional first-order
chain, including the empty marginal. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable (Q : FirstOrder)

lemma FirstOrder.av_snoc (n : ℕ) (f : Words (n+2) → ℝ) :
    av (Q.law (n+2)) f = ∑ x : Words (n+1), (Q.law (n+1)).pmf x *
      ∑ b : Bool, Q.row (x (Fin.last n)) b * f (Fin.snoc x b) := by
  unfold av law
  rw [← (Fin.snocEquiv fun _ : Fin (n+2) => Bool).sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [Fin.snocEquiv_apply,weight_snoc,mul_sum,mul_assoc]

lemma unique_empty (P R : ProbDist (Words 0)) : P = R := by
  apply probDist_eq_of_pmf
  intro y
  have one (Q : ProbDist (Words 0)) : Q.pmf y = 1 := by
    have hQ := Q.sum_one
    rw [sum_eq_single y] at hQ
    · exact hQ
    · exact fun a _ hne => False.elim (hne (Subsingleton.elim a y))
    · exact fun hn => False.elim (hn (mem_univ y))
  rw [one,one]

lemma FirstOrder.front_law (n : ℕ) :
    (Q.law (n+1)).map (front n) = Q.law n := by
  cases n with
  | zero => exact unique_empty _ _
  | succ n =>
    apply av_ext
    intro f
    rw [show av ((Q.law (n+2)).map (front (n+1))) f =
        av (Q.law (n+2)) (f ∘ front (n+1)) from (sum_pmf_mul_comp _ _ _).symm,
      Q.av_snoc]
    have he (x : Words (n+1)) (b : Bool) : front (n+1) (Fin.snoc x b) = x := by
      funext i
      simp [front]
    simp only [Function.comp_apply,he,← sum_mul,Q.row_sum,one_mul]
    rfl

lemma FirstOrder.back_law (n : ℕ) :
    (Q.law (n+1)).map (back n) = Q.law n := by
  cases n with
  | zero => exact unique_empty _ _
  | succ n =>
    apply av_ext
    intro f
    unfold av
    rw [← sum_pmf_mul_comp,← (Fin.consEquiv fun _ : Fin (n+2) => Bool).sum_comp,
      Fintype.sum_prod_type,sum_comm]
    have he (x : Words (n+1)) (b : Bool) : back (n+1) (Fin.cons b x) = x := by
      funext i
      simp [back]
    refine sum_congr rfl fun x _ => ?_
    unfold law
    simp only [Fin.consEquiv_apply,he,Q.weight_cons,← sum_mul,Q.start_invariant]
    rfl

lemma stationary_sections (P : ∀ n, ProbDist (Words n))
    (hf : ∀ n, (P (n+1)).map (front n) = P n)
    (hb : ∀ n, (P (n+1)).map (back n) = P n) (N i m : ℕ) (h : i+m ≤ N) :
    (P N).map (sectionWord i m) = P m := by
  induction N generalizing i with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact unique_empty _ _
  | succ N ih =>
    by_cases hs : i+m ≤ N
    · have e : @sectionWord (N+1) i m = sectionWord i m ∘ front N := by
        funext x j
        simp [sectionWord, bitAt, front, show i+j.val < N by omega,
          show i+j.val < N+1 by omega]
      rw [e, ← map_comp_eq, hf, ih i hs]
    by_cases hi : i = 0
    · subst i
      have hm : m = N+1 := by omega
      subst m
      apply av_ext
      intro f
      unfold av
      rw [← sum_pmf_mul_comp]
      refine sum_congr rfl fun x _ => ?_
      have e : sectionWord 0 (N+1) x = x := by
        funext j
        simp [sectionWord,bitAt,j.isLt]
      rw [e]
    have e : @sectionWord (N+1) i m = sectionWord (i-1) m ∘ back N := by
      funext x j
      simp [sectionWord, bitAt, back, show i-1+j.val < N by omega,
        show i+j.val < N+1 by omega]
      exact congrArg x (Fin.ext (by simp; omega))
    rw [e, ← map_comp_eq, hb, ih (i-1) (by omega)]

def FirstOrder.source : StationaryInput where
  law := Q.law
  window := stationary_sections Q.law Q.front_law Q.back_law

theorem FirstOrder.legal : Q.source.Legal := by
  intro n x hx i hi h1
  cases n with
  | zero => omega
  | succ n =>
    by_contra! h2
    have h2' : bitAt (i+1) x = true := by cases h : bitAt (i+1) x <;> simp_all
    have h0 : Q.weight (n+1) x = 0 := by
      rw [weight]
      have he : Q.row (x (Fin.castSucc (⟨i,by omega⟩ : Fin n)))
          (x (Fin.succ (⟨i,by omega⟩ : Fin n))) = 0 := by
        have h1' : x ⟨i,by omega⟩ = true := by simpa [bitAt,show i < n+1 by omega] using h1
        have h3 : x ⟨i+1,hi⟩ = true := by simpa [bitAt,hi] using h2'
        change Q.row (x ⟨i,by omega⟩) (x ⟨i+1,hi⟩) = 0
        simp [h1',h3,row]
      rw [prod_eq_zero (mem_univ (⟨i,by omega⟩ : Fin n)) he,mul_zero]
    exact hx.ne' h0

end
run_cmd do
  for result in #[``FirstOrder.av_snoc, ``unique_empty, ``FirstOrder.front_law, ``FirstOrder.back_law,
      ``stationary_sections, ``FirstOrder.legal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
