import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StationaryConverse
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Finite marginals of independent legal blocks, each followed by a zero,
started at a uniformly random offset. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n : ℕ} (P : ProbDist (Words n))

def paddedIndex (θ : Fin (n+1)) {T : ℕ} (j : Fin T) : Fin T :=
  ⟨(θ.val+j.val)/(n+1), by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr
    nlinarith [θ.isLt, j.isLt, Nat.mul_le_mul_left n (Nat.zero_lt_of_lt j.isLt)]⟩

def paddedRead (θ : Fin (n+1)) (T : ℕ) (x : Fin T → Words n) : Words T :=
  fun j => bitAt ((θ.val+j.val)%(n+1)) (x (paddedIndex θ j))

def paddedLaw (T : ℕ) : ProbDist (Words T) :=
  ((ProbDist.uniform (α := Fin (n+1))).prod (iidDist P T)).map
    (fun z => paddedRead z.1 T z.2)

lemma av_ext {A : Type} [Fintype A] {Q R : ProbDist A}
    (h : ∀ f, av Q f = av R f) : Q = R := by
  classical
  apply probDist_eq_of_pmf
  intro y
  simpa [av] using h (fun z => if z = y then 1 else 0)

lemma av_padded (T : ℕ) (f : Words T → ℝ) :
    av (paddedLaw P T) f =
      ∑ θ : Fin (n+1), (Fintype.card (Fin (n+1)) : ℝ)⁻¹ *
        av (iidDist P T) (f ∘ paddedRead θ T) := by
  unfold paddedLaw av
  rw [← sum_pmf_mul_comp, Fintype.sum_prod_type]
  simp only [ProbDist.prod, ProbDist.uniform, Function.comp_apply, mul_sum, mul_assoc,
    one_div]

lemma av_iid_init (T : ℕ) (f : (Fin T → Words n) → ℝ) :
    av (iidDist P (T+1)) (fun x => f (fun j => x j.castSucc)) = av (iidDist P T) f := by
  unfold av
  rw [← (Fin.snocEquiv fun _ : Fin (T+1) => Words n).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [iidDist, Fin.snocEquiv_apply, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, ← sum_mul, ← mul_sum, P.sum_one, mul_one]

lemma av_iid_tail (T : ℕ) (f : (Fin T → Words n) → ℝ) :
    av (iidDist P (T+1)) (fun x => f (fun j => x j.succ)) = av (iidDist P T) f := by
  unfold av
  rw [← (Fin.consEquiv fun _ : Fin (T+1) => Words n).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [iidDist, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_succ, Fin.cons_zero, ← sum_mul, P.sum_one, one_mul]

theorem padded_front (T : ℕ) :
    (paddedLaw P (T+1)).map (front T) = paddedLaw P T := by
  apply av_ext
  intro f
  rw [show av ((paddedLaw P (T+1)).map (front T)) f =
    av (paddedLaw P (T+1)) (f ∘ front T) from
      (sum_pmf_mul_comp _ _ _).symm, av_padded, av_padded]
  refine sum_congr rfl fun θ _ => ?_
  rw [← av_iid_init P T]
  rfl

theorem padded_back (T : ℕ) :
    (paddedLaw P (T+1)).map (back T) = paddedLaw P T := by
  apply av_ext
  intro f
  rw [show av ((paddedLaw P (T+1)).map (back T)) f =
    av (paddedLaw P (T+1)) (f ∘ back T) from
      (sum_pmf_mul_comp _ _ _).symm, av_padded, av_padded]
  conv => rhs; rw [← Equiv.sum_comp (finRotate (n+1))]
  refine sum_congr rfl fun θ _ => ?_
  by_cases h : θ = Fin.last n
  · subst θ
    rw [finRotate_last, ← av_iid_tail P T]
    have e : back T ∘ paddedRead (Fin.last n) (T+1) =
        fun x => paddedRead 0 T (fun j => x j.succ) := by
      funext x j
      simp only [Function.comp_apply, back, paddedRead, paddedIndex, Fin.val_last,
        Fin.val_succ, Fin.val_zero, zero_add, show n+(j.val+1) = j.val+(n+1) by omega,
        Nat.add_mod_right, Nat.add_div_right _ (Nat.succ_pos n)]
      rfl
    rw [Function.comp_assoc, e]
    rfl
  rw [← av_iid_init P T]
  have e : back T ∘ paddedRead θ (T+1) =
      fun x => paddedRead (finRotate (n+1) θ) T (fun j => x j.castSucc) := by
    funext x j
    simp only [Function.comp_apply, back, paddedRead, paddedIndex, Fin.val_succ,
      coe_finRotate_of_ne_last h, show θ.val+1+j.val = θ.val+(j.val+1) by omega]
    rfl
  rw [Function.comp_assoc, e]
  rfl

def sectionWord {N : ℕ} (i m : ℕ) (x : Words N) : Words m :=
  fun j => bitAt (i+j.val) x

lemma padded_window (N i m : ℕ) (h : i+m ≤ N) :
    (paddedLaw P N).map (sectionWord i m) = paddedLaw P m := by
  induction N generalizing i with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    apply probDist_eq_of_pmf
    intro y
    have one (Q : ProbDist (Words 0)) : Q.pmf y = 1 := by
      have hQ := Q.sum_one
      rw [sum_eq_single y] at hQ
      · exact hQ
      · exact fun a _ hne => False.elim (hne (Subsingleton.elim a y))
      · exact fun hn => False.elim (hn (mem_univ y))
    rw [one, one]
  | succ N ih =>
    by_cases hs : i+m ≤ N
    · have e : @sectionWord (N+1) i m = sectionWord i m ∘ front N := by
        funext x j
        simp [sectionWord, bitAt, front, show i+j.val < N by omega,
          show i+j.val < N+1 by omega] <;> rfl
      rw [e, ← map_comp_eq, padded_front, ih i hs]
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
    rw [e, ← map_comp_eq, padded_back, ih (i-1) (by omega)]

def paddedSource : StationaryInput where
  law := paddedLaw P
  window := padded_window P

theorem padded_legal (hP : ∀ x, 0 < P.pmf x →
    ∀ i, i+1 < n → bitAt i x = true → bitAt (i+1) x = false) :
    (paddedSource P).Legal := by
  intro T y hy i hi
  change 0 < (paddedLaw P T).pmf y at hy
  unfold paddedLaw ProbDist.map at hy
  dsimp only at hy
  obtain ⟨⟨θ,x⟩,_,hne⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
  split at hne
  next he =>
    change paddedRead θ T x = y at he
    subst y
    have hx : (∏ j, P.pmf (x j)) ≠ 0 := right_ne_zero_of_mul hne
    let a := θ.val+i
    let j : Fin T := ⟨i,by omega⟩
    let j' : Fin T := ⟨i+1,hi⟩
    simp only [bitAt, dite_eq_left (show i < T by omega), dite_eq_left hi]
    change bitAt (a%(n+1)) (x (paddedIndex θ j)) = true →
      bitAt ((θ.val+(i+1))%(n+1)) (x (paddedIndex θ j')) = false
    intro h
    have hl : a%(n+1) < n := by
      by_contra hn
      simp [bitAt,hn] at h
    have eq : θ.val+(i+1) = a%(n+1)+1 + (n+1)*(a/(n+1)) := by
      have ha := Nat.mod_add_div a (n+1)
      unfold a at *
      omega
    have hm := Nat.mod_eq_of_lt (show a%(n+1)+1 < n+1 by omega)
    have hd := Nat.div_eq_of_lt (show a%(n+1)+1 < n+1 by omega)
    have heq : paddedIndex θ j' = paddedIndex θ j := by
      apply Fin.ext
      change (θ.val+(i+1))/(n+1) = a/(n+1)
      rw [eq, Nat.add_mul_div_left _ _ (Nat.succ_pos n), hd, zero_add]
    rw [heq, eq, Nat.add_mul_mod_self_left, hm]
    by_cases hr : a%(n+1)+1 < n
    · exact hP _ (lt_of_le_of_ne (P.nonneg _) (Ne.symm (prod_ne_zero_iff.mp hx _
        (mem_univ _)))) _ hr h
    simp [bitAt,hr]
  next => contradiction

end
run_cmd do
  for result in #[``av_ext, ``av_padded, ``av_iid_init, ``av_iid_tail,
      ``padded_front, ``padded_back, ``padded_window, ``padded_legal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
