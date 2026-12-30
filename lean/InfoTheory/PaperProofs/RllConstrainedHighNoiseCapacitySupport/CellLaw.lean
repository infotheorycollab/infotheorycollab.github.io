import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellRead

/-! Finite laws of the repaired alternating source. A uniform offset
and one extra independent seed for the preceding cell make the window
laws stationary, including at a repaired cut. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

def fairSeed : ProbDist Bool := ProbDist.uniform

def cellLaw (n T : ℕ) : ProbDist (Words T) :=
  ((ProbDist.uniform (α := Fin (n+1))).prod (iidDist fairSeed (T+1))).map
    (fun z => cellRead z.1 T z.2)

variable (n : ℕ)

lemma av_cellLaw (T : ℕ) (f : Words T → ℝ) :
    av (cellLaw n T) f =
      ∑ θ : Fin (n+1), (Fintype.card (Fin (n+1)) : ℝ)⁻¹ *
        av (iidDist fairSeed (T+1)) (f ∘ cellRead θ T) := by
  unfold cellLaw av
  rw [← sum_pmf_mul_comp, Fintype.sum_prod_type]
  simp only [ProbDist.prod, ProbDist.uniform, Function.comp_apply, mul_sum, mul_assoc,
    one_div]

lemma av_seed_init (T : ℕ) (f : (Fin T → Bool) → ℝ) :
    av (iidDist fairSeed (T+1)) (fun x => f (fun j => x j.castSucc)) = av (iidDist fairSeed T) f := by
  unfold av
  rw [← (Fin.snocEquiv fun _ : Fin (T+1) => Bool).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [iidDist, Fin.snocEquiv_apply, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, ← sum_mul, ← mul_sum, fairSeed.sum_one, mul_one]

lemma av_seed_tail (T : ℕ) (f : (Fin T → Bool) → ℝ) :
    av (iidDist fairSeed (T+1)) (fun x => f (fun j => x j.succ)) = av (iidDist fairSeed T) f := by
  unfold av
  rw [← (Fin.consEquiv fun _ : Fin (T+1) => Bool).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [iidDist, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_succ, Fin.cons_zero, ← sum_mul, fairSeed.sum_one, one_mul]

theorem cell_front (T : ℕ) :
    (cellLaw n (T+1)).map (front T) = cellLaw n T := by
  apply av_ext
  intro f
  rw [show av ((cellLaw n (T+1)).map (front T)) f =
    av (cellLaw n (T+1)) (f ∘ front T) from
      (sum_pmf_mul_comp _ _ _).symm, av_cellLaw, av_cellLaw]
  refine sum_congr rfl fun θ _ => ?_
  rw [← av_seed_init (T+1)]
  rfl

theorem cell_back (T : ℕ) :
    (cellLaw n (T+1)).map (back T) = cellLaw n T := by
  apply av_ext
  intro f
  rw [show av ((cellLaw n (T+1)).map (back T)) f =
    av (cellLaw n (T+1)) (f ∘ back T) from
      (sum_pmf_mul_comp _ _ _).symm, av_cellLaw, av_cellLaw]
  conv => rhs; rw [← Equiv.sum_comp (finRotate (n+1))]
  refine sum_congr rfl fun θ _ => ?_
  by_cases h : θ = Fin.last n
  · subst θ
    rw [finRotate_last, ← av_seed_tail (T+1)]
    have e : back T ∘ cellRead (Fin.last n) (T+1) =
        fun x => cellRead (0 : Fin (n+1)) T (fun j => x j.succ) := by
      funext x j
      simp only [Function.comp_apply, back, cellRead, paddedIndex, Fin.val_last,
        Fin.val_succ, Fin.val_zero, zero_add, show n+(j.val+1) = j.val+(n+1) by omega,
        Nat.add_mod_right, Nat.add_div_right _ (Nat.succ_pos n)]
      rfl
    rw [Function.comp_assoc, e]
    rfl
  rw [← av_seed_init (T+1)]
  have e : back T ∘ cellRead θ (T+1) =
      fun x => cellRead (finRotate (n+1) θ) T (fun j => x j.castSucc) := by
    funext x j
    simp only [Function.comp_apply, back, cellRead, paddedIndex, Fin.val_succ,
      coe_finRotate_of_ne_last h, show θ.val+1+j.val = θ.val+(j.val+1) by omega]
    rfl
  rw [Function.comp_assoc, e]
  rfl

lemma cell_window (N i m : ℕ) (h : i+m ≤ N) :
    (cellLaw n N).map (sectionWord i m) = cellLaw n m := by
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
          show i+j.val < N+1 by omega]
      rw [e, ← map_comp_eq, cell_front, ih i hs]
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
    rw [e, ← map_comp_eq, cell_back, ih (i-1) (by omega)]

def cellSource : StationaryInput where
  law := cellLaw n
  window := cell_window n

theorem cellSource_legal (hn : 0 < n) : (cellSource n).Legal := by
  intro T y hy i hi
  change 0 < (cellLaw n T).pmf y at hy
  unfold cellLaw ProbDist.map at hy
  dsimp only at hy
  obtain ⟨⟨θ,x⟩,_,hne⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
  split at hne
  next he =>
    change cellRead θ T x = y at he
    subst y
    exact cellRead_legal hn θ T x i hi
  next => contradiction

end
run_cmd do
  for result in #[``av_cellLaw, ``av_seed_init, ``av_seed_tail,
      ``cell_front, ``cell_back, ``cell_window, ``cellSource_legal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
