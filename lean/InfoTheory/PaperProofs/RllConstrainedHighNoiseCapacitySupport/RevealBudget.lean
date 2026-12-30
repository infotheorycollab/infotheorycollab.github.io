import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealPair

/-! The short-pair budget is a left Riemann sum. At most L tests
per starting site incur the bias surcharge 1/(2L). All more distant
pairs may be overcounted by T tests per site. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T n : ℕ}

lemma sum_deficit_upper (L : ℕ) (hl : 0 < L) :
    ∑ d : Fin L, deficit ((d.val:ℝ)/L) ≤ (L:ℝ)*(Real.log 2-1/2) := by
  have hp : (0:ℝ) < L := by positivity
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (0+(L:ℝ))) :
      x/L ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 hp.le,(div_le_one hp).mpr (by simpa using hx.2)⟩
  have hm : MonotoneOn (fun x : ℝ => deficit (x/L)) (Set.Icc 0 (0+(L:ℝ))) :=
    fun x hx y hy hxy => profile_bec.mono (hb x hx) (hb y hy)
      (div_le_div_of_nonneg_right hxy hp.le)
  have h := hm.sum_le_integral
  rw [intervalIntegral.integral_comp_div deficit hp.ne',zero_div,zero_add,div_self hp.ne',
    smul_eq_mul,integral_deficit] at h
  rw [Fin.sum_univ_eq_sum_range (fun d => deficit ((d:ℝ)/L)) L]
  simpa only [zero_add] using h

def secondSite (i : Fin T) (a : Fin (n+1) ⊕ Fin T) :=
  a.elim (fun d => jump i (n+1-d.val)) id

def secondBudget (n T : ℕ) (a : Fin (n+1) ⊕ Fin T) : ℝ :=
  a.elim (fun d => deficit ((d.val:ℝ)/(n+1)) + 1/(2*((n:ℝ)+1)))
    (fun _ => 1/((n:ℝ)+1)^2)

lemma secondBudget_nonneg (a : Fin (n+1) ⊕ Fin T) : 0 ≤ secondBudget n T a := by
  cases a with
  | inl d => exact add_nonneg (profile_bec.nonneg _) (by positivity)
  | inr j => exact div_nonneg zero_le_one (sq_nonneg _)

lemma secondBudget_sum (n T : ℕ) :
    ∑ a, secondBudget n T a ≤
      ((n:ℝ)+1)*(Real.log 2-1/2) + 1/2 + T/((n:ℝ)+1)^2 := by
  have h := sum_deficit_upper (n+1) (Nat.succ_pos n)
  simp only [Nat.cast_succ] at h
  rw [Fintype.sum_sum_type]
  simp only [secondBudget,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul]
  have he : ((n:ℝ)+1)*(1/(2*((n:ℝ)+1))) = 1/2 := by field_simp
  rw [he,mul_one_div]
  exact add_le_add (add_le_add h le_rfl) le_rfl

def bothRevealed (i j : Fin T) (m : Words T) :=
  if i = j then (0:ℝ) else inclusion {i,j} m

lemma both_nonneg (i j : Fin T) (m : Words T) : 0 ≤ bothRevealed i j m := by
  unfold bothRevealed inclusion
  split_ifs <;> norm_num

lemma both_probability (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (i j : Fin T) :
    av (revealLaw t ht hu T) (bothRevealed i j) ≤ t^2 := by
  by_cases h : i = j
  · have he : bothRevealed i j = fun _ => 0 := by funext m; simp [bothRevealed,h]
    rw [he,av_const]
    exact sq_nonneg _
  have he : bothRevealed i j = inclusion {i,j} := by funext m; simp [bothRevealed,h]
  rw [he,reveal_probability,card_pair h]

lemma two_budget (n : ℕ) (m : Words T) (i j : Fin T) (hij : i < j)
    (hm : keptMask m = {i,j}) :
    ∃ a : Fin (n+1) ⊕ Fin T, secondSite i a = j ∧ revealCost (cellLaw n T) m ≤
      secondBudget n T a := by
  by_cases h : j.val-i.val < n+1
  · let d : Fin (n+1) := ⟨n+1-(j.val-i.val),by omega⟩
    have he : jump i (n+1-d.val) = j := jump_eq (by dsimp [d]; omega)
    refine ⟨Sum.inl d,he,?_⟩
    have hd : (d.val:ℝ)/(n+1) = 1 - ((j.val-i.val:ℕ):ℝ)/(n+1) := by
      dsimp [d]
      rw [Nat.cast_sub h.le,Nat.cast_succ]
      field_simp
    simpa only [secondBudget, Sum.elim_inl,hd] using reveal_pair_short n m i j hij hm h
  exact ⟨Sum.inr j,rfl,reveal_pair_long n m i j hij hm (le_of_not_gt h)⟩

end
run_cmd do
  for result in #[``sum_deficit_upper, ``secondBudget_nonneg, ``secondBudget_sum,
      ``both_nonneg, ``both_probability, ``two_budget] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
