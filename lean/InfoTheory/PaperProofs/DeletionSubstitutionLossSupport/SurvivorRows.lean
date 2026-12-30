import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RowAffinity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conditional

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {n m : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

noncomputable def flipped (x : Word n) (g : List Bool → ℝ) :=
  ∑ y, (row hr x).pmf y * g (List.ofFn y)

theorem flipped_ext {x : Word n} {z : Word m} (h : List.ofFn x = List.ofFn z)
    (g : List Bool → ℝ) : flipped hr x g = flipped hr z g := by
  have hn : n = m := by simpa using congrArg List.length h
  subst m
  rw [List.ofFn_injective h]

theorem flipped_append (x : Word n) (z : Word m) (g : List Bool → ℝ) :
    flipped hr (Fin.append x z) g =
      flipped hr x (fun l => flipped hr z (fun r => g (l++r))) := by
  unfold flipped
  rw [word_sum]
  simp only [row,dmcRow,append_flips,ofFn_append,Finset.mul_sum,mul_assoc]

theorem extract_flip (x u : Word n) (g : List Bool → ℝ) :
    ∑ y, (row hr x).pmf y * g (survivors y u) = flipped hr (extract u x) g := by
  induction n generalizing g with
  | zero =>
    have h (y : Word 0) : survivors y u = [] := by simp [survivors]
    have h0 (y : Word (count u)) : List.ofFn y = [] := by
      apply List.eq_nil_iff_length_eq_zero.mpr
      rw [List.length_ofFn]; simp [count,survivors]
    simp only [flipped,h,h0,← Finset.sum_mul,ProbDist.sum_one]
  | succ n ih =>
    obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective x
    obtain ⟨⟨v,a⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective u
    obtain ⟨b,rfl⟩ : ∃ b, bit b = a := ⟨a 0, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
    change ∑ y, (row hr (Fin.append l r)).pmf y * g (survivors y (Fin.append v (bit b))) =
      flipped hr (extract (Fin.append v (bit b)) (Fin.append l r)) g
    rw [word_sum]
    have he (y : Word n) (z : Word 1) :
        (row hr (Fin.append l r)).pmf (Fin.append y z) = (row hr l).pmf y * (row hr r).pmf z :=
      append_flips _ _ _ _ _
    simp only [he,survivors_append,mul_assoc,← Finset.mul_sum]
    cases b
    · have hz (z : Word 1) : survivors z (bit false) = [] := rfl
      have hx : List.ofFn (extract (Fin.append v (bit false)) (Fin.append l r)) =
          List.ofFn (extract v l) := by
        rw [ofFn_extract,ofFn_extract,survivors_append,hz,List.append_nil]
      simp only [hz,List.append_nil,← Finset.sum_mul,ProbDist.sum_one,one_mul]
      rw [flipped_ext hr hx,ih]
    have hz (z : Word 1) : survivors z (bit true) = List.ofFn z := by simp [survivors,bit,List.ofFn_succ]; rfl
    have hx : List.ofFn (extract (Fin.append v (bit true)) (Fin.append l r)) =
        List.ofFn (Fin.append (extract v l) r) := by
      rw [ofFn_extract,ofFn_append,ofFn_extract,survivors_append,hz]
    simp only [hz]
    rw [flipped_ext hr hx,flipped_append]
    exact ih l v (fun w => flipped hr r (fun t => g (w++t)))

theorem masks_first (x : Word n) (g : Output n → ℝ) :
    ∑ y, (channel hr hq n).trans x y * g y =
      ∑ u, (masks hq n).pmf u * flipped hr (extract u x) (fun z => g (padded n z)) := by
  rw [output_expectation]
  simp_rw [← extract_flip hr x]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

run_cmd do
  for result in #[``flipped_ext, ``flipped_append, ``extract_flip, ``masks_first] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
