import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RowAffinity

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {m n : ℕ}

def bit (x : Word n) (i : ℕ) := if hi : i < n then x ⟨i,hi⟩ else false

def containsWord (x : Word n) (w : Word m) (a : ℕ) :=
  a+m ≤ n ∧ ∀ i < m, bit x (a+i) = bit w i

def mismatch (w : Word m) (j : ℕ) :=
  ((Finset.range (m-j)).filter fun i => bit w i ≠ bit w (i+j)).card

theorem separated {x z : Word n} {w : Word m} {a j : ℕ}
    (hx : containsWord x w a) (hz : containsWord z w (a+j)) :
    mismatch w j ≤ hammingDistVec x z := by
  by_cases hn : 0 < n
  · let f (i : ℕ) : Fin n := ⟨(a+j+i)%n,Nat.mod_lt _ hn⟩
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hi
      have hb := Finset.mem_range.mp hi
      have he : a+j+i < n := by have := hx.1; omega
      simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
      intro h
      have h' : bit x (a+j+i) = bit z (a+j+i) := by
        simp only [bit,dif_pos he]
        simpa only [f,Nat.mod_eq_of_lt he] using h
      rw [hz.2 i (by omega),show a+j+i=a+(i+j) by omega,hx.2 (i+j) (by omega)] at h'
      exact hm h'.symm
    · intro i hi k hk h
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have ha := hx.1
      have h' := congrArg Fin.val h
      simp only [f,Nat.mod_eq_of_lt (show a+j+i < n by omega),
        Nat.mod_eq_of_lt (show a+j+k < n by omega)] at h'
      omega
  have hm : m = 0 := by have := hx.1; omega
  subst m
  simp [mismatch]

theorem middle_cost {ρ : ℝ} (h : ρ ∈ Set.Ioo (0:ℝ) 1) {b j a : ℕ}
    (hj : 2*(j:ℝ) ≤ √((b:ℝ)+1))
    (w : Word m) (hw : 1 ≤ (mismatch w j:ℝ)*ρ^2)
    (x : ℕ → Word n) (hx : ∀ i ≤ b, containsWord (x i) w (a+i))
    (s : ProbDist (Word n)) (hs : ∀ y, 0 < s.pmf y) :
    (1-exp (-1/2))/4 ≤ ∑ i ∈ Finset.range (b+1), mass b i * cost (row h (x i)) s := by
  apply offset_affinity b j hj (fun i => row h (x i)) s (fun i => row_pos h _) hs
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  intro i hi
  rw [sub_sub_cancel]
  apply separated_affinity
  have he := hx (i+j) hi
  rw [← Nat.add_assoc] at he
  exact hw.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast separated (hx i (by omega)) he) (sq_nonneg _))

run_cmd do
  for result in #[``separated, ``middle_cost] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
