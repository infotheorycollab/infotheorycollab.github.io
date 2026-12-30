import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PrefixNoise
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Site
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tally
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n j : ℕ}
noncomputable section

theorem selected_bit (x u : Word n) (hj : j < n) (h : u ⟨j,hj⟩ = true) :
    bit (extract u x) (rank u j) = x ⟨j,hj⟩ := by
  obtain ⟨m,hn⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from hj)
  subst n
  obtain ⟨⟨x₀,z⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (j+1) m).surjective x
  obtain ⟨⟨u₀,v⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (j+1) m).surjective u
  obtain ⟨⟨x,f⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) j 1).surjective x₀
  obtain ⟨⟨u,g⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) j 1).surjective u₀
  have e (a : Word 1) : a = one (a 0) := by funext i; exact congrArg a (Subsingleton.elim _ _)
  rw [e g] at h
  change joinSite u (g 0) v (center j m) = true at h
  rw [at_center] at h
  rw [e f,e g,h]
  change bit (extract (joinSite u true v) (joinSite x (f 0) z))
    (rank (joinSite u true v) (center j m).val) = joinSite x (f 0) z (center j m)
  rw [← digit_ofFn,ofFn_extract,rank_center,survivors_site,at_center,
    ← length_survivors x u,← Nat.add_zero (survivors x u).length,digit_append]
  simp [digit]

theorem initial_sum (a : Fin n → ℝ) (hj : j ≤ n) :
    (∑ i ∈ initial n j, a i) = ∑ i : Fin j, a (i.castLE hj) := by
  have he : initial n j = Finset.univ.map (Fin.castLEEmb hj) := by
    ext i
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact i.isLt
  rw [he,Finset.sum_map]
  rfl

theorem rank_as_sum (u : Word n) (hj : j ≤ n) :
    (rank u j:ℝ) = ∑ i ∈ initial n j, indicatorOf u i := by
  rw [initial_sum _ hj,rank,← Fin.sum_univ_eq_sum_range]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp [indicatorOf,bit,i.isLt.trans_le hj]
  rfl

theorem tally_rank (x u : Word n) (hj : j ≤ n) :
    tally (extract u x) (rank u j) = ∑ i ∈ initial n j, indicatorOf x i * indicatorOf u i := by
  induction j with
  | zero => simp [rank,tally,initial]
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    have he : initial n (j+1) = insert i (initial n j) := by
      ext a
      simp [initial,i,Fin.ext_iff]
      omega
    have hr : rank u (j+1) = rank u j + (if u i then 1 else 0) := by
      rw [rank,Finset.sum_range_succ]
      rw [bit,dif_pos (show j < n from hj)]
      rfl
    rw [he,Finset.sum_insert (by simp [initial,i]),← ih (by omega),hr,add_comm (_ * _)]
    cases h : u i
    · simp [indicatorOf,h]
    have ht := selected_bit x u hj h
    change bit (extract u x) (rank u j) = x i at ht
    simp only [tally,Finset.sum_range_succ,ht,indicatorOf,h,if_true,mul_one]

end

run_cmd do
  for result in #[``selected_bit, ``initial_sum, ``rank_as_sum, ``tally_rank] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
