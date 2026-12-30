import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Matched
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameCapacity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Entropy
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
variable {α : Type} [Fintype α] {n m h k : ℕ} [NeZero h] {ρ q μ : ℝ}
noncomputable section

def frameWord (r : Fin h) (x : Word k) : Word (h*disp r k-h) :=
  segment (h-r.val) (h*disp r k-h) x

theorem disp_crop (r : Fin h) (k : ℕ) :
    (h*disp r k-h = 0 ∨ h-r.val + (h*disp r k-h) ≤ k) ∧ k ≤ h*disp r k-h + 2*h := by
  have he := disp_end r k
  have ht := (r + ⟨k%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).isLt
  generalize h*disp r k = d at he ⊢
  have hr := r.isLt
  by_cases hd : d ≤ h
  · exact ⟨Or.inl (Nat.sub_eq_zero_of_le hd),by omega⟩
  have ha := Nat.sub_add_cancel hr.le
  have hb := Nat.sub_add_cancel (le_of_not_ge hd)
  refine ⟨Or.inr ?_,?_⟩
  · have hlo := (Nat.le_add_right _ _).trans he.le
    exact Nat.le_of_add_le_add_left (a := r.val) (by
      rw [← add_assoc,add_comm r.val,ha,add_comm,hb]; exact hlo)
  · have hup := (Nat.le_add_left k r.val).trans he.ge
    apply hup.trans
    rw [two_mul,← add_assoc,hb]
    exact Nat.add_le_add_left ht.le _

def frameRate {P : ProbDist α} (A : BlockTest P n h) (r : Fin h) (i : α) (x : Word k) :=
  log (A.eval (disp r k) i (((List.ofFn x).drop (h-r.val)).take (h*disp r k-h)))

def penaltyAt (hr : ρ ∈ Interior) (P : ProbDist α) (Q : ∀ j, Guess α (h*j-h))
    (r : Fin h) (x : α → Word k) :=
  ∑ i, P.pmf i * cost (row hr (frameWord r (x i))) ((Q (disp r k)).law i)

def energyAt (hr : ρ ∈ Interior) (P : ProbDist α) (x : α → Word k) :=
  cost (Observation.effective hr P x) ProbDist.uniform

theorem frame_bound (hr : ρ ∈ Interior) (P : ProbDist α)
    (Q : ∀ j, Guess α (h*j-h)) (r : Fin h) (x : α → Word k) (hμ : 0 < μ) (c : ℕ) :
    log (prefixWeight μ c (disp r k)) + (k-2*(h:ℝ))*revealed ρ -
      penaltyAt hr P Q r x - energyAt hr P x ≤
    ∑ i, P.pmf i * ∑ y, (row hr (x i)).pmf y *
      frameRate (matched (n := n) P Q hμ c) r i y := by
  let j := disp r k
  let m := h*j-h
  let w := prefixWeight μ c j
  let g := ratio (Q j) P
  have ha : m = 0 ∨ h-r.val + m ≤ k := (disp_crop r k).1
  have he (i : α) : (∑ y, (row hr (x i)).pmf y *
      frameRate (matched (n := n) P Q hμ c) r i y) =
      log w + m*revealed ρ - cost (row hr (frameWord r (x i))) ((Q j).law i) -
        ∑ y, (row hr (x i)).pmf y * g (segment (h-r.val) m y) := by
    simp only [frameRate,matched,parse_segment]
    rw [segment_row hr ha (x i) (fun y => log (w*(((Q j).law i).pmf y /
      ((Q j).mean P).pmf y))),segment_row hr ha (x i) g]
    exact matched_identity hr (frameWord r (x i)) P (Q j) i (prefixWeight_pos hμ c j)
  have ho := ratio_test (Q j) P ha (Observation.effective hr P x) (Observation.effective_pos hr P x)
  have hv : ∑ i, P.pmf i * (∑ y, (row hr (x i)).pmf y * g (segment (h-r.val) m y)) ≤
      energyAt hr P x := by
    simp only [Observation.effective,Finset.sum_mul,mul_assoc] at ho
    rw [Finset.sum_comm] at ho
    simpa only [energyAt,g,Observation.effective,Finset.mul_sum] using ho
  have hk : (k:ℝ) ≤ m + 2*(h:ℝ) := by exact_mod_cast (disp_crop r k).2
  have hl := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hk)
    (revealed_pos hr.1 hr.2.le).le
  simp only [he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_one,one_mul]
  unfold penaltyAt
  exact sub_le_sub (sub_le_sub (add_le_add le_rfl hl) le_rfl) hv

end

run_cmd do
  for result in #[``disp_crop, ``frame_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
