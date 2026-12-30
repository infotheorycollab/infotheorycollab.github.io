import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalCost
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CycleCode

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K S : ℕ}
abbrev RivalDigit (K : ℕ) := Fin (K+1)
abbrev RivalDigits (M K : ℕ) := Fin M → RivalDigit K

def activeDigits (w : RivalDigits M K) := Finset.univ.filter fun k => w k ≠ 0

abbrev SparseDigits (M K S : ℕ) := {w : RivalDigits M K // (activeDigits w).card ≤ S}

abbrev SlotEncoding (M K S : ℕ) := Fin (S+1) → Option (Fin M × RivalDigit K)

def encodesDigits (w : RivalDigits M K) (e : SlotEncoding M K S) :=
  ∀ k d, some (k,d) ∈ Set.range e ↔ w k ≠ 0 ∧ w k = d

theorem sparse_slots (w : SparseDigits M K S) :
    ∃ e : SlotEncoding M K S, encodesDigits w.val e := by
  classical
  let A := ↥(activeDigits w.val)
  have hc : Fintype.card (Option A) ≤ Fintype.card (Fin (S+1)) := by
    simp only [Fintype.card_option,A,Fintype.card_coe,Fintype.card_fin]
    exact Nat.succ_le_succ w.property
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let g : Fin (S+1) → Option A := Function.invFun f
  have hg : Function.Surjective g := (Function.leftInverse_invFun f.injective).surjective
  refine ⟨fun s => (g s).map (fun a => (a.val,w.val a.val)),?_⟩
  intro k d
  constructor
  · rintro ⟨s,hs⟩
    cases h : g s with
    | none => simp [h] at hs
    | some a =>
      simp [h] at hs
      have ha : w.val a.val ≠ 0 := (Finset.mem_filter.mp a.property).2
      exact ⟨hs.1 ▸ ha,hs.1 ▸ hs.2⟩
  · rintro ⟨hk,rfl⟩
    let a : A := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    obtain ⟨s,hs⟩ := hg (some a)
    exact ⟨s,by simp [hs,a]⟩

theorem slots_unique {w v : RivalDigits M K} {e : SlotEncoding M K S}
    (hw : encodesDigits w e) (hv : encodesDigits v e) : w = v := by
  funext k
  by_cases h : w k = 0
  · by_cases g : v k = 0
    · exact h.trans g.symm
    · exact ((hw k _).mp ((hv k _).mpr ⟨g,rfl⟩)).2
  · exact ((hv k _).mp ((hw k _).mpr ⟨h,rfl⟩)).2.symm

theorem sparse_card (M K S : ℕ) :
    Fintype.card (SparseDigits M K S) ≤ (M*(K+1)+1)^(S+1) := by
  classical
  choose f hf using (sparse_slots (M:=M) (K:=K) (S:=S))
  have h : Function.Injective f := by
    intro w v he
    exact Subtype.ext (slots_unique (hf w) (he.symm ▸ hf v))
  simpa [SlotEncoding,RivalDigit,Fintype.card_fun] using Fintype.card_le_of_injective f h

end
open Lean Elab Command in
run_cmd do
  for result in #[``sparse_slots,``sparse_card,``slots_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K : ℕ}

def rivalScale (τ : ℝ) (w : RivalDigits M K) : RivalVector M := fun k => τ*(w k).val

def rivalBudget (τ : ℝ) := ⌊(3/2:ℝ)/τ^2⌋₊

theorem sparse_of_energy {τ : ℝ} (ht : 0 < τ) (w : RivalDigits M K)
    (he : rivalEnergy (rivalScale τ w) ≤ 3/2) :
    (activeDigits w).card ≤ rivalBudget τ := by
  have h : (activeDigits w).card * τ^2 ≤ rivalEnergy (rivalScale τ w) := by
    calc
      _ = ∑ _k ∈ activeDigits w, τ^2 := by simp
      _ ≤ ∑ k ∈ activeDigits w, rivalScale τ w k ^ 2 := by
        refine Finset.sum_le_sum fun k hk => pow_le_pow_left₀ ht.le ?_ _
        have hne : w k ≠ 0 := (Finset.mem_filter.mp hk).2
        have h₀ : 1 ≤ ((w k).val:ℝ) := by
          exact_mod_cast (show 1 ≤ (w k).val from Nat.pos_of_ne_zero (fun hz => hne (Fin.ext hz)))
        exact le_mul_of_one_le_right ht.le h₀
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos ht)).mpr (h.trans he))

theorem stop_energy (w : RivalVector M) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1/2)
    (s : Finset (Fin M)) (hs : 5/4 < ∑ k ∈ s, w k ^ 2) :
    ∃ t ⊆ s, 5/4 < ∑ k ∈ t, w k ^ 2 ∧ ∑ k ∈ t, w k ^ 2 ≤ 3/2 := by
  induction s using Finset.induction_on with
  | empty => norm_num at hs
  | @insert a s ha ih =>
    by_cases h : 5/4 < ∑ k ∈ s, w k ^ 2
    · obtain ⟨t,ht,h₁,h₂⟩ := ih h
      exact ⟨t,ht.trans (Finset.subset_insert _ _),h₁,h₂⟩
    · refine ⟨_,Finset.Subset.refl _,hs,?_⟩
      rw [Finset.sum_insert ha]
      nlinarith [(hw a).1,(hw a).2]

theorem bounded_witness {τ : ℝ} (ht : 0 < τ) (w : RivalDigits M K)
    (hw : ∀ k, 0 ≤ rivalScale τ w k ∧ rivalScale τ w k ≤ 1/2) :
    ∃ v : SparseDigits M K (rivalBudget τ),
      rivalEnergy (rivalScale τ v.val) ≤ 3/2 ∧ (∀ k, v.val k = 0 ∨ v.val k = w k) ∧
        (rivalEnergy (rivalScale τ v.val) ≤ 5/4 → v.val = w) := by
  by_cases h : rivalEnergy (rivalScale τ w) ≤ 5/4
  · have hh : rivalEnergy (rivalScale τ w) ≤ 3/2 := by linarith
    exact ⟨⟨w,sparse_of_energy ht w hh⟩,hh,fun _ => Or.inr rfl,fun _ => rfl⟩
  obtain ⟨t,_,h₁,h₂⟩ := stop_energy _ hw Finset.univ (lt_of_not_ge h)
  let v := fun k => if k ∈ t then w k else 0
  have he : rivalEnergy (rivalScale τ v) = ∑ k ∈ t, (rivalScale τ w k)^2 := by
    have hx (k) : (rivalScale τ v k)^2 = if k ∈ t then (rivalScale τ w k)^2 else 0 := by
      by_cases hk : k ∈ t <;> simp [rivalScale,v,hk]
    simp [rivalEnergy,hx]
  have hh := he.le.trans h₂
  refine ⟨⟨v,sparse_of_energy ht v hh⟩,hh,fun k => ?_,fun hl => ?_⟩
  · change v k = 0 ∨ v k = w k
    unfold v
    split <;> simp
  · exact False.elim (h₁.not_ge (he.ge.trans hl))

end
open Lean Elab Command in
run_cmd do
  for result in #[``sparse_of_energy,``stop_energy,``bounded_witness] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K : ℕ} {τ : ℝ}

structure RivalGrid (K : ℕ) (τ : ℝ) : Prop where
  pos : 0 < τ
  small : τ < 1/2
  top : τ*K = 1/2

def scoreDigits (K : ℕ) (τ : ℝ) (i : Fin M) (z : RivalVector M) : RivalDigits M K :=
  fun k => if k = i then 0 else clippedCount K (z k / τ)

def resetWeights (w : RivalVector M) : RivalVector M :=
  if rivalEnergy w ≤ 5/4 then w else 0

theorem digit_range (ht : RivalGrid K τ) (w : RivalDigits M K) (k : Fin M) :
    0 ≤ rivalScale τ w k ∧ rivalScale τ w k ≤ 1/2 := by
  have hp := ht.pos
  unfold rivalScale
  refine ⟨by positivity,le_trans ?_ ht.top.le⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show (w k).val ≤ K by omega)) hp.le

theorem digit_positive (ht : RivalGrid K τ) (i k : Fin M) (z : RivalVector M)
    (h : scoreDigits K τ i z k ≠ 0) :
    rivalScale τ (scoreDigits K τ i z) k ≤ z k := by
  have hk : k ≠ i := by intro he; simp [he,scoreDigits] at h
  have ha : 0 < (scoreDigits K τ i z k).val := Nat.pos_of_ne_zero (fun hz => h (Fin.ext hz))
  rw [rivalScale,mul_comm,← le_div_iff₀ ht.pos]
  exact clipped_lower (by simp [scoreDigits,hk]) ha

theorem digit_below (ht : RivalGrid K τ) {i k : Fin M} (hk : k ≠ i) (z : RivalVector M)
    (h : rivalScale τ (scoreDigits K τ i z) k < 1/2) :
    z k ≤ rivalScale τ (scoreDigits K τ i z) k + τ := by
  have ha : (scoreDigits K τ i z k).val < K := by
    by_contra! hh
    have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hh) ht.pos.le
    exact h.not_ge (ht.top.ge.trans hc)
  have hl := clipped_upper (a:=z k/τ) (by simp [scoreDigits,hk]) ha
  unfold rivalScale
  linarith [(div_le_iff₀ ht.pos).mp hl]

structure ScoreWitness (K : ℕ) (τ : ℝ) (i : Fin M) (z : RivalVector M)
    (v : SparseDigits M K (rivalBudget τ)) : Prop where
  energy : rivalEnergy (rivalScale τ v.val) ≤ 3/2
  kept : ∀ k, v.val k = 0 ∨ v.val k = scoreDigits K τ i z k
  normal : rivalEnergy (rivalScale τ v.val) ≤ 5/4 → v.val = scoreDigits K τ i z

theorem exists_score_witness (ht : RivalGrid K τ) (i : Fin M) (z : RivalVector M) :
    ∃ v, ScoreWitness K τ i z v := by
  obtain ⟨v,h₁,h₂,h₃⟩ := bounded_witness ht.pos (scoreDigits K τ i z) (digit_range ht _)
  exact ⟨v,h₁,h₂,h₃⟩

theorem valid_reset (ht : RivalGrid K τ) {i : Fin M} {z : RivalVector M}
    {v : SparseDigits M K (rivalBudget τ)} (hv : ScoreWitness K τ i z v) :
    ValidRival i (resetWeights (rivalScale τ v.val)) := by
  unfold resetWeights
  split
  · rename_i h
    refine ⟨?_,digit_range ht _,h⟩
    rw [hv.normal h]
    simp [rivalScale,scoreDigits]
  · constructor
    · rfl
    · intro k
      norm_num
    · norm_num [rivalEnergy]

end
open Lean Elab Command in
run_cmd do
  for result in #[``digit_range,``digit_positive,``digit_below,``exists_score_witness,
    ``valid_reset] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
