import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.JointCapacity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StableProfile

/-! Sabag, Permuter and Kashyap, IEEE Trans. Inf. Theory 62(1), 2016,
pp. 8–22, doi:10.1109/TIT.2015.2495239. Definition 1 and Theorem 1,
equation (2), p. 10 of the published article. Only the capacity formula
is taken as a named hypothesis. The zero-error scheme is not needed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter Set
open scoped Topology
noncomputable section

abbrev FeedbackEncoder (n M : ℕ) :=
  ∀ i : Fin n, Fin M → (Fin i.val → Option Bool) → Bool

def feedbackWord {n M : ℕ} (f : FeedbackEncoder n M) (m : Fin M)
    (y : Fin n → Option Bool) : Words n :=
  fun i => f i m (fun j => y ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)

/-- The first input is free. Every possible feedback history must
produce an input word with no adjacent ones. -/
structure FeedbackCode (n M : ℕ) where
  enc : FeedbackEncoder n M
  legal : ∀ m y, LegalWord (feedbackWord enc m y)
  dec : (Fin n → Option Bool) → Fin M

def feedbackError (ε : ℝ) (hl : 0 ≤ ε) (hu : ε ≤ 1) {n M : ℕ} (c : FeedbackCode n M) :=
  (1:ℝ)/M * ∑ m : Fin M, ∑ y : Fin n → Option Bool,
    if c.dec y ≠ m then
      ∏ i : Fin n, (InfoTheory.bec ε hl hu).trans (feedbackWord c.enc m y i) (y i)
    else 0

/-- Bits, with the usual floor convention for the message count. -/
def feedbackAchievable (ε : ℝ) (hl : 0 ≤ ε) (hu : ε ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ c : ∀ n : ℕ, FeedbackCode n (max 1 ⌊(2:ℝ)^((n:ℝ)*R)⌋₊),
    Tendsto (fun n => feedbackError ε hl hu (c n)) atTop (𝓝 0)

def feedbackBits (ε : ℝ) (hl : 0 ≤ ε) (hu : ε ≤ 1) :=
  sSup {R | feedbackAchievable ε hl hu R}

/-- Published Theorem 1, equation (2), for non-complete erasure.
The binary entropy and the operational capacity here are both in bits. -/
def SabagPermuterKashyap2016 : Prop :=
  ∀ ε : ℝ, ∀ (hl : 0 ≤ ε) (hu : ε < 1),
    IsGreatest ((fun p : ℝ => (Real.binEntropy p/Real.log 2)/(p+1/(1-ε))) ''
      Icc 0 (1/2)) (feedbackBits ε hl hu.le)

def feedbackNats (t : ℝ) :=
  if h : 0 ≤ t ∧ t ≤ 1 then
    Real.log 2*feedbackBits (1-t) (sub_nonneg.mpr h.2) (sub_le_self _ h.1)
  else 0

def spkObjective (t p : ℝ) := t*Real.binEntropy p/(1+t*p)

lemma spk_units {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    Real.log 2*((Real.binEntropy p/Real.log 2)/(p+1/(1-(1-t)))) = spkObjective t p := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [sub_sub_cancel]
  unfold spkObjective
  field_simp
  ring

theorem spk_nats (spk : SabagPermuterKashyap2016) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    IsGreatest (spkObjective t '' Icc 0 (1/2)) (feedbackNats t) := by
  have h := spk (1-t) (sub_nonneg.mpr hu) (by linarith)
  unfold feedbackNats
  rw [dite_eq_left (show 0 ≤ t ∧ t ≤ 1 from ⟨ht.le,hu⟩)]
  constructor
  · obtain ⟨p,hp,he⟩ := h.1
    refine ⟨p,hp,?_⟩
    rw [← he,spk_units ht hp.1]
  rintro _ ⟨p,hp,rfl⟩
  rw [← spk_units ht hp.1]
  exact mul_le_mul_of_nonneg_left (h.2 ⟨p,hp,rfl⟩) (Real.log_pos (by norm_num)).le

end
run_cmd do
  for result in #[``spk_units, ``spk_nats] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
