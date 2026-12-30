import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import Mathlib.Basic.ENNReal.Real
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

open Filter
open scoped ENNReal

abbrev Policy (N : MultiSourceDAG V K) :=
  ∀ {t M : ℕ}, Encoder N M (units V t) → Prop

def Free : Policy N := fun _ => True

def Exact (P : Policy N) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ᶠ t : ℕ in atTop,
    ∃ e : Encoder N (messages t R) (units V t), P e ∧ Decodes e univ

def WithLoss (P : Policy N) (R : ℝ) (ε : ℕ → ℝ) : Prop :=
  0 ≤ R ∧ ∀ᶠ t : ℕ in atTop,
    ∃ e : Encoder N (messages t R) (units V t), P e ∧
      ∃ S, Decodes e S ∧ loss S ≤ ε t

def Vanishing (P : Policy N) (R : ℝ) := ∀ ε : ℝ, 0 < ε → WithLoss P R (fun _ => ε)

def capacity (A : ℝ → Prop) : ℝ≥0∞ := ⨆ r : ℝ, ⨆ _ : A r, ENNReal.ofReal r

theorem capacity_mono {A B : ℝ → Prop} (h : ∀ r, A r → B r) :
    capacity A ≤ capacity B :=
  iSup_mono fun r => iSup_le fun hr => le_iSup_of_le (h r hr) le_rfl

theorem Exact.vanishes {P : Policy N} {R : ℝ} (h : Exact P R) : Vanishing P R := by
  intro ε he
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with t ht
  obtain ⟨a,ha,hd⟩ := ht
  exact ⟨a,ha,univ,hd,by simpa [loss] using he.le⟩

theorem Exact.mono {P Q : Policy N} (h : ∀ {t M : ℕ} (e : Encoder N M (units V t)), P e → Q e)
    {R : ℝ} (hr : Exact P R) : Exact Q R := by
  refine ⟨hr.1,?_⟩
  filter_upwards [hr.2] with t ht
  obtain ⟨a,ha,hd⟩ := ht
  exact ⟨a,h a ha,hd⟩

open Lean in
run_cmd do
  for n in #[``Policy, ``Free, ``Exact, ``WithLoss, ``Vanishing, ``capacity, ``capacity_mono, ``Exact.vanishes, ``Exact.mono] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
