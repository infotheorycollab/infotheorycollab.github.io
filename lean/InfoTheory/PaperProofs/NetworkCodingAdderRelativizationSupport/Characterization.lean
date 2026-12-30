import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Exponent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

theorem capacity_lower {A : ℝ → Prop} {R : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → r < R → A r) : ENNReal.ofReal R ≤ capacity A := by
  by_contra! ht
  have hn := ht.ne_top
  obtain ⟨r,hr,he⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hn).mp ht)
  have ha := h r (ENNReal.toReal_nonneg.trans hr.le) he
  have hb : ENNReal.ofReal r ≤ capacity A :=
    le_iSup_of_le r (le_iSup_of_le ha le_rfl)
  exact hr.not_ge ((ENNReal.ofReal_le_iff_le_toReal hn).mp hb)

theorem capacity_upper {A : ℝ → Prop} {R : ℝ}
    (h : ∀ r : ℝ, A r → r ≤ R) : capacity A ≤ ENNReal.ofReal R :=
  iSup_le fun r => iSup_le fun hr => ENNReal.ofReal_le_ofReal (h r hr)

theorem exponent_characterization {k : ℕ} (D : MultiSourceDAG V (k+1)) :
    capacity (Exact (Free (N := D))) =
      capacity (fun R => ∃ E, (k:ℝ)*R < E ∧ Exponent D R E) := by
  apply le_antisymm
  · apply capacity_mono
    intro R h
    exact ⟨_,lt_add_one _,h.exponent _⟩
  refine iSup_le fun R => iSup_le ?_
  rintro ⟨E,hE,h⟩
  exact capacity_lower fun r hr hR => expurgate h hr hR
    ((mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg k)).trans_lt hE)

open Lean in
run_cmd do
  for n in #[``capacity_lower, ``capacity_upper, ``exponent_characterization] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
