import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeIntegers

/-! Simultaneously large lengths and a common positive rational slack. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open Mesh Real

variable {p δ : ℝ} {J : ℕ} {L : List (Piece p)}

lemma positive_margin (L : List (Piece p)) :
    ∃ ε > (0:ℝ), ∀ D ∈ L, (D.R:ℝ)+4*ε ≤ D.r := by
  induction L with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons D L ih =>
    obtain ⟨ε,he,hh⟩ := ih
    refine ⟨min ε ((D.r-D.R)/4),lt_min he (by linarith [D.margin.1]),?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl|ht
    · linarith [min_le_right ε ((T.r-T.R)/4)]
    · linarith [hh _ ht,min_le_left ε ((D.r-D.R)/4)]

lemma active_threshold (D : Piece p) (hδ : 0 < δ) (hJ : 0 < J)
    (hr : (D.R:ℝ)+4*δ ≤ D.r) :
    ∃ n : ℕ, ∀ m N, n ≤ m → n ≤ N → Aligned D m → Active D δ J m N := by
  obtain ⟨k,hk⟩ := Outer.eventually_large D.rate_mem D.scheme.n
  obtain ⟨l,hl⟩ := exists_nat_gt ((k:ℝ)/((D.e:ℝ)-D.b))
  obtain ⟨o,ho⟩ := exists_nat_gt ((J:ℝ)/δ)
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*log 2+1)/(δ*log 2))
  refine ⟨k+l+o+q+1,?_⟩
  intro m N hm hN ha
  have hp : 0 < m := by omega
  refine ⟨hp,hJ,?_,ha.1,ha.2,hr,?_,hk _ _ ?_ (by omega)⟩
  · rw [div_lt_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
    exact (div_lt_iff₀ hδ).mp (ho.trans_le (Nat.cast_le.mpr (show o ≤ m by omega)))
  · have ht := (div_lt_iff₀ (mul_pos hδ ln2)).mp
      (hq.trans_le (Nat.cast_le.mpr (show q ≤ m by omega)))
    exact ht.le.trans_eq (by ring)
  · have ht := (div_lt_iff₀ (sub_pos.mpr D.width)).mp
      (hl.trans_le (Nat.cast_le.mpr (show l ≤ m by omega)))
    exact Nat.cast_le.mp (show (k:ℝ) ≤ span m D by rw [ha.2,mul_comm];exact ht.le)

theorem family_threshold (L : List (Piece p)) (hδ : 0 < δ) (hJ : 0 < J)
    (hr : ∀ D ∈ L, (D.R:ℝ)+4*δ ≤ D.r) :
    ∃ n : ℕ, ∀ m N, n ≤ m → n ≤ N → ∀ D ∈ L, Aligned D m → Active D δ J m N := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons D L ih =>
    obtain ⟨k,hk⟩ := active_threshold D hδ hJ (hr D (by simp))
    obtain ⟨l,hl⟩ := ih (fun T ht => hr T (List.mem_cons_of_mem _ ht))
    refine ⟨k+l,?_⟩
    intro m N hm hN T hT
    rcases List.mem_cons.mp hT with rfl|ht
    · exact hk _ _ (by omega) (by omega)
    · exact hl _ _ (by omega) (by omega) T ht

open Lean in
run_cmd do
  for n in #[``positive_margin, ``active_threshold, ``family_threshold] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
