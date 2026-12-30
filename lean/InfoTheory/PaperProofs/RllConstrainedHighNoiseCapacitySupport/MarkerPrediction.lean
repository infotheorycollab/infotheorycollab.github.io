import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenAfter
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkedPath

/-! The count of positions before a visible marker does not affect
the law of the following bit once the suffix from that marker is known. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section
variable {X : Type} [Fintype X] {B : Blocks X} {M n : ℕ}
  (hm : B.Marked M) {w : Words n}

include hm in
lemma Blocks.has_marker {z : ℕ → B.State} (h : B.chain.Traces w z) (hn : M+3 ≤ n) :
    ∃ i, i+3 < n ∧ FourZeros w i := by
  have hu := hm.upper (z 0).1
  by_cases he : (z 0).2.val = 0
  · have hl := hm.lower (z 0).1
    exact ⟨0,by omega,(Blocks.trace_marker hm h 0 (by omega)).mpr he⟩
  let d := B.last (z 0).1-(z 0).2.val
  have hd : (z 0).2.val+d = B.last (z 0).1 := by unfold d; omega
  have hi : d+1+3 < n := by omega
  refine ⟨d+1,hi,(Blocks.trace_marker hm h _ hi).mpr ?_⟩
  apply (Blocks.step_zero (B := B) (z := z d) (y := z (d+1)) (h d (by omega)).2).mpr
  have hh := Blocks.trace_read h (i := 0) (j := d) (by omega) hd.le
  rw [zero_add] at hh
  rw [hh.2.1,hh.1,hd]

include hm in
lemma Blocks.before_marker (hi : 3 < n) (hz : FourZeros w 0) {z : B.State}
    (hp : 0 < B.chain.after z w) : z.2.val = B.last z.1 := by
  unfold HiddenBinary.after at hp
  obtain ⟨y,hy,h'⟩ := av_pos_witness hp
  obtain ⟨u,rfl,hu⟩ := HiddenBinary.future_path (H := B.chain) h'
  exact (Blocks.step_zero (B := B) (z := z) (y := u 0) hy).mp
    ((Blocks.trace_marker hm hu 0 hi).mp hz)

lemma Blocks.last_after {z : B.State} (he : z.2.val = B.last z.1) (w : Words n) :
    B.chain.after z w = av B.fresh (fun x => (B.chain.future n (B.start x)).pmf w) := by
  obtain ⟨x,i⟩ := z
  have hi : i = Fin.last (B.last x) := Fin.ext he
  subst i
  exact B.restart x _

include hm in
lemma Blocks.marker_predicts (b : Bool) (i : ℕ) (hi : i+3 < n) (hz : FourZeros w i) :
    ∃ p, B.chain.Predicts w b p := by
  induction i generalizing n with
  | zero =>
    let F := fun {r : ℕ} (u : Words r) => av B.fresh (fun x =>
      (B.chain.future r (B.start x)).pmf u)
    refine ⟨F (Fin.snoc w b : Words (n+1))/F w, ?_⟩
    intro z
    rcases (B.chain.after_nonneg z w).eq_or_lt with he|hp
    · rw [B.chain.after_zero z w b he.symm,← he,zero_mul]
    have hl := Blocks.before_marker hm hi hz hp
    rw [Blocks.last_after hl w] at hp
    rw [Blocks.last_after hl,Blocks.last_after hl]
    exact (mul_div_cancel₀ _ (ne_of_gt hp)).symm
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hz' : FourZeros (back n w) i := by
        intro j hj
        have he := hz j hj
        rw [show i+1+j = i+j+1 by omega] at he
        simpa [bitAt,back,show i+j < n by omega,show i+j+1 < n+1 by omega] using he
      obtain ⟨p,hp⟩ := ih (by omega) hz'
      exact ⟨p,B.chain.predict_longer w b p hp⟩

include hm in
theorem Blocks.recent_predicts (hn : M+3 ≤ n) (w : Words n) (b : Bool) :
    ∃ p, B.chain.Predicts w b p := by
  by_cases hs : ∃ z, B.chain.Traces w z
  · obtain ⟨z,h⟩ := hs
    obtain ⟨i,hi,hz⟩ := Blocks.has_marker hm h hn
    exact Blocks.marker_predicts hm b i hi hz
  refine ⟨0,fun x => ?_⟩
  rw [mul_zero]
  apply B.chain.after_zero
  apply le_antisymm _ (B.chain.after_nonneg _ _)
  by_contra! hp
  unfold HiddenBinary.after at hp
  obtain ⟨y,_,hy⟩ := av_pos_witness hp
  obtain ⟨z,_,hz⟩ := HiddenBinary.future_path (H := B.chain) hy
  exact hs ⟨z,hz⟩

end
run_cmd do
  for result in #[``Blocks.has_marker, ``Blocks.before_marker, ``Blocks.last_after, ``Blocks.marker_predicts,
      ``Blocks.recent_predicts] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
