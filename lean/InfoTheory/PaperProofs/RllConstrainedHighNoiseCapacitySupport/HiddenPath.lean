import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenWindow

/-! Support and recursion of finite observations of the hidden chain. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable {X : Type} [Fintype X] {H : HiddenBinary X}

lemma av_pos_witness {P : ProbDist X} {f : X → ℝ} (h : 0 < av P f) :
    ∃ x, 0 < P.pmf x ∧ 0 < f x := by
  by_contra! he
  refine h.not_ge (sum_nonpos (fun x _ => ?_))
  rcases (P.nonneg x).eq_or_lt with h0|hp
  · rw [← h0,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (he x hp)

lemma HiddenBinary.pmf_step (H : HiddenBinary X) (x : X) {n : ℕ} (w : Words (n+1)) :
    (H.future (n+1) x).pmf w = if H.emit x = w 0 then
      av (H.step x) (fun y => (H.future n y).pmf (back n w)) else 0 := by
  classical
  have he (u : Words n) : (Fin.cons (H.emit x) u : Words (n+1)) = w ↔
      H.emit x = w 0 ∧ u = back n w := by
    constructor
    · rintro rfl
      exact ⟨rfl,by funext i; simp [back]⟩
    rintro ⟨h,rfl⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [h,back]
  rw [HiddenBinary.future]
  simp only [ProbDist.map,he]
  by_cases h : H.emit x = w 0
  · simp [h,mixLaw]
  simp [h]

def HiddenBinary.Traces (H : HiddenBinary X) {n : ℕ} (w : Words n) (z : ℕ → X) :=
  ∀ i, i < n → H.emit (z i) = bitAt i w ∧ 0 < (H.step (z i)).pmf (z (i+1))

lemma HiddenBinary.future_path {n : ℕ} {w : Words n} {x : X}
    (h : 0 < (H.future n x).pmf w) : ∃ z, z 0 = x ∧ H.Traces w z := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,rfl,fun _ hi => by omega⟩
  | succ n ih =>
    rw [H.pmf_step] at h
    split at h
    · rename_i he
      obtain ⟨y,hp,hw⟩ := av_pos_witness h
      obtain ⟨z,rfl,hz⟩ := ih hw
      refine ⟨fun i => Nat.casesOn i x z,rfl,?_⟩
      intro i hi
      cases i with
      | zero =>
        exact ⟨he,hp⟩
      | succ i =>
        have hi' : i < n := by omega
        obtain ⟨he',hp'⟩ := hz i hi'
        exact ⟨by simpa [bitAt,hi,hi',back] using he', hp'⟩
    simp at h

theorem HiddenBinary.path {n : ℕ} {w : Words n} (h : 0 < (H.source.law n).pmf w) :
    ∃ z, H.Traces w z := by
  change 0 < av H.stat (fun x => (H.future n x).pmf w) at h
  obtain ⟨x,hx,hw⟩ := av_pos_witness h
  obtain ⟨z,_,hz⟩ := HiddenBinary.future_path hw
  exact ⟨z,hz⟩

end
run_cmd do
  for result in #[``av_pos_witness, ``HiddenBinary.pmf_step, ``HiddenBinary.future_path, ``HiddenBinary.path] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
