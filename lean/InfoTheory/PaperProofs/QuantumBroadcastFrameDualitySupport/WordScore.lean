import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.WordClassical

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Matrix Spectral Set Measured
open scoped Classical Matrix
variable {I V L X : Type} {d n : ℕ} [Fintype I] [Fintype V] [Fintype L] [Nonempty V]
variable (N : Channel (I × V) I d)

lemma pull_block {A : Type} (x : L → A)
    (f : Input A X → Wire A) (g : Input L X → Wire L)
    (he : ∀ z, (f z).pull x = g (z ∘ x)) (xs : List (Input A X)) :
    (block f xs).pull x = block g (xs.map fun z => z ∘ x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,block,block,← ih,← he]
    rfl

lemma push_score (p : ProbDist L) (x : L → WordInput n I V) :
    score N p (encode x) = score N (ProbDist.map x p) (encode id) := by
  have he : encode x = (encode (id : WordInput n I V → _)).map (fun z => z ∘ x) := by
    unfold encode
    rw [List.map_ofFn]
    rfl
  unfold score
  rw [he,← pull_block x (first N) (first N) (fun _ => rfl),
    ← pull_block x (second N) (second N) (fun _ => rfl),entropy_push,entropy_push]

lemma unpack (xs : List (Input L (I × V))) :
    ∃ x : L → WordInput xs.length I V, xs = encode x := by
  refine ⟨fun l => (fun i => (xs.get i l).1,fun i => (xs.get i l).2),?_⟩
  exact (List.ofFn_get xs).symm

lemma encode_score (hf : N.f = Prod.fst) (p : ProbDist (WordInput n I V)) :
    score N p (encode id) =
      (negS ((wordFamily N n).flat.state p.pmf) - energy (ProbDist.fst p).pmf) / Real.log 2 := by
  rw [score,encode_first N hf,encode_entropy]
  change -_ / _ - -negS ((wordFamily N n).flat.state p.pmf) / Real.log 2 = _
  ring

lemma block_maximum (hf : N.f = Prod.fst) {r : ℝ}
    (hm : IsGreatest (wordFamily N n).scores r) :
    IsGreatest (scores N n) (r / Real.log 2) := by
  constructor
  · obtain ⟨p,hp,k,hk,rfl⟩ := hm.1
    let q : ProbDist (WordInput n I V) :=
      ⟨Family.joint p k,(Family.law hp hk).1,(Family.law hp hk).2⟩
    have he : (ProbDist.fst q).pmf = p := by
      funext i
      simp only [ProbDist.fst,q,Family.joint,← Finset.mul_sum,(hk i).2,mul_one]
    refine ⟨_,_,q,encode id,by simp [encode],?_⟩
    rw [encode_score N hf q,he]
  rintro _ ⟨A,inst,p,xs,hx,rfl⟩
  subst n
  obtain ⟨x,he⟩ := unpack xs
  conv_lhs => rw [he,push_score,encode_score N hf]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  let q := ProbDist.map x p
  have hq : (ProbDist.fst q).pmf ∈ stdSimplex ℝ (Fin xs.length → I) :=
    ⟨(ProbDist.fst q).nonneg,(ProbDist.fst q).sum_one⟩
  refine hm.2 ⟨_,hq,_,(posterior_law q).1,?_⟩
  rw [(posterior_law q).2]

variable [Nonempty I]

theorem gamma_block (hf : N.f = Prod.fst) (n : ℕ) :
    Γ N n = sSup (wordFamily N n).achievable / Real.log 2 :=
  (block_maximum N hf (wordFamily N n).maximum_scores).csSup_eq

theorem block_gibbs (hf : N.f = Prod.fst) (n : ℕ) :
    IsGreatest (Set.range fun q => ∑ i, Gibbs.pick (wordFamily N n).z q i)
      ((2:ℝ) ^ Γ N n) := by
  rw [gamma_block N hf n,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  exact (wordFamily N n).gibbs

theorem block_overlap (hf : N.f = Prod.fst) {μ : ℝ} (hμ : 0 ≤ μ)
    (hb : ∀ u v x y, ((N.state (u,x)).mat * (N.state (v,y)).mat).trace.re ≤
      if u=v then 1 else μ) (n : ℕ) :
    Γ N n ≤ n * log2 (1 + ((Fintype.card I : ℝ)-1)*μ) := by
  rw [gamma_block N hf n,InfoTheory.log2,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  obtain ⟨g,p,hp,he⟩ := (wordFamily N n).maximum.1
  rw [← he]
  exact overlap_word N hμ hb g hp

open Lean in
run_cmd do
  for n in #[``push_score,``encode_score,``block_maximum,``gamma_block,``block_gibbs,``block_overlap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
