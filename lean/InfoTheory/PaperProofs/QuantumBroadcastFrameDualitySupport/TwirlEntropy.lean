import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Twirl

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Matrix Spectral
open scoped Classical Matrix
variable {G X Y L : Type} {d n : ℕ} [Fintype G] [Nonempty G] [Fintype L] [Fintype Y]
variable {N : Channel X Y d} (a : Action N G)

lemma word_eq {m : ℕ} (e : m=n) (p : ProbDist L)
    (x : L → Fin m → X) (y : L → Fin n → X)
    (h : ∀ l i, x l i = y l (Fin.cast e i)) :
    bits (average p (fun l => word (N:=N) (x l))) =
    bits (average p (fun l => word (N:=N) (y l))) := by
  subst n
  rw [show x = y from funext fun l => funext (h l)]

lemma twirled (p : ProbDist L) (xs : List (Input L X)) (hd : 0 < d) :
    S (p.prod ProbDist.uniform) (block (second N) (shifted a xs)) = xs.length * log2 d := by
  rw [block_entropy,word_eq (N:=N) (shifted_length a xs) _ _
    (fun z => act a z.2 (inputs xs z.1)) (fun z => congrFun (shifted_input a xs z.1 z.2)),
    averaged,bits_mixed _ _ hd]

/-- Entropy conditioned on an orthogonal classical tag. -/
def UniformFlag (L G : Type) [Fintype L] [Fintype G] [Nonempty G] :=
  ∀ (p : ProbDist L) (b : Wire (L × G)),
    cond (p.prod ProbDist.uniform) b (label Prod.snd) =
      ∑ g, (ProbDist.uniform (α:=G)).pmf g * S p (b.pull (fun l => (l,g)))

lemma fixed_tag (p : ProbDist L) (xs : List (Input L X)) (g : Choices G xs) :
    S p ((block (second N) (shifted a xs)).pull (fun l => (l,g))) =
      S p (block (second N) xs) := by
  let ys := (shifted a xs).map (fun x l => x (l,g))
  have he (ks : List (Input (L × Choices G xs) X)) :
      (block (second N) ks).pull (fun l => (l,g)) =
      block (second N) (ks.map (fun x l => x (l,g))) := by
    induction ks with
    | nil => rfl
    | cons x ks ih =>
      rw [List.map_cons,block,block,← ih]
      rfl
  rw [he,block_entropy]
  have hn : ys.length = xs.length := by simp [ys,shifted_length]
  refine (word_eq (N:=N) hn p (inputs ys) (fun l => act a g (inputs xs l)) ?_).trans
    (conditional_state a p xs g)
  intro l i
  unfold inputs ys shifted
  erw [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
  all_goals rfl

theorem orbit_entropy (p : ProbDist L) (xs : List (Input L X))
    (hd : 0 < d) (ht : UniformFlag L (Choices G xs)) : OrbitEntropy p xs a where
  conditional _ _ := by
    rw [ht]
    simp only [fixed_tag,← Finset.sum_mul,ProbDist.sum_one,one_mul]
  total _ := twirled a p xs hd

open Lean in
run_cmd do
  for n in #[``word_eq, ``twirled, ``fixed_tag, ``orbit_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
