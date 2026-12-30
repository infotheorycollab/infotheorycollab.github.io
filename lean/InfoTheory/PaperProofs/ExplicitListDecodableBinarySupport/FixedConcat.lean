import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedWindows

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


/-- Codewords need only use at most q distinct symbols in each block.
The block alphabets, lengths and sizes can all vary with N. -/
structure Concat (N : ℕ) where
  m : ℕ
  q : ℕ
  hm : 0 < m
  hq : 0 < q
  C : Finset (Fin N → BitVector m)
  hc : 0 < C.card
  g : Fin N → Finset (BitVector m)
  hg : ∀ i, (g i).card ≤ q
  mem : ∀ x ∈ C, ∀ i, x i ∈ g i

variable {N : ℕ}

def Concat.inner (D : Concat N) := log D.q / (D.m * log 2)
def Concat.binary (D : Concat N) := rate D.m N D.C.card
def Concat.listed (D : Concat N) (p : ℝ) (L : ℕ) := listBound D.C id p L
def Concat.listRate (D : Concat N) (L : ℕ) := rate D.m N L

lemma window_count (D : Concat N) {p : ℝ} {L : ℕ} (hl : D.listed p L)
    (J : Finset (Fin N)) :
    (D.C.card:ℝ) * ((ball (J × Fin D.m) bit (N*(p*D.m))).card:ℝ) ≤
      ((2:ℝ)^D.m)^J.card * (D.q:ℝ)^(N-J.card) * L := by
  have hd : ((centers D.g J).card:ℝ) ≤ ((2:ℝ)^D.m)^J.card * (D.q:ℝ)^(N-J.card) := by
    exact_mod_cast center_card D.hg J
  refine le_trans (count_hits hl (centers D.g J) id ?_)
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  intro x hx
  refine inject_hits (perturb J x) (perturb_inj J x) ?_
  intro a ha
  refine Finset.mem_filter.mpr ⟨perturb_center J (D.mem x hx) _,?_⟩
  change distance x (perturb J x a) ≤ _
  rw [perturb_dist]
  exact (show cost bit a ≤ N*(p*D.m) from (Finset.mem_filter.mp ha).2)

lemma window_log (D : Concat N) {p x δ B : ℝ} {L : ℕ} (hL : 0 < L)
    (hl : D.listed p L)
    (hv : ∀ (I : Type) [Fintype I], B ≤ (Fintype.card I : ℝ) →
      ∀ t : ℝ, (Fintype.card I : ℝ)*x ≤ t →
      exp ((Fintype.card I : ℝ)*(log 2*h x-δ))/2 ≤ ((ball I bit t).card : ℝ))
    {j : ℕ} (hj : j ≤ N) (hb : B ≤ (j:ℝ)*D.m) (hx : (j:ℝ)*x ≤ N*p) :
    log D.C.card + (j:ℝ)*D.m*(log 2*h x-δ) - log 2 ≤
      j*(D.m*log 2) + ((N:ℝ)-j)*log D.q + log L := by
  obtain ⟨J,_,hJ⟩ := Finset.exists_subset_card_eq
    (show j ≤ (Finset.univ : Finset (Fin N)).card by simpa using hj)
  have he : (Fintype.card (J × Fin D.m):ℝ) = (j:ℝ)*D.m := by simp [hJ]
  have ht : (Fintype.card (J × Fin D.m):ℝ)*x ≤ N*(p*D.m) := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg D.m : (0:ℝ) ≤ D.m)]
  have h := (mul_le_mul_of_nonneg_left (hv _ (by rw [he]; exact hb) _ ht)
    (Nat.cast_nonneg _)).trans (window_count D hl J)
  rw [he,hJ] at h
  have hc := D.hc
  have hq := D.hq
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by norm_num),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_sub hj] at hh
  linarith


open Lean in
run_cmd do
  for n in #[``window_count, ``window_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
