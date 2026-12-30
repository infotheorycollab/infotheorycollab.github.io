import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Entropy
import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.CssGF

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


/-- Natural exponential parameter θ corresponds to t = θ / log 2 in bits. -/
def tilt (θ : ℝ) := exp (-θ)

variable {m : ℕ}

abbrev rank (A : BitSubspace m) := Module.finrank (ZMod 2) A

def partition (A : BitSubspace m) (θ : ℝ) : ℝ :=
  binWeightEnum A (tilt θ) / (Fintype.card A : ℝ)

def objective (A : BitSubspace m) (p θ : ℝ) :=
  (-θ*p - log (partition A θ) / m) / log 2

def capacity (A : BitSubspace m) (p : ℝ) :=
  sSup (objective A p '' Ici 0)

lemma tilt_pos (θ : ℝ) : 0 < tilt θ := exp_pos _
lemma tilt_le {θ : ℝ} (h : 0 ≤ θ) : tilt θ ≤ 1 := exp_le_one_iff.mpr (by linarith)

lemma card_space (A : BitSubspace m) :
    (Fintype.card A : ℝ) = (2:ℝ) ^ rank A := by
  rw [← Nat.card_eq_fintype_card,bitSubspace_card,Nat.cast_pow,Nat.cast_ofNat]

lemma partition_pos (A : BitSubspace m) (θ : ℝ) : 0 < partition A θ :=
  div_pos (lt_of_lt_of_le zero_lt_one (binWeightEnum_ge_one A (tilt_pos θ).le))
    (by rw [card_space]; positivity)

lemma log_partition (A : BitSubspace m) (θ : ℝ) :
    log (partition A θ) = log (binWeightEnum A (tilt θ)) - (rank A:ℝ)*log 2 := by
  have hn := lt_of_lt_of_le zero_lt_one (binWeightEnum_ge_one A (tilt_pos θ).le)
  rw [partition,card_space,log_div hn.ne' (by positivity),log_pow]

lemma obj_le_rank (A : BitSubspace m) {p θ : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ θ) :
    objective A p θ ≤ (rank A:ℝ) / m := by
  rw [objective,log_partition,div_le_iff₀ ln2,sub_div]
  have he := div_nonneg (log_nonneg (binWeightEnum_ge_one A (tilt_pos θ).le))
    (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  rw [div_mul_eq_mul_div]
  linarith [mul_nonneg ht hp]

lemma obj_le (A : BitSubspace m) {p θ : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ θ) :
    objective A p θ ≤ capacity A p :=
  le_csSup ⟨(rank A:ℝ)/m, by rintro _ ⟨x,hx,rfl⟩; exact obj_le_rank A hp hx⟩
    ⟨θ,ht,rfl⟩

lemma cap_le {A : BitSubspace m} {p b : ℝ} (h : ∀ θ, 0 ≤ θ → objective A p θ ≤ b) :
    capacity A p ≤ b :=
  csSup_le ⟨_,0,Set.mem_Ici.mpr le_rfl,rfl⟩ (by rintro _ ⟨x,hx,rfl⟩; exact h _ hx)

lemma cap_nonneg (A : BitSubspace m) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ capacity A p := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by rw [card_space]; positivity
  simpa [objective,partition,binWeightEnum,tilt,hc] using obj_le A hp (le_refl 0)

open Lean in
run_cmd do
  for n in #[``tilt_pos, ``tilt_le, ``card_space, ``partition_pos, ``log_partition, ``obj_le_rank, ``obj_le, ``cap_le, ``cap_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
