import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Split

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

variable {ρ q : ℝ} {m n : ℕ}

def bit (b : Bool) : Word 1 := fun _ => b

theorem sum_bit (f : Word 1 → ℝ) : ∑ x, f x = f (bit false) + f (bit true) := by
  let e : Bool ≃ Word 1 :=
    ⟨bit, fun x => x 0, fun _ => rfl, fun x => by
      funext i
      rw [Subsingleton.elim i 0]
      rfl⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_bool, add_comm]
  rfl

theorem unpack_length (y : Output n) : (unpack y).length ≤ n :=
  (List.length_filterMap_le _ _).trans (by simp)

theorem unpack_concat (y : Output n) (z : Output m) :
    unpack (concatenate y z) = unpack y ++ unpack z :=
  unpack_padded _ (by rw [List.length_append]; exact Nat.add_le_add (unpack_length y) (unpack_length z))

noncomputable def observe (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    (x : Word n) (g : List Bool → ℝ) :=
  ∑ z, (channel hr hq n).trans x z * g (unpack z)

variable (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem observe_ext {x : Word m} {y : Word n} (h : List.ofFn x = List.ofFn y)
    (g : List Bool → ℝ) : observe hr hq x g = observe hr hq y g := by
  have he : m = n := by simpa using congrArg List.length h
  subst n
  rw [List.ofFn_injective h]

theorem observe_append (x : Word m) (y : Word n) (g : List Bool → ℝ) :
    observe hr hq (Fin.append x y) g =
      observe hr hq x (fun u => observe hr hq y (fun v => g (u ++ v))) := by
  unfold observe
  simpa only [unpack_concat] using split_expectation hr hq x y (fun z => g (unpack z))

theorem observe_padded (x : Word n) (g : Output n → ℝ) :
    observe hr hq x (fun l => g (padded n l)) = ∑ z, (channel hr hq n).trans x z * g z := by
  unfold observe
  rw [output_expectation,output_expectation]
  simp only [unpack_pack]
  rfl

theorem observe_empty (x : Word 0) (g : List Bool → ℝ) :
    observe hr hq x g = g [] := by
  have hz (z : Output 0) : unpack z = [] := by simp [unpack]
  simp only [observe,hz,← Finset.sum_mul,DMC.sum_one,one_mul]

theorem observe_bit (b : Bool) (g : List Bool → ℝ) :
    observe hr hq (bit b) g =
      (1-q)*g [] + q*((1-(1-ρ)/2)*g [b] + ((1-ρ)/2)*g [!b]) := by
  unfold observe
  rw [output_expectation]
  have h0 (a : Bool) : survivors (bit a) (bit false) = [] := rfl
  have h1 (a : Bool) : survivors (bit a) (bit true) = [a] := rfl
  simp only [sum_bit, unpack_pack, h0, h1]
  cases b <;> simp [symm, bsc, DMC.power, masks, iidDist, ProbDist.bernoulli, bit] <;> ring

theorem observe_mix {r : ℝ} (hs : r ∈ Interior)
    (b : Bool) (g : List Bool → ℝ) :
    observe hr hs (bit b) g =
      (1-r/q)*g [] + (r/q)*observe hr hq (bit b) g := by
  have hp := hq.1
  rw [observe_bit,observe_bit]
  field_simp
  ring

run_cmd do
  for result in #[``sum_bit, ``unpack_length, ``unpack_concat, ``observe_ext, ``observe_append,
      ``observe_padded, ``observe_empty, ``observe_bit, ``observe_mix] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
