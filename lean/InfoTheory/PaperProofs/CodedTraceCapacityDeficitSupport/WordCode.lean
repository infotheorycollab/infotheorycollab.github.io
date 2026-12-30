import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Genie

/-! Binary words, sentinel-coded traces and exact single-trace tables. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Least significant bit first, with length supplied externally. -/
def inputBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | m+1,z => (z % 2 == 1) :: inputBits m (z / 2)

/-- Read at most m data bits and discard the leading sentinel digit. -/
def readTrace : ℕ → ℕ → List Bool
  | 0,_ => []
  | m+1,z => if z < 2 then [] else (z % 2 == 1) :: readTrace m (z / 2)

def labelTrace : List Bool → ℕ
  | [] => 1
  | b :: bs => (if b then 1 else 0) + 2 * labelTrace bs

theorem readTrace_length (m i : ℕ) : (readTrace m i).length ≤ m := by
  induction m generalizing i with
  | zero => simp [readTrace]
  | succ m ih =>
    rw [readTrace]
    split
    · simp
    · simpa using ih (i/2)

def letter (m i : ℕ) := packTrace (readTrace m i) (readTrace_length m i)

theorem inputBits_cover {m : ℕ} (x : Fin m → Bool) :
    ∃ i < 2^m, inputBits m i = List.ofFn x := by
  induction m with
  | zero => exact ⟨0,by decide,by simp [inputBits]⟩
  | succ m ih =>
    obtain ⟨i,hi,he⟩ := ih (fun j => x j.succ)
    rw [List.ofFn_succ,pow_succ]
    cases x 0
    · refine ⟨2*i,by omega,?_⟩
      simp [inputBits,he]
    · refine ⟨2*i+1,by omega,?_⟩
      rw [inputBits,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega,he]
      rfl

/-- Eight-bit entries suffice for the three certified block lengths. -/
def unpackCount (table i : ℕ) : ℕ := (table >>> (8*i)) % 256

def checkCounts (m x table : ℕ) : Bool :=
  (List.range (2^(m+1))).all fun i =>
    unpackCount table i == subseqCount (inputBits m x) (readTrace m i)

theorem unpack_correct {m x table : ℕ} (h : checkCounts m x table = true)
    (i : ℕ) (hi : i < 2^(m+1)) :
    unpackCount table i = subseqCount (inputBits m x) (readTrace m i) :=
  eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem half_transition {m x table : ℕ} (h : checkCounts m x table = true)
    (w : Fin m → Bool) (hw : inputBits m x = List.ofFn w)
    (i : ℕ) (hi : i < 2^(m+1)) :
    (deletionDMC (1/2) (by norm_num) (by norm_num) m).trans w (letter m i) =
      (unpackCount table i:ℝ) / 2^m := by
  rw [unpack_correct h i hi,hw]
  have hl := readTrace_length m i
  change deletionProb (1/2) (List.ofFn w) (traceList (letter m i)) = _
  rw [letter,traceList_packTrace,deletionProb,List.length_ofFn,ite_eq_left hl]
  rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_assoc,← pow_add,Nat.add_sub_of_le hl,
    one_div,inv_pow,div_eq_mul_inv]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``readTrace_length,``inputBits_cover,``unpack_correct,``half_transition] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
