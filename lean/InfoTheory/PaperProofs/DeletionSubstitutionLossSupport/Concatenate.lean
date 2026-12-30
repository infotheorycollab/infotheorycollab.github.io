import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Channel

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

variable {m n : ℕ}

def survivors (x u : Word n) :=
  (List.finRange n).filterMap (fun i => if u i then some (x i) else none)

def padded (n : ℕ) (l : List Bool) : Output n := fun i => l[i.val]?

def unpack (y : Output n) := (List.ofFn y).filterMap id

def concatenate (y : Output m) (z : Output n) : Output (m+n) :=
  padded (m+n) (unpack y ++ unpack z)

theorem unpack_padded (l : List Bool) (h : l.length ≤ n) :
    unpack (padded n l) = l := by
  unfold unpack padded
  induction n generalizing l with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [List.ofFn_succ]
    cases l with
    | nil => simp
    | cons b l =>
      have hl : l.length ≤ n := by simpa using h
      simpa using congrArg (List.cons b) (ih l hl)

theorem unpack_pack (x u : Word n) : unpack (pack x u) = survivors x u := by
  apply unpack_padded
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem survivors_append (x u : Word m) (y v : Word n) :
    survivors (Fin.append x y) (Fin.append u v) = survivors x u ++ survivors y v := by
  unfold survivors
  simp only [← List.ofFn_id, List.ofFn_add, List.filterMap_append]
  simp [List.ofFn_eq_map, List.filterMap_map, Function.comp_def]

theorem pack_append (x u : Word m) (y v : Word n) :
    pack (Fin.append x y) (Fin.append u v) = concatenate (pack x u) (pack y v) := by
  unfold concatenate
  rw [unpack_pack, unpack_pack, ← survivors_append]
  rfl

run_cmd do
  for result in #[``unpack_padded, ``unpack_pack, ``survivors_append, ``pack_append] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
