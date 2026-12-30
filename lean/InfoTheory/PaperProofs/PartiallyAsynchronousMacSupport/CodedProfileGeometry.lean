import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileUpperGrid
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileLowerGrid
import Mathlib.Computability.Primrec.List

/-! Natural indices for the delays and bins of the rational profile evaluator. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- A primitive-recursive list filter whose predicate can depend on the input. -/
theorem profileListFilter_primrec {A B : Type*} [Primcodable A] [Primcodable B]
    {f : A → List B} {p : A → B → Prop} [∀ a, DecidablePred (p a)]
    (hf : Primrec f) (hp : PrimrecPred (fun x : A × B => p x.1 x.2)) :
    Primrec (fun x => (f x).filter (p x)) := by
  have hstep : Primrec₂ (fun (x : A) (b : B) => Option.guard (p x) b) := by
    simpa only [Option.guard, decide_eq_true_eq] using
      (Primrec.ite hp (Primrec.option_some_iff.mpr Primrec.snd) (Primrec.const none)).to₂
  apply (Primrec.listFilterMap hf hstep).of_eq
  intro x
  change (f x).filterMap (Option.guard (p x)) = (f x).filter (p x)
  rw [List.filterMap_eq_filter]

/-- Index `j` stands for the signed bin index `j - t`. -/
def codedProfileBinValid (a b t j : ℕ) : Prop :=
  t * b ≤ j * b + t * a ∧ (j + 1) * b ≤ t * b + t * a ∧
    t ≤ 2 * j ∧ 2 * (j + 1) ≤ 3 * t

instance (a b t j : ℕ) : Decidable (codedProfileBinValid a b t j) := by
  unfold codedProfileBinValid
  infer_instance

theorem codedProfileBinValid_primrec {A : Type*} [Primcodable A] {a b t j : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) (hj : Primrec j) :
    PrimrecPred (fun x => codedProfileBinValid (a x) (b x) (t x) (j x)) := by
  let tb := Primrec.nat_mul.comp ht hb
  let ta := Primrec.nat_mul.comp ht ha
  let jb := Primrec.nat_mul.comp hj hb
  let hj' := Primrec.succ.comp hj
  exact (Primrec.nat_le.comp tb (Primrec.nat_add.comp jb ta)).and
    ((Primrec.nat_le.comp (Primrec.nat_mul.comp hj' hb) (Primrec.nat_add.comp tb ta)).and
      ((Primrec.nat_le.comp ht (Primrec.nat_mul.comp (Primrec.const 2) hj)).and
        (Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.const 2) hj')
          (Primrec.nat_mul.comp (Primrec.const 3) ht))))

/-- The upper bins translated by `t` to natural indices. -/
def codedProfileBins (a b t : ℕ) : List ℕ :=
  (List.range (2 * t + 1)).filter (codedProfileBinValid a b t ·)

theorem codedProfileBins_primrec {A : Type*} [Primcodable A] {a b t : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec (fun x => codedProfileBins (a x) (b x) (t x)) :=
  profileListFilter_primrec
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) ht)))
    (codedProfileBinValid_primrec (ha.comp Primrec.fst) (hb.comp Primrec.fst)
      (ht.comp Primrec.fst) Primrec.snd)

theorem codedProfileBins_mem_iff {a b t j : ℕ} (hb : 0 < b) (ht : 0 < t) :
    j ∈ codedProfileBins a b t ↔ ((j : ℤ) - (t : ℤ)) ∈ profileUpperBins a b t := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h₁ : -((a : ℝ) / b) ≤ (((j : ℤ) - (t : ℤ) : ℤ) : ℝ) / t ↔
      t * b ≤ j * b + t * a := by
    rw [← neg_div, div_le_div_iff₀ hb' ht', ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> nlinarith
  have h₂ : (((j : ℤ) - (t : ℤ) + 1 : ℤ) : ℝ) / t ≤ (a : ℝ) / b ↔
      (j + 1) * b ≤ t * b + t * a := by
    rw [div_le_div_iff₀ ht' hb', ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> nlinarith
  have h₃ : -(1 / 2 : ℝ) ≤ (((j : ℤ) - (t : ℤ) : ℤ) : ℝ) / t ↔ t ≤ 2 * j := by
    rw [← neg_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ht', ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have h₄ : (((j : ℤ) - (t : ℤ) + 1 : ℤ) : ℝ) / t ≤ 1 / 2 ↔ 2 * (j + 1) ≤ 3 * t := by
    rw [div_le_div_iff₀ ht' (by norm_num : (0 : ℝ) < 2), ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have hminNeg : -min ((a : ℝ) / b) (1 / 2) = max (-((a : ℝ) / b)) (-(1 / 2)) := by
    rcases le_total ((a : ℝ) / b) (1 / 2) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
  rw [profileUpperBins_eq, Finset.mem_filter, Finset.mem_Icc]
  simp only [codedProfileBins, List.mem_filter, List.mem_range, decide_eq_true_eq, codedProfileBinValid,
    hminNeg, max_le_iff, le_min_iff, h₁, h₂, h₃, h₄]
  constructor
  · rintro ⟨hj, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by omega, by omega⟩, ⟨h₁, h₃⟩, h₂, h₄⟩
  · rintro ⟨⟨_, hj⟩, ⟨h₁, h₃⟩, h₂, h₄⟩
    exact ⟨by omega, h₁, h₂, h₃, h₄⟩

theorem codedProfileBins_surj {a b t : ℕ} (hb : 0 < b) (ht : 0 < t) {j : ℤ}
    (hj : j ∈ profileUpperBins a b t) :
    ∃ k ∈ codedProfileBins a b t, (k : ℤ) - (t : ℤ) = j := by
  have hmem := hj
  rw [profileUpperBins_eq, Finset.mem_filter, Finset.mem_Icc] at hmem
  let k := (j + (t : ℤ)).toNat
  have heq : (k : ℤ) - (t : ℤ) = j := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact ⟨k, (codedProfileBins_mem_iff hb ht).2 (heq.symm ▸ hj), heq⟩

private theorem natProfileShift_eq {m : ℕ} (hm : 0 < m) (j : Fin m) (s : ℤ) (u : ℕ)
    (h : (u : ℤ) = (j.val : ℤ) + s + (m : ℤ)) :
    u % m = (profileGridShift hm j s).val := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  apply Int.ofNat.inj
  change ((u % m : ℕ) : ℤ) = ((((j.val : ℤ) + s) % (m : ℤ)).toNat : ℤ)
  rw [Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ hm'), h, ← Int.emod_eq_add_self_emod]

/-- Integer delay `r - d` encoded as an index in the lower grid's nonnegative range. -/
def codedLowerProfileShift (m d j r : ℕ) : ℕ := (j + m + r - d) % m

theorem codedLowerProfileShift_primrec {A : Type*} [Primcodable A] {m d j r : A → ℕ}
    (hm : Primrec m) (hd : Primrec d) (hj : Primrec j) (hr : Primrec r) :
    Primrec (fun x => codedLowerProfileShift (m x) (d x) (j x) (r x)) :=
  Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hj hm) hr) hd) hm

theorem codedLowerProfileShift_eq {m d : ℕ} (hm : 0 < m) (hd : d ≤ m) (j : Fin m) (r : ℕ) :
    codedLowerProfileShift m d j.val r = (profileGridShift hm j ((r : ℤ) - (d : ℤ))).val := by
  apply natProfileShift_eq
  rw [Nat.cast_sub (by omega : d ≤ j.val + m + r)]
  push_cast
  ring

theorem codedLowerProfileDelays_mem_iff {d r : ℕ} :
    r ∈ List.range (2 * d + 1) ↔ ((r : ℤ) - (d : ℤ)) ∈ profileGridDelays d := by
  rw [List.mem_range]
  change _ ↔ ((r : ℤ) - (d : ℤ)) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ)
  rw [Finset.mem_Icc]
  omega

theorem codedLowerProfileDelays_surj {d : ℕ} {s : ℤ} (hs : s ∈ profileGridDelays d) :
    ∃ r ∈ List.range (2 * d + 1), (r : ℤ) - (d : ℤ) = s := by
  have hbounds := Finset.mem_Icc.mp hs
  let r := (s + (d : ℤ)).toNat
  have heq : (r : ℤ) - (d : ℤ) = s := by
    dsimp [r]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact ⟨r, codedLowerProfileDelays_mem_iff.2 (heq.symm ▸ hs), heq⟩

/-- Offset `r` in the bin whose natural index is `k`, wrapped into the `t*t` cells. -/
def codedUpperProfileShift (t k j r : ℕ) : ℕ := (j + k * t + r) % (t * t)

theorem codedUpperProfileShift_primrec {A : Type*} [Primcodable A] {t k j r : A → ℕ}
    (ht : Primrec t) (hk : Primrec k) (hj : Primrec j) (hr : Primrec r) :
    Primrec (fun x => codedUpperProfileShift (t x) (k x) (j x) (r x)) :=
  Primrec.nat_mod.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hj (Primrec.nat_mul.comp hk ht)) hr)
    (Primrec.nat_mul.comp ht ht)

theorem codedUpperProfileShift_eq {t : ℕ} (ht : 0 < t) (k : ℕ) (j : Fin (t * t)) (r : ℕ) :
    codedUpperProfileShift t k j.val r =
      (profileGridShift (Nat.mul_pos ht ht) j (((k : ℤ) - (t : ℤ)) * (t : ℤ) + (r : ℤ))).val := by
  apply natProfileShift_eq
  push_cast
  ring

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileListFilter_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileBins_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileBins_mem_iff,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileBins_surj,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedLowerProfileShift_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedLowerProfileShift_eq,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedLowerProfileDelays_mem_iff,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedLowerProfileDelays_surj,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedUpperProfileShift_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedUpperProfileShift_eq] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
