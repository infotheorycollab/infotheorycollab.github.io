import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.ProductSyndrome
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Multiplicity

/-!
# The product code with a repetition summand

Coordinates: a block `T = [t]`, the outside columns `[m] ⊔ [L] ⊔ ([m] × [L])` of the two-group
product check matrix, and `2s` repetition coordinates.  A word is a codeword iff it is constant
(`= b`) on `T`, its outside syndrome is `(b·𝟏, 0)`, and it is constant on the repetition part.
This is `C_prod(r, t, t + m) ⊕ Rep_{2s}` of the paper (with `L = r - t`).

Main fact (`dS_half_zero`, `dS_half_one`): with `A = |y_T|`, `a = |p(y)|`, `b' = |q(y)|`,
`z = |y_rep|`,
`d(y, C₀) = A + max(a, b') + min(z, 2s - z)` and
`d(y, C₁) = (t - A) + max(m - a, b') + min(z, 2s - z)`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

/-- Parameters `(t, m, L, s)` of the product code. -/
structure PC where
  t : ℕ
  m : ℕ
  L : ℕ
  s : ℕ

namespace PC

variable (P : PC)

/-- The coordinate set. -/
abbrev Idx : Type :=
  Fin P.t ⊕ (Fin P.m ⊕ (Fin P.L ⊕ ((Fin P.m × Fin P.L) ⊕ Fin (2 * P.s))))

/-- The length. -/
def len : ℕ := Fintype.card P.Idx

theorem len_eq : P.len = P.t + (P.m + (P.L + (P.m * P.L + 2 * P.s))) := by
  simp [len, Fintype.card_sum, Fintype.card_prod]

/-- A numbering of the coordinates. -/
noncomputable def e : P.Idx ≃ Fin P.len := Fintype.equivFin _

/-- Block part. -/
noncomputable def bl (X : Fin P.len → ZMod 2) (k : Fin P.t) : ZMod 2 := X (P.e (.inl k))
/-- `(e_j, 0)` columns. -/
noncomputable def al (X : Fin P.len → ZMod 2) (j : Fin P.m) : ZMod 2 :=
  X (P.e (.inr (.inl j)))
/-- `(0, e_k)` columns. -/
noncomputable def be (X : Fin P.len → ZMod 2) (k : Fin P.L) : ZMod 2 :=
  X (P.e (.inr (.inr (.inl k))))
/-- `(e_j, e_k)` columns. -/
noncomputable def ga (X : Fin P.len → ZMod 2) (q : Fin P.m × Fin P.L) : ZMod 2 :=
  X (P.e (.inr (.inr (.inr (.inl q)))))
/-- Repetition part. -/
noncomputable def rp (X : Fin P.len → ZMod 2) (l : Fin (2 * P.s)) : ZMod 2 :=
  X (P.e (.inr (.inr (.inr (.inr l)))))

/-- Outside syndromes. -/
noncomputable def sp (X : Fin P.len → ZMod 2) : Fin P.m → ZMod 2 := synP (P.al X) (P.ga X)
noncomputable def sq (X : Fin P.len → ZMod 2) : Fin P.L → ZMod 2 := synQ (P.be X) (P.ga X)

/-- Assemble a word from its parts. -/
noncomputable def word (b : Fin P.t → ZMod 2) (a : Fin P.m → ZMod 2) (c : Fin P.L → ZMod 2)
    (g : Fin P.m × Fin P.L → ZMod 2) (r : Fin (2 * P.s) → ZMod 2) : Fin P.len → ZMod 2 :=
  fun i => Sum.elim b (Sum.elim a (Sum.elim c (Sum.elim g r))) (P.e.symm i)

section mk
variable (b : Fin P.t → ZMod 2) (a : Fin P.m → ZMod 2) (c : Fin P.L → ZMod 2)
  (g : Fin P.m × Fin P.L → ZMod 2) (r : Fin (2 * P.s) → ZMod 2)
@[simp] theorem bl_word : P.bl (P.word b a c g r) = b := by funext k; simp [bl, word]
@[simp] theorem al_word : P.al (P.word b a c g r) = a := by funext k; simp [al, word]
@[simp] theorem be_word : P.be (P.word b a c g r) = c := by funext k; simp [be, word]
@[simp] theorem ga_word : P.ga (P.word b a c g r) = g := by funext k; simp [ga, word]
@[simp] theorem rp_word : P.rp (P.word b a c g r) = r := by funext k; simp [rp, word]
end mk

theorem word_parts (X : Fin P.len → ZMod 2) :
    P.word (P.bl X) (P.al X) (P.be X) (P.ga X) (P.rp X) = X := by
  funext i
  obtain ⟨x, rfl⟩ := P.e.surjective i
  simp only [word, Equiv.symm_apply_apply]
  rcases x with k | j | k | q | l <;> rfl

section add
variable (X Y : Fin P.len → ZMod 2)
@[simp] theorem bl_add : P.bl (X + Y) = P.bl X + P.bl Y := rfl
@[simp] theorem al_add : P.al (X + Y) = P.al X + P.al Y := rfl
@[simp] theorem be_add : P.be (X + Y) = P.be X + P.be Y := rfl
@[simp] theorem ga_add : P.ga (X + Y) = P.ga X + P.ga Y := rfl
@[simp] theorem rp_add : P.rp (X + Y) = P.rp X + P.rp Y := rfl
@[simp] theorem bl_zero : P.bl 0 = 0 := rfl
@[simp] theorem al_zero : P.al 0 = 0 := rfl
@[simp] theorem be_zero : P.be 0 = 0 := rfl
@[simp] theorem ga_zero : P.ga 0 = 0 := rfl
@[simp] theorem rp_zero : P.rp 0 = 0 := rfl
end add

theorem synP_add {m L : ℕ} (a a' : Fin m → ZMod 2) (g g' : Fin m × Fin L → ZMod 2) :
    synP (a + a') (g + g') = synP a g + synP a' g' := by
  funext j; simp only [synP, Pi.add_apply, Finset.sum_add_distrib]; abel

theorem synQ_add {m L : ℕ} (c c' : Fin L → ZMod 2) (g g' : Fin m × Fin L → ZMod 2) :
    synQ (c + c') (g + g') = synQ c g + synQ c' g' := by
  funext k; simp only [synQ, Pi.add_apply, Finset.sum_add_distrib]; abel

theorem sp_add (X Y : Fin P.len → ZMod 2) : P.sp (X + Y) = P.sp X + P.sp Y := by
  simp only [sp, al_add, ga_add, synP_add]

theorem sq_add (X Y : Fin P.len → ZMod 2) : P.sq (X + Y) = P.sq X + P.sq Y := by
  simp only [sq, be_add, ga_add, synQ_add]

/-- Weight splits over the five parts. -/
theorem weight_split (X : Fin P.len → ZMod 2) :
    weight X = ws (P.bl X) + (ws (P.al X) + (ws (P.be X) + (ws (P.ga X) + ws (P.rp X)))) := by
  rw [weight_eq_sum, ← Equiv.sum_comp P.e]
  simp only [Fintype.sum_sum_type]
  rfl

/-! ### The code -/

/-- The codeword conditions. -/
def IsCW (X : Fin P.len → ZMod 2) : Prop :=
  (∀ k k', P.bl X k = P.bl X k') ∧ (∀ j k, P.sp X j = P.bl X k) ∧ P.sq X = 0 ∧
    (∀ l l', P.rp X l = P.rp X l')

theorem isCW_zero : P.IsCW 0 := by
  refine ⟨fun _ _ => rfl, fun j k => ?_, ?_, fun _ _ => rfl⟩
  · simp [sp, synP]
  · funext k; simp [sq, synQ]

theorem isCW_add {X Y : Fin P.len → ZMod 2} (hX : P.IsCW X) (hY : P.IsCW Y) :
    P.IsCW (X + Y) := by
  refine ⟨fun k k' => ?_, fun j k => ?_, ?_, fun l l' => ?_⟩
  · simp only [bl_add, Pi.add_apply, hX.1 k k', hY.1 k k']
  · rw [sp_add, Pi.add_apply, hX.2.1 j k, hY.2.1 j k, bl_add, Pi.add_apply]
  · rw [sq_add, hX.2.2.1, hY.2.2.1, add_zero]
  · simp only [rp_add, Pi.add_apply, hX.2.2.2 l l', hY.2.2.2 l l']

/-- The product code. -/
noncomputable def code : Submodule (ZMod 2) (Fin P.len → ZMod 2) where
  carrier := {X | P.IsCW X}
  add_mem' hX hY := P.isCW_add hX hY
  zero_mem' := P.isCW_zero
  smul_mem' c X hX := by
    rcases zmod2_cases c with rfl | rfl
    · rw [zero_smul]; exact P.isCW_zero
    · rw [one_smul]; exact hX

theorem mem_code {X : Fin P.len → ZMod 2} : X ∈ P.code ↔ P.IsCW X := Iff.rfl

/-- The distinguished block coordinate. -/
noncomputable def i0 (ht : 0 < P.t) : Fin P.len := P.e (.inl ⟨0, ht⟩)

variable {P}

theorem bl_of_half {ht : 0 < P.t} {c : Fin P.len → ZMod 2} {b : ZMod 2}
    (hc : c ∈ half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) b) (k : Fin P.t) :
    P.bl c k = b := (hc.1.1 k ⟨0, ht⟩).trans hc.2

/-- Minimum of the two distances to the constant words. -/
theorem min_le_ws_add_const {κ : Type*} [Fintype κ] (v w : κ → ZMod 2)
    (hw : ∀ l l', w l = w l') : min (ws v) (ws (fun l => v l + 1)) ≤ ws (v + w) := by
  by_cases h : ∃ l, w l = 1
  · obtain ⟨l, hl⟩ := h
    have : w = fun _ => 1 := funext fun l' => (hw l' l).trans hl
    subst this
    exact min_le_right _ _
  · push Not at h
    have : w = 0 := funext fun l => (zmod2_cases (w l)).resolve_right (h l)
    subst this
    rw [add_zero]; exact min_le_left _ _

theorem ws_add_zero' {κ : Type*} [Fintype κ] (v : κ → ZMod 2) :
    ws (fun l => v l + 0) = ws v := by simp only [add_zero]

/-! ### The half-code distances -/

variable (P)

/-- The best codeword in `C_b` for `X` (constructed from the decoding lemma). -/
theorem exists_near (ht : 0 < P.t) (b : ZMod 2) (X : Fin P.len → ZMod 2) :
    ∃ c ∈ half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) b,
      hammingDistVec X c ≤ ws (fun k => P.bl X k + b) +
        max (ws (fun j => P.sp X j + b)) (ws (P.sq X)) +
          min (ws (P.rp X)) (ws (fun l => P.rp X l + 1)) := by
  obtain ⟨α, β, γ, h1, h2, h3⟩ := decode _ (fun j => P.sp X j + b) (P.sq X) le_rfl
  let ε : ZMod 2 := if ws (P.rp X) ≤ ws (fun l => P.rp X l + 1) then 0 else 1
  let c := P.word (fun _ => b) (P.al X + α) (P.be X + β) (P.ga X + γ) (fun _ => ε)
  have hsp : P.sp c = fun _ => b := by
    simp only [c, sp, al_word, ga_word, synP_add, h1]
    funext j; simp only [Pi.add_apply]
    rw [← add_assoc]
    have : synP (P.al X) (P.ga X) j + synP (P.al X) (P.ga X) j = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rw [this, zero_add]
  have hsq : P.sq c = 0 := by
    simp only [c, sq, be_word, ga_word, synQ_add, h2]
    funext k; simp only [Pi.add_apply, Pi.zero_apply]
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  refine ⟨c, ⟨⟨fun _ _ => by simp [c], fun j k => by rw [hsp]; simp [c], hsq,
    fun _ _ => by simp [c]⟩, by simp [c, i0, word]⟩, ?_⟩
  rw [dist_eq_weight, weight_split]
  simp only [bl_add, al_add, be_add, ga_add, rp_add, c, bl_word, al_word, be_word, ga_word, rp_word]
  have ea : P.al X + (P.al X + α) = α := by
    funext q; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
  have eb : P.be X + (P.be X + β) = β := by
    funext q; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
  have eg : P.ga X + (P.ga X + γ) = γ := by
    funext q; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
  rw [ea, eb, eg]
  have hb : ws (P.bl X + fun _ => b) = ws (fun k => P.bl X k + b) := rfl
  have hr : ws (P.rp X + fun _ => ε) =
      min (ws (P.rp X)) (ws (fun l => P.rp X l + 1)) := by
    simp only [ε]
    split_ifs with h
    · rw [min_eq_left h]; exact ws_add_zero' _
    · rw [min_eq_right (by omega)]; rfl
  rw [hb, hr]
  omega

theorem le_dist_half (ht : 0 < P.t) (b : ZMod 2) (X : Fin P.len → ZMod 2)
    {c : Fin P.len → ZMod 2} (hc : c ∈ half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) b) :
    ws (fun k => P.bl X k + b) + max (ws (fun j => P.sp X j + b)) (ws (P.sq X)) +
        min (ws (P.rp X)) (ws (fun l => P.rp X l + 1)) ≤ hammingDistVec X c := by
  have hcw := hc.1
  rw [dist_eq_weight, weight_split]
  simp only [bl_add, al_add, be_add, ga_add, rp_add]
  have hb : P.bl c = fun _ => b := funext (bl_of_half hc)
  have h1 : ws (P.bl X + P.bl c) = ws (fun k => P.bl X k + b) := by rw [hb]; rfl
  have hsyn := syn_lower (P.al X + P.al c) (P.be X + P.be c) (P.ga X + P.ga c)
  have e1 : synP (P.al X + P.al c) (P.ga X + P.ga c) = fun j => P.sp X j + b := by
    rw [synP_add]; funext j; simp only [Pi.add_apply]
    have := hcw.2.1 j ⟨0, ht⟩
    rw [hb] at this
    simp only [sp] at this
    rw [this]; rfl
  have e2 : synQ (P.be X + P.be c) (P.ga X + P.ga c) = P.sq X := by
    rw [synQ_add]
    have := hcw.2.2.1
    simp only [sq] at this
    rw [this, add_zero]; rfl
  rw [e1, e2] at hsyn
  have hr := min_le_ws_add_const (P.rp X) (P.rp c) hcw.2.2.2
  rw [h1]
  omega

theorem dS_half (ht : 0 < P.t) (b : ZMod 2) (X : Fin P.len → ZMod 2) :
    dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) b) X =
      ws (fun k => P.bl X k + b) + max (ws (fun j => P.sp X j + b)) (ws (P.sq X)) +
        min (ws (P.rp X)) (ws (fun l => P.rp X l + 1)) := by
  obtain ⟨c, hc, hd⟩ := P.exists_near ht b X
  exact le_antisymm ((dS_le hc).trans hd) (le_dS ⟨c, hc⟩ fun c' hc' => P.le_dist_half ht b X hc')

theorem nonconst (ht : 0 < P.t) : Nonconst (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) := by
  obtain ⟨c, hc, -⟩ := P.exists_near ht 0 0
  obtain ⟨c', hc', -⟩ := P.exists_near ht 1 0
  exact ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩

/-- The profile of a word: `d(X, C₀)` and `d(X, C₁)` in terms of four bounded numbers. -/
theorem profile (ht : 0 < P.t) (X : Fin P.len → ZMod 2) :
    ∃ A a b z, A ≤ P.t ∧ a ≤ P.m ∧ b ≤ P.L ∧ z ≤ P.s ∧
      dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 0) X = A + max a b + z ∧
      dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 1) X =
        (P.t - A) + max (P.m - a) b + z := by
  refine ⟨ws (P.bl X), ws (P.sp X), ws (P.sq X),
    min (ws (P.rp X)) (ws (fun l => P.rp X l + 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ws_le_card (P.bl X)
  · simpa using ws_le_card (P.sp X)
  · simpa using ws_le_card (P.sq X)
  · have := ws_add_const_one (P.rp X); simp only [Fintype.card_fin] at this; omega
  · rw [P.dS_half ht 0, ws_add_zero', ws_add_zero']
  · rw [P.dS_half ht 1]
    have h1 := ws_add_const_one (P.bl X)
    have h2 := ws_add_const_one (P.sp X)
    simp only [Fintype.card_fin] at h1 h2
    have e1 : ws (fun k => P.bl X k + 1) = P.t - ws (P.bl X) := by omega
    have e2 : ws (fun j => P.sp X j + 1) = P.m - ws (P.sp X) := by omega
    rw [e1, e2]

/-- `𝟏_{[a]}` on `Fin m`. -/
def indLt (m a : ℕ) : Fin m → ZMod 2 := fun j => if j.val < a then 1 else 0

theorem ws_indLt (m a : ℕ) : ws (indLt m a) = min a m := by
  unfold ws indLt
  have : ∀ j : Fin m, nz (if j.val < a then (1 : ZMod 2) else 0) = if j.val < a then 1 else 0 := by
    intro j; split_ifs <;> rfl
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then 1 else 0) m, Finset.sum_boole]
  have : (Finset.range m).filter (· < a) = Finset.range (min a m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [this]

/-- Witness words with `A = 0`, `z = s` and prescribed `a`, `b`. -/
theorem witness (ht : 0 < P.t) {a b : ℕ} (ha : a ≤ P.m) (hb : b ≤ P.L) :
    ∃ X, dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 0) X = max a b + P.s ∧
      dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 1) X =
        P.t + max (P.m - a) b + P.s := by
  set W := P.word 0 (indLt P.m a) (indLt P.L b) 0 (indLt (2 * P.s) P.s) with hW
  have hsp : P.sp W = indLt P.m a := by funext j; simp [W, sp, synP]
  have hsq : P.sq W = indLt P.L b := by funext j; simp [W, sq, synQ]
  have hA : ws (P.sp W) = a := by rw [hsp, ws_indLt]; omega
  have hB : ws (P.sq W) = b := by rw [hsq, ws_indLt]; omega
  have hz : ws (P.rp W) = P.s := by simp only [W, rp_word]; rw [ws_indLt]; omega
  have hz1 : ws (fun l => P.rp W l + 1) = P.s := by
    have := ws_add_const_one (P.rp W); simp only [Fintype.card_fin] at this; omega
  have hb0 : ws (P.bl W) = 0 := by simp only [W, bl_word]; exact ws_zero
  have hb1 : ws (fun k => P.bl W k + 1) = P.t := by
    have := ws_add_const_one (P.bl W); simp only [Fintype.card_fin] at this; omega
  have hA1 : ws (fun j => P.sp W j + 1) = P.m - a := by
    have := ws_add_const_one (P.sp W); simp only [Fintype.card_fin] at this; omega
  refine ⟨W, ?_, ?_⟩
  · rw [P.dS_half ht 0, ws_add_zero', ws_add_zero', hb0, hA, hB, hz, hz1, min_self]; ring
  · rw [P.dS_half ht 1, hb1, hA1, hB, hz, hz1, min_self]

/-! ### Codewords -/

/-- The codeword `(1^t, 𝟏_m, 0, 0, 0)`. -/
noncomputable def cOne : Fin P.len → ZMod 2 := P.word (fun _ => 1) (fun _ => 1) 0 0 0

/-- The codeword `(0, e_j, e_k, e_{jk}, 0)`. -/
noncomputable def cPair (j : Fin P.m) (k : Fin P.L) : Fin P.len → ZMod 2 :=
  P.word 0 (Pi.single j 1) (Pi.single k 1) (Pi.single (j, k) 1) 0

/-- The codeword `(0, 0, 0, 0, 1^{2s})`. -/
noncomputable def cRep : Fin P.len → ZMod 2 := P.word 0 0 0 0 (fun _ => 1)

theorem cOne_mem : P.cOne ∈ P.code := by
  refine ⟨fun _ _ => by simp [cOne], fun j k => ?_, ?_, fun _ _ => by simp [cOne]⟩
  · simp [cOne, sp, synP]
  · funext k; simp [cOne, sq, synQ]

theorem cPair_mem (j : Fin P.m) (k : Fin P.L) : P.cPair j k ∈ P.code := by
  refine ⟨fun _ _ => by simp [cPair], fun j' k' => ?_, ?_, fun _ _ => by simp [cPair]⟩
  · simp only [cPair, sp, synP, al_word, ga_word, bl_word, Pi.zero_apply]
    rw [sum_single_pair, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · funext k'
    simp only [cPair, sq, synQ, be_word, ga_word, Pi.zero_apply]
    rw [sum_single_pair', ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem cRep_mem : P.cRep ∈ P.code := by
  refine ⟨fun _ _ => by simp [cRep], fun j k => ?_, ?_, fun _ _ => by simp [cRep]⟩
  · simp [cRep, sp, synP]
  · funext k; simp [cRep, sq, synQ]

theorem weight_cOne : weight P.cOne = P.t + P.m := by
  rw [weight_split]
  simp only [cOne, bl_word, al_word, be_word, ga_word, rp_word, ws_zero]
  have h1 := ws_add_const_one (0 : Fin P.t → ZMod 2)
  have h2 := ws_add_const_one (0 : Fin P.m → ZMod 2)
  simp only [Fintype.card_fin, ws_zero, Pi.zero_apply, zero_add] at h1 h2
  rw [show (fun _ : Fin P.t => (1 : ZMod 2)) = fun _ => 1 from rfl]
  omega

/-- Every coordinate outside the block is separated from the block by a codeword. -/
theorem full_support (ht : 0 < P.t) (hm : 0 < P.m) (hL : 0 < P.L) :
    FullSupport P.code := by
  intro i
  obtain ⟨x, rfl⟩ := P.e.surjective i
  rcases x with k | j | k | ⟨j, k⟩ | l
  · exact ⟨_, P.cOne_mem, by simp [cOne, word]⟩
  · exact ⟨_, P.cOne_mem, by simp [cOne, word]⟩
  · exact ⟨_, P.cPair_mem ⟨0, hm⟩ k, by simp [cPair, word]⟩
  · exact ⟨_, P.cPair_mem j k, by simp [cPair, word]⟩
  · exact ⟨_, P.cRep_mem, by simp [cRep, word]⟩

theorem repClass_eq (ht : 0 < P.t) (hm : 0 < P.m) (hL : 0 < P.L) :
    repClass P.code (P.i0 ht) = Finset.univ.image fun k : Fin P.t => P.e (.inl k) := by
  ext i
  rw [mem_repClass, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := P.e.surjective i
    rcases x with k | j | k | ⟨j, k⟩ | l
    · exact ⟨k, Finset.mem_univ _, rfl⟩
    · have := h _ (P.cPair_mem j ⟨0, hL⟩)
      simp [cPair, word, i0] at this
    · have := h _ (P.cPair_mem ⟨0, hm⟩ k)
      simp [cPair, word, i0] at this
    · have := h _ (P.cPair_mem j k)
      simp [cPair, word, i0] at this
    · have := h _ P.cRep_mem
      simp [cRep, word, i0] at this
  · rintro ⟨k, -, rfl⟩ c hc
    exact hc.1 k ⟨0, ht⟩

theorem card_repClass (ht : 0 < P.t) (hm : 0 < P.m) (hL : 0 < P.L) :
    (repClass P.code (P.i0 ht)).card = P.t := by
  rw [P.repClass_eq ht hm hL, Finset.card_image_of_injective]
  · simp
  · intro a b h; simpa using h

theorem localMinWeight_eq (ht : 0 < P.t) : localMinWeight P.code (P.i0 ht) = P.t + P.m := by
  have h1 : P.cOne (P.i0 ht) = 1 := by simp [cOne, word, i0]
  obtain ⟨⟨c, hc, hci, hw⟩, hmin⟩ := localMinWeight_spec ⟨_, P.cOne_mem, h1⟩
  refine le_antisymm ((hmin _ P.cOne_mem h1).trans (P.weight_cOne).le) ?_
  rw [← hw, weight_split]
  have hb : P.bl c = fun _ => 1 := funext fun k => (hc.1 k ⟨0, ht⟩).trans hci
  have hs : P.sp c = fun _ => 1 := funext fun j => (hc.2.1 j ⟨0, ht⟩).trans hci
  have e1 : ws (P.bl c) = P.t := by
    rw [hb]; have := ws_add_const_one (0 : Fin P.t → ZMod 2)
    simp only [Fintype.card_fin, ws_zero, Pi.zero_apply, zero_add] at this; omega
  have e2 : ws (P.sp c) = P.m := by
    rw [hs]; have := ws_add_const_one (0 : Fin P.m → ZMod 2)
    simp only [Fintype.card_fin, ws_zero, Pi.zero_apply, zero_add] at this; omega
  have := ws_synP_le (P.al c) (P.ga c)
  simp only [sp] at e2
  omega

/-- With no repetition part and `t + m ≥ 3`, the minimum distance is at least `3`. -/
theorem three_le_weight (ht : 0 < P.t) (hs : P.s = 0) (htm : 3 ≤ P.t + P.m)
    {c : Fin P.len → ZMod 2} (hc : c ∈ P.code) (hne : c ≠ 0) : 3 ≤ weight c := by
  rw [weight_split]
  rcases zmod2_cases (P.bl c ⟨0, ht⟩) with h0 | h1
  · have hb : P.bl c = 0 := funext fun k => (hc.1 k ⟨0, ht⟩).trans h0
    have hsp : synP (P.al c) (P.ga c) = 0 := funext fun j => (hc.2.1 j ⟨0, ht⟩).trans h0
    have hr : P.rp c = 0 := by
      funext l; exact absurd l.2 (by omega)
    have hout : P.al c ≠ 0 ∨ P.be c ≠ 0 ∨ P.ga c ≠ 0 := by
      by_contra hcon; push Not at hcon
      apply hne
      rw [← P.word_parts c, hb, hcon.1, hcon.2.1, hcon.2.2, hr]
      funext i; obtain ⟨x, rfl⟩ := P.e.surjective i
      simp only [word, Equiv.symm_apply_apply]
      rcases x with k | j | k | q | l <;> rfl
    have := three_le_of_syn_zero (P.al c) (P.be c) (P.ga c) hsp hc.2.2.1 hout
    omega
  · have hb : P.bl c = fun _ => 1 := funext fun k => (hc.1 k ⟨0, ht⟩).trans h1
    have hs' : P.sp c = fun _ => 1 := funext fun j => (hc.2.1 j ⟨0, ht⟩).trans h1
    have e1 : ws (P.bl c) = P.t := by
      rw [hb]; have := ws_add_const_one (0 : Fin P.t → ZMod 2)
      simp only [Fintype.card_fin, ws_zero, Pi.zero_apply, zero_add] at this; omega
    have e2 : ws (P.sp c) = P.m := by
      rw [hs']; have := ws_add_const_one (0 : Fin P.m → ZMod 2)
      simp only [Fintype.card_fin, ws_zero, Pi.zero_apply, zero_add] at this; omega
    have := ws_synP_le (P.al c) (P.ga c)
    simp only [sp] at e2
    omega

end PC

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
