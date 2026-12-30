import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Converse
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.InfoBound
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Tree

/-! From a public-coin protocol to the entropic converse (Section III): the tilted joint law
`P(s, z) = μ^k(z) w(s) 1[success] / q(z)`, its slot encoding, and the bound
`k max{L, U - C/k} ≤ log₂ (1/p)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

lemma piProdDist_coord {n : ℕ} {γ : Type} [Fintype γ] (Qs : Fin n → ProbDist γ) (j : Fin n) :
    (piProdDist Qs).map (fun z => z j) = Qs j := by
  classical
  apply probDist_ext_cdpd
  intro a
  unfold ProbDist.map piProdDist
  simp only
  have h1 : ∀ z : Fin n → γ, (if z j = a then ∏ i, (Qs i).pmf (z i) else 0) =
      ∏ i, ((Qs i).pmf (z i) * (if i = j then (if z i = a then 1 else 0) else 1)) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j]
    by_cases h : z j = a <;> simp [h]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => (Qs i).pmf b * if i = j then (if b = a then 1 else 0) else 1)]
  have h2 : ∀ i, ∑ b, (Qs i).pmf b * (if i = j then (if b = a then 1 else 0) else 1) =
      if i = j then (Qs j).pmf a else 1 := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, (Qs i).sum_one]
  simp_rw [h2]
  rw [Finset.prod_ite_eq' Finset.univ j]
  simp

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k C : ℕ}

/-- Alice's input block of `z`. -/
def xsOf (z : Fin k → 𝒳 × 𝒴) : Fin k → 𝒳 := fun j => (z j).1

/-- Bob's input block of `z`. -/
def ysOf (z : Fin k → 𝒳 × 𝒴) : Fin k → 𝒴 := fun j => (z j).2

/-- Protocol type on `k` copies. -/
abbrev KProt (𝒳 𝒴 : Type) (k C : ℕ) := PCProtocol (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool) C

/-- Success probability `q(z)` on input block `z`. -/
def qOf (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (z : Fin k → 𝒳 × 𝒴) : ℝ :=
  pc.succProb c (xsOf z) (ysOf z) (fk f (xsOf z) (ysOf z))

open Classical in
/-- Seed weight on success. -/
def eOf (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (i : Fin pc.s)
    (z : Fin k → 𝒳 × 𝒴) : ℝ :=
  if Succeeds c (pc.tree i) (xsOf z) (ysOf z) (fk f (xsOf z) (ysOf z)) then pc.law.pmf i else 0

lemma qOf_eq (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (z : Fin k → 𝒳 × 𝒴) :
    qOf f c pc z = ∑ i, eOf f c pc i z := by
  unfold qOf eOf PCProtocol.succProb
  rfl

lemma eOf_nonneg (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (i : Fin pc.s)
    (z : Fin k → 𝒳 × 𝒴) : 0 ≤ eOf f c pc i z := by
  unfold eOf; split_ifs
  · exact pc.law.nonneg i
  · exact le_rfl

/-- The tilted joint law of seed and inputs. -/
def tilt (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (μ : ProbDist (𝒳 × 𝒴))
    (hq : ∀ z, 0 < qOf f c pc z) : ProbDist (Fin pc.s × (Fin k → 𝒳 × 𝒴)) where
  pmf := fun ω => (piProdDist fun _ : Fin k => μ).pmf ω.2 / qOf f c pc ω.2 * eOf f c pc ω.1 ω.2
  nonneg := fun ω => mul_nonneg (div_nonneg ((piProdDist _).nonneg _) (hq _).le)
    (eOf_nonneg f c pc _ _)
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ z : Fin k → 𝒳 × 𝒴, ∑ i, (piProdDist fun _ : Fin k => μ).pmf z / qOf f c pc z *
        eOf f c pc i z = (piProdDist fun _ : Fin k => μ).pmf z := by
      intro z
      rw [← Finset.mul_sum, ← qOf_eq, div_mul_cancel₀ _ (hq z).ne']
    simp_rw [this]
    exact (piProdDist _).sum_one

lemma tilt_snd (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (μ : ProbDist (𝒳 × 𝒴))
    (hq : ∀ z, 0 < qOf f c pc z) :
    (tilt f c pc μ hq).map (fun ω => ω.2) = piProdDist fun _ : Fin k => μ := by
  classical
  apply probDist_ext_cdpd
  intro z
  unfold ProbDist.map
  simp only
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_eq_single z (fun b _ hb => if_neg hb)
    (fun h => absurd (Finset.mem_univ z) h)).trans ?_
  simp only [↓reduceIte]
  unfold tilt
  simp only
  rw [← Finset.mul_sum, ← qOf_eq, div_mul_cancel₀ _ (hq z).ne']

/-- Slot pairs read as a sequence. -/
def bitsOf (v : Fin C → Bool × Bool) : ℕ → Bool × Bool :=
  fun n => if h : n < C then v ⟨n, h⟩ else (false, false)

section Slots

variable (pc : KProt 𝒳 𝒴 k C)

/-- Node reached after `n` steps on `ω = (seed, z)`. -/
def nodeAt (n : ℕ) (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) : DTree (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool) :=
  DTree.node (xsOf ω.2) (ysOf ω.2) (pc.tree ω.1) n

/-- Alice active in step `c`. -/
def actAf (c : Fin C) (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) : Bool := (nodeAt pc c ω).isA
/-- Bob active in step `c`. -/
def actBf (c : Fin C) (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) : Bool := (nodeAt pc c ω).isB
/-- Alice slot bit of step `c`. -/
def aSf (c : Fin C) (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) : Bool :=
  (nodeAt pc c ω).isA && (nodeAt pc c ω).msgA (xsOf ω.2)
/-- Bob slot bit of step `c`. -/
def bSf (c : Fin C) (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) : Bool :=
  (nodeAt pc c ω).isB && (nodeAt pc c ω).msgB (ysOf ω.2)

/-- The public prefix decodes the reached node. -/
lemma decode (ℓ n : ℕ) (hn : n ≤ C) (hℓ : ∀ m < n, 2 * m + 2 < ℓ)
    (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) :
    DTree.adv (bitsOf (slotLev (fun ω => ω.1) (aSf pc) (bSf pc) ℓ ω).2) (pc.tree ω.1) n =
      nodeAt pc n ω := by
  rw [DTree.adv_congr _ (bitsOf fun c => (aSf pc c ω, bSf pc c ω)) _ n]
  · apply DTree.adv_eq_node
    intro m hm
    have hmC : m < C := by omega
    simp only [bitsOf, hmC, dite_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [aSf, nodeAt] at h ⊢; rw [h]; rfl
    · simp only [bSf, nodeAt] at h ⊢; rw [h]; rfl
  · intro m hm
    have hmC : m < C := by omega
    have h1 : 2 * m + 1 < ℓ := by have := hℓ m hm; omega
    have h2 := hℓ m hm
    simp [bitsOf, hmC, slotLev, h1, h2]

lemma slotLev_fst (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ω : Fin pc.s × (Fin k → 𝒳 × 𝒴)) :
    (slotLev (fun ω => ω.1) (aSf pc) (bSf pc) ℓ ω).1 = some ω.1 := by
  simp [slotLev, hℓ]

/-- **Protocol converse.** A protocol whose success probability is at least `p > 0` on every
input yields, for every `μ`, a single-copy auxiliary sequence with
`k L ≤ log₂ (1/p)` and `k U ≤ log₂ (1/p) + C`. -/
theorem protocol_converse [NeZero k] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (p : ℝ) (hp : 0 < p)
    (hsucc : ∀ x y, p ≤ pc.succProb c x y (fk f x y)) (μ : ProbDist (𝒳 × 𝒴)) :
    ∃ A : AuxSeq μ, (k : ℝ) * A.L f c ≤ log2 (1 / p) ∧
      (k : ℝ) * A.U f c ≤ log2 (1 / p) + C := by
  classical
  have hqp : ∀ z, p ≤ qOf f c pc z := fun z => hsucc _ _
  have hq : ∀ z, 0 < qOf f c pc z := fun z => lt_of_lt_of_le hp (hqp z)
  set P := tilt f c pc μ hq with hPdef
  let Z : Fin k → Fin pc.s × (Fin k → 𝒳 × 𝒴) → 𝒳 × 𝒴 := fun j ω => ω.2 j
  have hlaw : ∀ j, P.map (Z j) = μ := by
    intro j
    have : P.map (Z j) = (P.map (fun ω => ω.2)).map (fun z => z j) := by rw [map_comp_eq]; rfl
    rw [this, hPdef, tilt_snd, piProdDist_coord]
  have hZ : IndepFamily P Z := by
    unfold IndepFamily
    rw [show (fun j => P.map (Z j)) = fun _ => μ from funext hlaw]
    exact tilt_snd f c pc μ hq
  -- success on the support
  have hsupp : ∀ ω, P.pmf ω ≠ 0 →
      Succeeds c (pc.tree ω.1) (xsOf ω.2) (ysOf ω.2) (fk f (xsOf ω.2) (ysOf ω.2)) := by
    intro ω hω
    by_contra hns
    apply hω
    show _ / _ * eOf f c pc ω.1 ω.2 = 0
    unfold eOf
    rw [if_neg hns, mul_zero]
  have hrun : ∀ ω : Fin pc.s × (Fin k → 𝒳 × 𝒴), (pc.tree ω.1).run (xsOf ω.2) (ysOf ω.2) =
      ((nodeAt pc C ω).outA (xsOf ω.2), (nodeAt pc C ω).outB (ysOf ω.2)) := fun ω =>
    DTree.run_eq_out (xsOf ω.2) (ysOf ω.2) (pc.tree ω.1) C (pc.depth_le ω.1)
  obtain ⟨A, hL, hU⟩ := entropic_converse f c μ P Z hZ hlaw (fun ω => ω.1) (aSf pc) (bSf pc)
    (actAf pc) (actBf pc)
    (fun i => ⟨fun xl => xl.2.1.elim false (fun s =>
        (DTree.adv (bitsOf xl.2.2) (pc.tree s) i.val).isA &&
          (DTree.adv (bitsOf xl.2.2) (pc.tree s) i.val).msgA xl.1), fun ω => by
      simp only [slotLev_fst pc (2 * i.val + 1) (by omega) ω, Option.elim]
      rw [decode pc (2 * i.val + 1) i.val i.isLt.le (fun m hm => by omega) ω]
      rfl⟩)
    (fun i => ⟨fun yl => yl.2.1.elim false (fun s =>
        (DTree.adv (bitsOf yl.2.2) (pc.tree s) i.val).isB &&
          (DTree.adv (bitsOf yl.2.2) (pc.tree s) i.val).msgB yl.1), fun ω => by
      simp only [slotLev_fst pc (2 * i.val + 2) (by omega) ω, Option.elim]
      rw [decode pc (2 * i.val + 2) i.val i.isLt.le (fun m hm => by omega) ω]
      rfl⟩)
    (fun i => ⟨fun l => l.1.elim false (fun s => (DTree.adv (bitsOf l.2) (pc.tree s) i.val).isA),
      fun ω => by
        simp only [slotLev_fst pc (2 * i.val + 1) (by omega) ω, Option.elim]
        rw [decode pc (2 * i.val + 1) i.val i.isLt.le (fun m hm => by omega) ω]
        rfl⟩)
    (fun i => ⟨fun l => l.1.elim false (fun s => (DTree.adv (bitsOf l.2) (pc.tree s) i.val).isB),
      fun ω => by
        simp only [slotLev_fst pc (2 * i.val + 2) (by omega) ω, Option.elim]
        rw [decode pc (2 * i.val + 2) i.val i.isLt.le (fun m hm => by omega) ω]
        rfl⟩)
    (fun i ω h => by
      simp only [aSf]
      rw [show (nodeAt pc i ω).isA = false from h, Bool.false_and])
    (fun i ω h => by
      simp only [bSf]
      rw [show (nodeAt pc i ω).isB = false from h, Bool.false_and])
    (fun i ω h => DTree.isA_isB _ h)
    ⟨fun yl => yl.2.1.elim (fun _ => false) (fun s =>
        (DTree.adv (bitsOf yl.2.2) (pc.tree s) C).outB yl.1), fun ω hω => by
      simp only [slotLev_fst pc (2 * C + 1) (by omega) ω, Option.elim]
      rw [decode pc (2 * C + 1) C le_rfl (fun m hm => by omega) ω]
      have hS := hsupp ω hω
      show fk f (xsOf ω.2) (ysOf ω.2) = DTree.outB (ysOf ω.2) (nodeAt pc C ω)
      have h2 : ((pc.tree ω.1).run (xsOf ω.2) (ysOf ω.2)).2 = DTree.outB (ysOf ω.2) (nodeAt pc C ω) := by
        rw [hrun ω]
      rw [← h2]
      cases c with
      | bobOnly => exact hS.symm
      | bothLocal => exact hS.2.symm⟩
    (fun hc => ⟨fun xl => xl.2.1.elim (fun _ => false) (fun s =>
        (DTree.adv (bitsOf xl.2.2) (pc.tree s) C).outA xl.1), fun ω hω => by
      simp only [slotLev_fst pc (2 * C + 1) (by omega) ω, Option.elim]
      rw [decode pc (2 * C + 1) C le_rfl (fun m hm => by omega) ω]
      have hS := hsupp ω hω
      show fk f (xsOf ω.2) (ysOf ω.2) = DTree.outA (xsOf ω.2) (nodeAt pc C ω)
      have h2 : ((pc.tree ω.1).run (xsOf ω.2) (ysOf ω.2)).1 = DTree.outA (xsOf ω.2) (nodeAt pc C ω) := by
        rw [hrun ω]
      rw [← h2]
      subst hc
      exact hS.1.symm⟩)
  have hinj : Function.Injective fun ω : Fin pc.s × (Fin k → 𝒳 × 𝒴) =>
      (ω.1, fun j => Z j ω) := by
    intro a b h
    exact Prod.ext (congrArg Prod.fst h) (funext fun j => congrFun (congrArg Prod.snd h) j)
  have hI : seedInfo P Z (fun ω => ω.1) ≤ log2 (1 / p) := by
    refine info_le_log_inv P (fun ω => ω.1) (fun ω j => Z j ω) hinj pc.law
      (piProdDist fun _ : Fin k => μ) (tilt_snd f c pc μ hq) (qOf f c pc) p hp hqp ?_
    intro ω
    by_cases h : Succeeds c (pc.tree ω.1) (xsOf ω.2) (ysOf ω.2) (fk f (xsOf ω.2) (ysOf ω.2))
    · right
      show _ / _ * eOf f c pc ω.1 ω.2 = _
      unfold eOf
      rw [if_pos h]
      ring
    · left
      show _ / _ * eOf f c pc ω.1 ω.2 = 0
      unfold eOf
      rw [if_neg h, mul_zero]
  exact ⟨A, hL.trans hI, by linarith⟩

end Slots

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
