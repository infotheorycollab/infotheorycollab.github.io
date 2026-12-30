import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Protocol

/-! Theorem 1, Part 1 (finite-`k` converse): `p_k(C) ≤ 2^{-k E_f(C/k)}`, i.e.
`-(1/k) log₂ p_k(C) ≥ E_f(C/k)` for every `k ≥ 1` and `C ≥ 0`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k C : ℕ}

lemma succProb_nonneg (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (x : Fin k → 𝒳) (y : Fin k → 𝒴)
    (z : Fin k → Bool) : 0 ≤ pc.succProb c x y z := by
  unfold PCProtocol.succProb
  exact Finset.sum_nonneg fun i _ => by split_ifs; exact pc.law.nonneg i; exact le_rfl

lemma succProb_le_one (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (x : Fin k → 𝒳) (y : Fin k → 𝒴)
    (z : Fin k → Bool) : pc.succProb c x y z ≤ 1 := by
  unfold PCProtocol.succProb
  rw [← pc.law.sum_one]
  exact Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact pc.law.nonneg i

/-- Worst-case success probability of a protocol. -/
def worst (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) : ℝ :=
  ⨅ xy : (Fin k → 𝒳) × (Fin k → 𝒴), pc.succProb c xy.1 xy.2 (fk f xy.1 xy.2)

lemma worst_le (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C) (x y) :
    worst f c pc ≤ pc.succProb c x y (fk f x y) :=
  ciInf_le ⟨0, by rintro _ ⟨xy, rfl⟩; exact succProb_nonneg c pc _ _ _⟩ (x, y)

lemma worst_le_one [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool) (c : OutConv)
    (pc : KProt 𝒳 𝒴 k C) : worst f c pc ≤ 1 := by
  obtain ⟨x0⟩ := ‹Nonempty 𝒳›
  obtain ⟨y0⟩ := ‹Nonempty 𝒴›
  exact (worst_le f c pc (fun _ => x0) (fun _ => y0)).trans (succProb_le_one c pc _ _ _)

/-- `E_f(C/k) ≤ (1/k) log₂ (1/p)` for every protocol of worst-case success `p > 0`. -/
lemma Ef_le_of_protocol [NeZero k] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hsucc : ∀ x y, p ≤ pc.succProb c x y (fk f x y)) :
    Ef f c ((C : ℝ) / k) ≤ log2 (1 / p) / k := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hlog : 0 ≤ log2 (1 / p) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith))
      (Real.log_pos (by norm_num)).le
  unfold Ef
  refine Real.sSup_le ?_ (div_nonneg hlog hk.le)
  rintro _ ⟨μ, rfl⟩
  obtain ⟨A, hL, hU⟩ := protocol_converse pc f c p hp hsucc μ
  have hbdd : BddBelow (Set.range fun A : AuxSeq μ => max (A.L f c) (A.U f c - (C : ℝ) / k)) :=
    ⟨0, by rintro _ ⟨B, rfl⟩; exact le_max_of_le_left (AuxSeq.L_nonneg B f c)⟩
  refine (csInf_le hbdd ⟨A, rfl⟩).trans (max_le ?_ ?_)
  · rw [le_div_iff₀ hk]; linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk]; linarith

/-- **Theorem 1, Part 1 (finite-`k` converse).** `p_k(C) ≤ 2^{-k E_f(C/k)}`. -/
theorem pk_le [NeZero k] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    pk f c k C ≤ (2 : ℝ) ^ (-(k : ℝ) * Ef f c ((C : ℝ) / k)) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  unfold pk
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨pc, rfl⟩
  change worst f c pc ≤ _
  by_cases hw : worst f c pc ≤ 0
  · exact hw.trans (by positivity)
  push_neg at hw
  obtain ⟨xy⟩ : Nonempty ((Fin k → 𝒳) × (Fin k → 𝒴)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : worst f c pc = 0 := Real.iInf_of_isEmpty _
    linarith
  have hw1 : worst f c pc ≤ 1 :=
    (worst_le f c pc xy.1 xy.2).trans (succProb_le_one c pc _ _ _)
  have hE := Ef_le_of_protocol f c pc (worst f c pc) hw hw1 (worst_le f c pc)
  have hl : log2 (1 / worst f c pc) = -log2 (worst f c pc) := by
    unfold log2; rw [one_div, Real.log_inv]; ring
  rw [hl, le_div_iff₀ hk] at hE
  have h2 : (2 : ℝ) ^ log2 (worst f c pc) = worst f c pc := Real.rpow_logb (by norm_num) (by norm_num) hw
  rw [← h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The zero-communication guessing protocol (uniform guess of the `k` output bits). -/
def guessProt (k C : ℕ) : KProt 𝒳 𝒴 k C where
  s := Fintype.card (Fin k → Bool)
  law := @ProbDist.uniform _ _ ⟨⟨0, Fintype.card_pos⟩⟩
  tree := fun i => DTree.leaf (fun _ => (Fintype.equivFin (Fin k → Bool)).symm i)
    (fun _ => (Fintype.equivFin (Fin k → Bool)).symm i)
  depth_le := fun i => by simp [DTree.depth]

lemma guess_succ (c : OutConv) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (z : Fin k → Bool) :
    (guessProt (𝒳 := 𝒳) (𝒴 := 𝒴) k C).succProb c x y z =
      1 / (Fintype.card (Fin k → Bool) : ℝ) := by
  classical
  set e := Fintype.equivFin (Fin k → Bool)
  have hS : ∀ i, Succeeds c ((guessProt (𝒳 := 𝒳) (𝒴 := 𝒴) k C).tree i) x y z ↔ i = e z := by
    intro i
    have : e.symm i = z ↔ i = e z := Equiv.symm_apply_eq e
    cases c <;> simp [Succeeds, DTree.run, guessProt, e, this]
  unfold PCProtocol.succProb
  rw [Finset.sum_eq_single (show Fin (guessProt (𝒳 := 𝒳) (𝒴 := 𝒴) k C).s from e z)]
  · rw [if_pos ((hS _).mpr rfl)]
    simp only [guessProt, ProbDist.uniform, Fintype.card_fin]
  · intro b _ hb; rw [if_neg (fun h => hb ((hS b).mp h))]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pk_pos [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    0 < pk f c k C := by
  have hcard : (0 : ℝ) < Fintype.card (Fin k → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hg : 1 / (Fintype.card (Fin k → Bool) : ℝ) ≤ worst f c (guessProt (𝒳 := 𝒳) (𝒴 := 𝒴) k C) :=
    le_ciInf fun xy => (guess_succ c _ _ _).ge
  have hb : BddAbove (Set.range fun pc : KProt 𝒳 𝒴 k C => worst f c pc) :=
    ⟨1, by rintro _ ⟨pc, rfl⟩; exact worst_le_one f c pc⟩
  have := le_csSup hb ⟨guessProt k C, rfl⟩
  exact lt_of_lt_of_le (by positivity) (hg.trans this)

/-- **Theorem 1, Part 1 (logarithmic form).** `-(1/k) log₂ p_k(C) ≥ E_f(C/k)`. -/
theorem converse_log [NeZero k] [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    Ef f c ((C : ℝ) / k) ≤ -(1 / (k : ℝ)) * log2 (pk f c k C) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have h1 := Real.log_le_log (pk_pos (k := k) (C := C) f c) (pk_le (k := k) (C := C) f c)
  rw [Real.log_rpow (by norm_num)] at h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : log2 (pk f c k C) ≤ -(k : ℝ) * Ef f c ((C : ℝ) / k) := by
    unfold log2; rw [div_le_iff₀ hl2]; exact h1
  rw [neg_mul, one_div, ← div_eq_inv_mul, le_neg, div_le_iff₀ hk]
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
