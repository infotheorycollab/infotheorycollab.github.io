import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTypeConverse

/-! Theorem 1, Step 2. Remove small types independently within each key,
then apply the per-type receiver bound to the original message count. -/

open InfoTheory Finset Real
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I : Type*} [Fintype I] [DecidableEq I] {n M : ℕ}

/-- Each active count lies in {0,...,n}. Labels distinguish symbols,
including symbols whose receiver output laws agree. -/
def multiActiveType (x : Fin n → Option I) (i : I) : Fin (n+1) :=
  ⟨(univ.filter fun j => x j = some i).card, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter fun j => x j = some i))⟩

def multiTypeClass (X : Fin M → Fin n → Option I) (j : Fin M) : Finset (Fin M) :=
  univ.filter fun k => multiActiveType (X k) = multiActiveType (X j)

/-- Equality at the cutoff retains the type. -/
def multiRetained (X : Fin M → Fin n → Option I) : Finset (Fin M) :=
  univ.filter fun j => (M:ℝ) / ((n:ℝ)+1)^(Fintype.card I+2) ≤ (multiTypeClass X j).card

/-- Per-key combinatorial bound, independent of the channel laws. -/
theorem multiRetained_count (X : Fin M → Fin n → Option I) :
    (M:ℝ) - (M:ℝ)/((n:ℝ)+1)^2 ≤ (multiRetained X).card := by
  let b := (M:ℝ) / ((n:ℝ)+1)^(Fintype.card I+2)
  let bad := univ.filter fun j => ((multiTypeClass X j).card:ℝ) < b
  have hp : (multiRetained X).card + bad.card = M := by
    simpa only [multiRetained,bad,b,not_le,card_univ,Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
        (fun j => b ≤ ((multiTypeClass X j).card:ℝ))
  have hbad : (bad.card:ℝ) ≤ (Fintype.card (I → Fin (n+1)):ℝ) * b :=
    small_fibers_card_bound univ (fun j => multiActiveType (X j)) b (by unfold b; positivity)
  have hs : (Fintype.card (I → Fin (n+1)):ℝ) * b = (M:ℝ)/((n:ℝ)+1)^2 := by
    unfold b
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_add]
    have h : 0 < ((n:ℝ)+1)^Fintype.card I := by positivity
    field_simp
  rw [hs] at hbad
  have hpr : ((multiRetained X).card:ℝ) + bad.card = M := by exact_mod_cast hp
  linarith only [hpr,hbad]

/-- All but a fraction (n+1)⁻² at each key satisfy the bound for log M.
The receiver error hypothesis uses the actual word law and each key's
decoder, with no prescribed distribution on messages or keys. -/
theorem multiRetained_log (P : Option I → ProbDist Y)
    (hQ : ∀ y, 0 < (P none).pmf y) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C) :
    ∃ B : ℝ, ∀ (n M K : ℕ) (enc : Fin K → Fin M → Fin n → Option I)
      (dec : Fin K → (Fin n → Y) → Fin M),
      (∀ k j, (∑ y, if dec k y ≠ j then (trueWordLaw (P ∘ enc k j)).pmf y else 0) ≤ ε) →
      ∀ k : Fin K, (M:ℝ) - (M:ℝ)/((n:ℝ)+1)^2 ≤ (multiRetained (enc k)).card ∧
        ∀ j ∈ multiRetained (enc k),
          let m := fun i => (multiActiveType (enc k j) i).val
          let μ := ∑ i, (m i:ℝ) * trueRowMean (P none) (P (some i))
          let V := ∑ i, (m i:ℝ) * trueRowVar (P none) (P (some i))
          log M ≤ μ + gaussQinv (1-ε) * √V + B +
            ((Fintype.card I:ℝ)+3) * log ((n:ℝ)+2) := by
  obtain ⟨B,hB⟩ := multiType_log P hQ he he' hc hBE
  refine ⟨B,?_⟩
  intro n M K enc dec herr k
  refine ⟨multiRetained_count (enc k),?_⟩
  intro j hj m μ V
  let J := multiTypeClass (enc k) j
  have hJ : J.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hcount (a : Fin M) (ha : a ∈ J) (i : I) :
      (univ.filter fun l => enc k a l = some i).card = m i := by
    have h : multiActiveType (enc k a) = multiActiveType (enc k j) := (mem_filter.mp ha).2
    exact congrArg Fin.val (congrFun h i)
  have htype := hB n M (enc k) (dec k) J m hJ hcount (fun a _ => herr k a)
  change log J.card ≤ μ + gaussQinv (1-ε) * √V + B + log ((n:ℝ)+2) at htype
  have hcut : (M:ℝ) / ((n:ℝ)+1)^(Fintype.card I+2) ≤ J.card := (mem_filter.mp hj).2
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr ((Nat.zero_le j.val).trans_lt j.isLt)
  have hc' := Real.log_le_log hm ((div_le_iff₀ (by positivity)).mp hcut)
  rw [Real.log_mul (Nat.cast_pos.mpr hJ.card_pos).ne' (by positivity), Real.log_pow,
    Nat.cast_add, Nat.cast_ofNat] at hc'
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < n+1)
    (by linarith : (n:ℝ)+1 ≤ (n:ℝ)+2)
  linarith only [hc',htype,mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (Fintype.card I:ℝ)+2 by positivity)]

end

open Lean in
run_cmd do
  for decl in [``multiRetained_count, ``multiRetained_log] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
