import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs
import InfoTheory.Known.Coding

/-! The finite Gilbert packing bound instantiates the asymptotic GV lower distance
bound in both of the manuscript's limit conventions. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set
open scoped BigOperators

private lemma gv_binary_code_size {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1)
    {n : ℕ} (hn : 0 < n) :
    Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ maxCodeSize 2 n (Nat.ceil (dGV R * (n : ℝ))) := by
  let δ := dGV R
  let d := Nat.ceil (δ * (n : ℝ))
  let A := maxCodeSize 2 n d
  have hδ := dGV_mem hR₀ hR₁
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (mul_pos hδ.1 hn')
  let m := d - 1
  have hdm : d = m + 1 := by omega
  have hm : (m : ℝ) ≤ δ * n := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ δ * (n : ℝ) from (mul_pos hδ.1 hn').le)
    change (d : ℝ) < δ * (n : ℝ) + 1 at ht
    rw [hdm, Nat.cast_add, Nat.cast_one] at ht
    linarith
  let V := ∑ i ∈ Finset.range (m + 1), (n.choose i : ℝ)
  let L := δ * Real.log δ + (1 - δ) * Real.log (1 - δ)
  have hball : V * Real.exp ((n : ℝ) * L) ≤ 1 :=
    InfoTheory.Known.sum_choose_mul_exp_le_one hδ.1 hδ.2.le n m hm
  have hpack := InfoTheory.Known.gilbert_varshamov_bound (q := 2) (n := n) hd
  simp only [Nat.add_one_sub_one, one_pow, mul_one] at hpack
  change 2 ^ n ≤ A * ∑ i ∈ Finset.range d, n.choose i at hpack
  rw [hdm] at hpack
  have hpack' : (2 : ℝ) ^ n ≤ (A : ℝ) * V := by
    have hcast := (Nat.cast_le (α := ℝ)).2 hpack
    push_cast at hcast
    exact hcast
  have hrate : (2 : ℝ) ^ ((n : ℝ) * R) = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos zero_lt_two,
      ← Real.exp_add]
    congr 1
    have hH := InfoTheory.Known.binaryEntropy_mul_log_two hδ.1 (by linarith [hδ.2])
    have hspec : 1 - binaryEntropy δ = R := dGV_spec hR₀ hR₁
    change binaryEntropy δ * Real.log 2 = -L at hH
    have hδR : binaryEntropy δ = 1 - R := by linarith only [hspec]
    rw [hδR] at hH
    linear_combination -(n : ℝ) * hH
  apply Nat.ceil_le.mpr
  calc
    (2 : ℝ) ^ ((n : ℝ) * R) = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * L) := hrate
    _ ≤ ((A : ℝ) * V) * Real.exp ((n : ℝ) * L) :=
      mul_le_mul_of_nonneg_right hpack' (Real.exp_pos _).le
    _ = (A : ℝ) * (V * Real.exp ((n : ℝ) * L)) := mul_assoc _ _ _
    _ ≤ (A : ℝ) * 1 := mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg A)
    _ = (A : ℝ) := mul_one _

theorem gv_binary_distance {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1)
    {n : ℕ} (hn : 0 < n) :
    dGV R ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) := by
  classical
  let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  let d := Nat.ceil (dGV R * (n : ℝ))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM : 2 ≤ M := by
    have h : 1 < (M : ℝ) :=
      (Real.one_lt_rpow one_lt_two (mul_pos hn' hR₀)).trans_le (Nat.le_ceil _)
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  obtain ⟨C, hC, hcard⟩ := InfoTheory.Known.le_maxCodeSize_iff.1 (gv_binary_code_size hR₀ hR₁ hn)
  let e : Fin 2 ≃ Bool := (Fintype.equivFinOfCardEq (by decide : Fintype.card Bool = 2)).symm
  let c : Fin M ≃ {x // x ∈ C} := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let enc : Fin M → Fin n → Bool := fun i t => e ((c i).val t)
  have hpair (i j : Fin M) (hij : i ≠ j) :
      d ≤ hammingDist (enc i) (enc j) := by
    have hne : (c i).val ≠ (c j).val := fun ho => hij (c.injective (Subtype.ext ho))
    have hd : d ≤ hammingDistVec (c i).val (c j).val := hC _ (c i).property _ (c j).property hne
    have heq : hammingDist (enc i) (enc j) = hammingDistVec (c i).val (c j).val := by
      simp [enc, hammingDist, hammingDistVec, e.injective.eq_iff]
    exact heq.symm ▸ hd
  have hmin : d ≤ codeMinDist enc := by
    let i : Fin M := ⟨0, by omega⟩
    let j : Fin M := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro he
      have := congrArg Fin.val he
      norm_num [i, j] at this
    refine le_csInf ⟨_, i, j, hij, rfl⟩ ?_
    rintro _ ⟨u, v, huv, rfl⟩
    exact hpair u v huv
  have hDn : codeMinDist enc ≤ Dn n M := by
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro _ ⟨f, rfl⟩
      let i : Fin M := ⟨0, by omega⟩
      let j : Fin M := ⟨1, by omega⟩
      have hij : i ≠ j := by
        intro he
        have := congrArg Fin.val he
        norm_num [i, j] at this
      have hle : codeMinDist f ≤ hammingDist (f i) (f j) :=
        Nat.sInf_le (s := {d : ℕ | ∃ a b : Fin M, a ≠ b ∧ d = hammingDist (f a) (f b)})
          ⟨i, j, hij, rfl⟩
      calc
        codeMinDist f ≤ hammingDist (f i) (f j) := hle
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    · exact ⟨enc, rfl⟩
  exact (le_div_iff₀ hn').2 ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hmin.trans hDn)))

run_cmd do
  let result := ``gv_binary_distance
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
