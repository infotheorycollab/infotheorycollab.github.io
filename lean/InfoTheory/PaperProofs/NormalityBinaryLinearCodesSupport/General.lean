import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Basic

/-!
# Arbitrary (possibly nonlinear) binary codes

For a set `C ⊆ 𝔽₂ⁿ` we use

* `ρ(x) = d(x, C)` (`rho`), the covering radius `R = max_x ρ(x)` (`covR`),
* the half codes `Cₐ⁽ⁱ⁾ = {c ∈ C : c_i = a}` (`half`) and the norm sum
  `d(x, C₀⁽ⁱ⁾) + d(x, C₁⁽ⁱ⁾)` (`nsum`), and the norm `N⁽ⁱ⁾ = max_x nsum x` (`gNorm`, in `ℕ∞`,
  with `d(x, ∅) = ∞`).

For a linear code these are the definitions of `InfoTheory.Problems.NormalityBinaryLinearCodes`:
`covR ↑C = coveringRadius C` and `gNorm ↑C i = normAt C i`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- `d(x, S)` as a natural number (`0` for the empty set). -/
noncomputable def dS (S : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℕ :=
  sInf {d | ∃ c ∈ S, hammingDistVec x c = d}

theorem dS_le {S : Set (Fin n → ZMod 2)} {x c : Fin n → ZMod 2} (hc : c ∈ S) :
    dS S x ≤ hammingDistVec x c := Nat.sInf_le ⟨c, hc, rfl⟩

theorem exists_dS {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) (x : Fin n → ZMod 2) :
    ∃ c ∈ S, hammingDistVec x c = dS S x := by
  obtain ⟨c, hc⟩ := hS
  exact Nat.sInf_mem (s := {d | ∃ c ∈ S, hammingDistVec x c = d}) ⟨_, c, hc, rfl⟩

theorem le_dS {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) {x : Fin n → ZMod 2} {m : ℕ}
    (h : ∀ c ∈ S, m ≤ hammingDistVec x c) : m ≤ dS S x := by
  obtain ⟨c, hc, hd⟩ := exists_dS hS x
  rw [← hd]; exact h c hc

theorem dS_mono {S S' : Set (Fin n → ZMod 2)} (hS : S.Nonempty) (h : S ⊆ S')
    (x : Fin n → ZMod 2) : dS S' x ≤ dS S x := by
  obtain ⟨c, hc, hd⟩ := exists_dS hS x
  rw [← hd]; exact dS_le (h hc)

theorem dist_flip (x c : Fin n → ZMod 2) (h : Fin n) :
    hammingDistVec (x + ind {h}) c + (if x h = c h then 0 else 2) =
      hammingDistVec x c + 1 := by
  rw [dist_eq_weight, dist_eq_weight]
  have e : x + ind {h} + c = x + c + ind {h} := by abel
  rw [e]
  have h1 := weight_add_add_ov (x + c) (ind {h})
  rw [weight_ind_singleton] at h1
  have h2 : ov (x + c) (ind {h}) = if x h = c h then 0 else 1 := by
    rw [ov, Finset.sum_eq_single h]
    · simp only [Pi.add_apply, ind, Finset.mem_singleton, if_true]
      by_cases hh : x h = c h
      · rw [if_pos hh, hh, zmod2_add_self]; rfl
      · rw [if_neg hh]
        have : x h + c h ≠ 0 := fun h' => hh (by
          have := congrArg (· + c h) h'; simpa [add_assoc, zmod2_add_self] using this)
        simp [nz, this]
    · intro k _ hk; simp [ind, hk, nz]
    · simp
  split_ifs at h2 ⊢ <;> omega

theorem dist_flip_le (x c : Fin n → ZMod 2) (h : Fin n) :
    hammingDistVec (x + ind {h}) c ≤ hammingDistVec x c + 1 := by
  have := dist_flip x c h; split_ifs at this <;> omega

theorem dist_le_flip (x c : Fin n → ZMod 2) (h : Fin n) :
    hammingDistVec x c ≤ hammingDistVec (x + ind {h}) c + 1 := by
  have := dist_flip x c h; split_ifs at this <;> omega

theorem dS_flip_le {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) (x : Fin n → ZMod 2) (h : Fin n) :
    dS S (x + ind {h}) ≤ dS S x + 1 := by
  obtain ⟨c, hc, hd⟩ := exists_dS hS x
  exact (dS_le hc).trans (by rw [← hd]; exact dist_flip_le x c h)

theorem dS_le_flip {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) (x : Fin n → ZMod 2) (h : Fin n) :
    dS S x ≤ dS S (x + ind {h}) + 1 := by
  have := dS_flip_le hS (x + ind {h}) h
  rwa [add_ind_self_vec] at this
where
  add_ind_self_vec : ∀ (y : Fin n → ZMod 2) (j : Fin n), y + ind {j} + ind {j} = y :=
    fun y j => add_add_cancel y _

/-! ### Distance to the code, covering radius, half codes -/

/-- `ρ(x) = d(x, C)`. -/
noncomputable def rho (C : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℕ := dS C x

theorem rho_def (C : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : rho C x = dS C x := rfl

theorem zmod2_ne_add_one (a : ZMod 2) : ¬ a = a + 1 := by revert a; decide

/-- The covering radius `R = max_x ρ(x)`. -/
noncomputable def covR (C : Set (Fin n → ZMod 2)) : ℕ := Finset.univ.sup (rho C)

theorem rho_le_covR (C : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : rho C x ≤ covR C :=
  Finset.le_sup (f := rho C) (Finset.mem_univ x)

theorem exists_rho_eq_covR (C : Set (Fin n → ZMod 2)) : ∃ x, rho C x = covR C := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → ZMod 2))
    Finset.univ_nonempty (rho C)
  exact ⟨x, hx.symm⟩

/-- The half code `Cₐ⁽ⁱ⁾`. -/
def half (C : Set (Fin n → ZMod 2)) (i : Fin n) (a : ZMod 2) : Set (Fin n → ZMod 2) :=
  {c | c ∈ C ∧ c i = a}

theorem half_sub (C : Set (Fin n → ZMod 2)) (i : Fin n) (a : ZMod 2) : half C i a ⊆ C :=
  fun _ h => h.1

/-- The norm sum at `x`. -/
noncomputable def nsum (C : Set (Fin n → ZMod 2)) (i : Fin n) (x : Fin n → ZMod 2) : ℕ :=
  dS (half C i 0) x + dS (half C i 1) x

/-- The norm `N⁽ⁱ⁾(C)` (`⊤` when a half code is empty). -/
noncomputable def gNorm (C : Set (Fin n → ZMod 2)) (i : Fin n) : ℕ∞ :=
  ⨆ x : Fin n → ZMod 2, distToSet x (half C i 0) + distToSet x (half C i 1)

/-- Coordinate `i` is nonconstant on `C`. -/
def Nonconst (C : Set (Fin n → ZMod 2)) (i : Fin n) : Prop :=
  (half C i 0).Nonempty ∧ (half C i 1).Nonempty

theorem distToSet_eq_dS {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) (x : Fin n → ZMod 2) :
    distToSet x S = (dS S x : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨c, hc, hd⟩ := exists_dS hS x
    rw [← hd]; exact distToSet_le hc
  · exact le_distToSet_iff.2 fun c hc => by exact_mod_cast dS_le hc

/-- On a nonconstant coordinate the norm is the maximum of the norm sum. -/
theorem gNorm_eq {C : Set (Fin n → ZMod 2)} {i : Fin n} (hi : Nonconst C i)
    {u : Fin n → ZMod 2} (hu : ∀ x, nsum C i x ≤ nsum C i u) : gNorm C i = nsum C i u := by
  unfold gNorm
  simp only [distToSet_eq_dS hi.1, distToSet_eq_dS hi.2]
  apply le_antisymm
  · exact iSup_le fun x => by exact_mod_cast hu x
  · exact le_iSup_of_le u (by unfold nsum; push_cast; rfl)

theorem exists_max_nsum (C : Set (Fin n → ZMod 2)) (i : Fin n) :
    ∃ u, ∀ x, nsum C i x ≤ nsum C i u := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → ZMod 2))
    (nsum C i) Finset.univ_nonempty
  exact ⟨u, fun x => hu x (Finset.mem_univ x)⟩

theorem rho_le_half {C : Set (Fin n → ZMod 2)} {i : Fin n} {a : ZMod 2}
    (ha : (half C i a).Nonempty) (x : Fin n → ZMod 2) : rho C x ≤ dS (half C i a) x :=
  dS_mono ha (half_sub C i a) x

theorem rho_eq_min {C : Set (Fin n → ZMod 2)} {i : Fin n} (hi : Nonconst C i)
    (x : Fin n → ZMod 2) :
    rho C x = min (dS (half C i 0) x) (dS (half C i 1) x) := by
  apply le_antisymm
  · exact le_min (rho_le_half hi.1 x) (rho_le_half hi.2 x)
  · obtain ⟨c, hc, hd⟩ := exists_dS (hi.1.mono (half_sub C i 0)) x
    rcases zmod2_cases (c i) with h | h
    · have h' : c ∈ half C i 0 := ⟨hc, h⟩
      exact (min_le_left _ _).trans ((dS_le h').trans hd.le)
    · have h' : c ∈ half C i 1 := ⟨hc, h⟩
      exact (min_le_right _ _).trans ((dS_le h').trans hd.le)

/-- `2ρ(x) ≤ nsum(x)`. -/
theorem two_rho_le_nsum {C : Set (Fin n → ZMod 2)} {i : Fin n} (hi : Nonconst C i)
    (x : Fin n → ZMod 2) : 2 * rho C x ≤ nsum C i x := by
  have := rho_le_half hi.1 x; have := rho_le_half hi.2 x; unfold nsum; omega

/-! ### Linear codes -/

theorem covR_eq (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    covR (C : Set (Fin n → ZMod 2)) = coveringRadius C := by
  have hne : (C : Set (Fin n → ZMod 2)).Nonempty := ⟨0, C.zero_mem⟩
  symm
  apply coveringRadius_eq_of
  · intro x
    obtain ⟨c, hc, hd⟩ := exists_dS hne x
    exact ⟨c, hc, hd ▸ rho_le_covR _ x⟩
  · obtain ⟨x, hx⟩ := exists_rho_eq_covR (C : Set (Fin n → ZMod 2))
    exact ⟨x, fun c hc => hx ▸ dS_le hc⟩

theorem gNorm_eq_normAt (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    gNorm (C : Set (Fin n → ZMod 2)) i = normAt C i := rfl

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
