import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.General

/-!
# Lemma 2: the terminal-edge obstruction (arbitrary binary codes)

`u` is *terminal* if `ρ(u + e_h) ≤ ρ(u)` for every `h`.  For a nonempty code `C ⊆ 𝔽₂ⁿ` and a
coordinate `i` that is nonconstant on `C`:

* (a) the norm `N⁽ⁱ⁾` is attained at a terminal word;
* (b) if `N⁽ⁱ⁾ ≥ 2R + 2`, some terminal maximizer `u`, with `t = ρ(u)` and `v = u + e_i`, has
  (i) `c_i ≠ u_i` for every nearest codeword `c` of `u`, and `d(u, C_{u_i}) ≥ 2R + 2 - t ≥ t + 2`;
  (ii) `ρ(v) = t - 1` and `v` has the same nearest codewords as `u`;
  (iii) `ρ(v + e_h) ≤ t - 1` for every `h ≠ i`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- `u` is terminal: it has no outward neighbour. -/
def IsTerminal (C : Set (Fin n → ZMod 2)) (u : Fin n → ZMod 2) : Prop :=
  ∀ h, rho C (u + ind {h}) ≤ rho C u

theorem rho_flip_le {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) (x : Fin n → ZMod 2) (h : Fin n) :
    rho C (x + ind {h}) ≤ rho C x + 1 := dS_flip_le hC x h

theorem rho_le_flip {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) (x : Fin n → ZMod 2) (h : Fin n) :
    rho C x ≤ rho C (x + ind {h}) + 1 := dS_le_flip hC x h

theorem rho_le_dist {C : Set (Fin n → ZMod 2)} {x c : Fin n → ZMod 2} (hc : c ∈ C) :
    rho C x ≤ hammingDistVec x c := dS_le hc

theorem zmod2_ne_iff (a b : ZMod 2) : a ≠ b ↔ b = a + 1 := by revert a b; decide

/-- Flipping coordinate `i` changes `d(·, Cₐ⁽ⁱ⁾)` by exactly one. -/
theorem dS_half_flip {C : Set (Fin n → ZMod 2)} {i : Fin n} {a : ZMod 2}
    (ha : (half C i a).Nonempty) (x : Fin n → ZMod 2) :
    dS (half C i a) (x + ind {i}) + (if x i = a then 0 else 2) = dS (half C i a) x + 1 := by
  have key : ∀ c ∈ half C i a, hammingDistVec (x + ind {i}) c + (if x i = a then 0 else 2) =
      hammingDistVec x c + 1 := by
    intro c hc
    have := dist_flip x c i
    rwa [hc.2] at this
  obtain ⟨c, hc, hd⟩ := exists_dS ha x
  obtain ⟨c', hc', hd'⟩ := exists_dS ha (x + ind {i})
  have h1 := key c hc
  have h2 := key c' hc'
  have h3 : dS (half C i a) (x + ind {i}) ≤ hammingDistVec (x + ind {i}) c := dS_le hc
  have h4 : dS (half C i a) x ≤ hammingDistVec x c' := dS_le hc'
  split_ifs at h1 h2 ⊢ <;> omega

theorem nsum_eq_self (C : Set (Fin n → ZMod 2)) (i : Fin n) (x : Fin n → ZMod 2) :
    nsum C i x = dS (half C i (x i)) x + dS (half C i (x i + 1)) x := by
  unfold nsum
  rcases zmod2_cases (x i) with h | h <;> rw [h]
  · rfl
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]

theorem nsum_flip {C : Set (Fin n → ZMod 2)} {i : Fin n} (hi : Nonconst C i) (x : Fin n → ZMod 2) :
    nsum C i (x + ind {i}) = nsum C i x := by
  have h0 := dS_half_flip hi.1 x
  have h1 := dS_half_flip hi.2 x
  unfold nsum
  rcases zmod2_cases (x i) with h | h <;> simp only [h] at h0 h1 <;>
    simp at h0 h1 <;> omega

/-- The half containing a nearest codeword realizes `ρ`. -/
theorem dS_half_of_nearest {C : Set (Fin n → ZMod 2)} {i : Fin n} {x c : Fin n → ZMod 2}
    (hc : c ∈ C) (hd : hammingDistVec x c = rho C x) : dS (half C i (c i)) x = rho C x := by
  have h' : c ∈ half C i (c i) := ⟨hc, rfl⟩
  exact le_antisymm (hd ▸ dS_le h') (dS_mono ⟨c, h'⟩ (half_sub C i _) x)

/-- **The outward walk.** -/
theorem walk {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) {i : Fin n} (hi : Nonconst C i) :
    ∀ m : ℕ, ∀ x c : Fin n → ZMod 2, covR C - rho C x ≤ m → (∀ y, nsum C i y ≤ nsum C i x) →
      c ∈ C → hammingDistVec x c = rho C x → x i ≠ c i →
      ∃ u, IsTerminal C u ∧ (∀ y, nsum C i y ≤ nsum C i u) ∧
        hammingDistVec u c = rho C u ∧ u i ≠ c i := by
  intro m
  induction m with
  | zero =>
    intro x c hm hmax _ hd hxi
    refine ⟨x, fun h => ?_, hmax, hd, hxi⟩
    have := rho_le_covR C (x + ind {h})
    omega
  | succ m ih =>
    intro x c hm hmax hc hd hxi
    by_cases hterm : IsTerminal C x
    · exact ⟨x, hterm, hmax, hd, hxi⟩
    unfold IsTerminal at hterm
    push Not at hterm
    obtain ⟨h, hh⟩ := hterm
    have hup := rho_flip_le hC x h
    have hρ : rho C (x + ind {h}) = rho C x + 1 := by omega
    have hdc : hammingDistVec (x + ind {h}) c = rho C (x + ind {h}) := by
      have := dist_flip_le x c h
      have := rho_le_dist (x := x + ind {h}) hc
      omega
    have hhi : h ≠ i := by
      rintro rfl
      have := dist_flip x c h
      rw [if_neg hxi] at this
      omega
    have hxi' : (x + ind {h}) i = x i := by simp [ind, Ne.symm hhi]
    -- the norm sum does not decrease
    have hns : nsum C i x ≤ nsum C i (x + ind {h}) := by
      have hne1 : (half C i (c i + 1)).Nonempty := by
        rcases zmod2_cases (c i) with h' | h' <;> rw [h']
        · exact hi.2
        · exact hi.1
      have e1 := dS_half_of_nearest (i := i) hc hd
      have e2 : rho C (x + ind {h}) ≤ dS (half C i (c i)) (x + ind {h}) :=
        rho_le_half ⟨c, hc, rfl⟩ _
      have e3 := dS_le_flip hne1 x h
      have : nsum C i x = dS (half C i (c i)) x + dS (half C i (c i + 1)) x := by
        have := nsum_eq_self C i c
        unfold nsum
        rcases zmod2_cases (c i) with h' | h' <;> rw [h']
        · rfl
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      have : nsum C i (x + ind {h}) = dS (half C i (c i)) (x + ind {h}) +
          dS (half C i (c i + 1)) (x + ind {h}) := by
        unfold nsum
        rcases zmod2_cases (c i) with h' | h' <;> rw [h']
        · rfl
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      omega
    have hmax' : ∀ y, nsum C i y ≤ nsum C i (x + ind {h}) := fun y => (hmax y).trans hns
    have := rho_le_covR C (x + ind {h})
    exact ih (x + ind {h}) c (by omega) hmax' hc hdc (by rw [hxi']; exact hxi)

/-- A norm maximizer exists at which a nearest codeword disagrees with the word at `i`, once
    `N⁽ⁱ⁾ ≥ 2R + 1` (or the maximizer already has `ρ = R`). -/
theorem exists_terminal_max {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) {i : Fin n}
    (hi : Nonconst C i) :
    ∃ u, IsTerminal C u ∧ ∀ y, nsum C i y ≤ nsum C i u := by
  obtain ⟨x₀, hx₀⟩ := exists_max_nsum C i
  obtain ⟨uR, huR⟩ := exists_rho_eq_covR C
  have hterm_of : ∀ u, rho C u = covR C → IsTerminal C u := fun u hu h => by
    have := rho_le_covR C (u + ind {h}); omega
  by_cases hsmall : nsum C i x₀ ≤ 2 * covR C
  · refine ⟨uR, hterm_of uR huR, fun y => (hx₀ y).trans (hsmall.trans ?_)⟩
    have := two_rho_le_nsum hi uR; omega
  push Not at hsmall
  by_cases hR : rho C x₀ = covR C
  · exact ⟨x₀, hterm_of x₀ hR, hx₀⟩
  obtain ⟨c, hc, hd⟩ := exists_dS hC x₀
  have hρR := rho_le_covR C x₀
  by_cases hxi : x₀ i ≠ c i
  · obtain ⟨u, hu, hmax, -⟩ := walk hC hi (covR C) x₀ c (by omega) hx₀ hc hd hxi
    exact ⟨u, hu, hmax⟩
  push Not at hxi
  -- flip coordinate `i` first
  set x₁ := x₀ + ind {i}
  have hns := nsum_flip hi x₀
  have hd1 : hammingDistVec x₁ c = rho C x₀ + 1 := by
    have := dist_flip x₀ c i; rw [if_pos hxi] at this; rw [rho_def]; show hammingDistVec (x₀ + ind {i}) c = _; omega
  have hhalf := dS_half_of_nearest (i := i) hc hd
  have hother : (half C i (c i + 1)).Nonempty := by
    rcases zmod2_cases (c i) with h' | h' <;> rw [h']
    · exact hi.2
    · exact hi.1
  have hns0 : nsum C i x₀ = dS (half C i (c i)) x₀ + dS (half C i (c i + 1)) x₀ := by
    have := nsum_eq_self C i x₀; rwa [hxi] at this
  have hf1 := dS_half_flip hother x₀
  rw [if_neg (by rw [hxi]; exact zmod2_ne_add_one _)] at hf1
  have hρ1 : rho C x₁ = rho C x₀ + 1 := by
    rw [rho_eq_min hi]
    have hc_half : c ∈ half C i (c i) := ⟨hc, rfl⟩
    have hf0 := dS_half_flip ⟨c, hc_half⟩ x₀
    rw [if_pos hxi] at hf0
    have hmin : min (dS (half C i (c i)) (x₀ + ind {i})) (dS (half C i (c i + 1)) (x₀ + ind {i}))
        = rho C x₀ + 1 := by
      rw [min_eq_left (by omega)]; omega
    rcases zmod2_cases (c i) with h' | h' <;> rw [h'] at hmin
    · rw [zero_add] at hmin; exact hmin
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hmin; rw [min_comm]; exact hmin
  have hmax1 : ∀ y, nsum C i y ≤ nsum C i x₁ := fun y => hns ▸ hx₀ y
  have hxi1 : x₁ i ≠ c i := by
    simp only [x₁, Pi.add_apply, ind, Finset.mem_singleton, if_true, hxi]
    generalize c i = a; revert a; decide
  obtain ⟨u, hu, hmax, -⟩ := walk hC hi (covR C) x₁ c (by omega) hmax1 hc (by omega) hxi1
  exact ⟨u, hu, hmax⟩

/-- **Lemma 2(a).**  The norm `N⁽ⁱ⁾` is attained at a terminal word. -/
theorem terminal_attains {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) {i : Fin n}
    (hi : Nonconst C i) : ∃ u, IsTerminal C u ∧ gNorm C i = nsum C i u := by
  obtain ⟨u, hu, hmax⟩ := exists_terminal_max hC hi
  exact ⟨u, hu, gNorm_eq hi hmax⟩

/-- **Lemma 2(b).** -/
theorem terminal_obstruction {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) {i : Fin n}
    (hi : Nonconst C i) (hN : ∃ x, 2 * covR C + 2 ≤ nsum C i x) :
    ∃ u, IsTerminal C u ∧ (∀ y, nsum C i y ≤ nsum C i u) ∧
      (∀ c ∈ C, hammingDistVec u c = rho C u → c i ≠ u i) ∧
      2 * covR C + 2 ≤ dS (half C i (u i)) u + rho C u ∧
      rho C u + 2 ≤ dS (half C i (u i)) u ∧
      rho C (u + ind {i}) + 1 = rho C u ∧
      (∀ c ∈ C, hammingDistVec (u + ind {i}) c = rho C (u + ind {i}) ↔
        hammingDistVec u c = rho C u) ∧
      (∀ h, h ≠ i → rho C (u + ind {i} + ind {h}) + 1 ≤ rho C u) := by
  obtain ⟨x₀, hx₀⟩ := exists_max_nsum C i
  obtain ⟨xb, hxb⟩ := hN
  have hbig : 2 * covR C + 2 ≤ nsum C i x₀ := hxb.trans (hx₀ xb)
  have hterm_of : ∀ u, rho C u = covR C → IsTerminal C u := fun u hu h => by
    have := rho_le_covR C (u + ind {h}); omega
  have hhalf_ne : ∀ a : ZMod 2, (half C i a).Nonempty := by
    intro a; rcases zmod2_cases a with rfl | rfl
    · exact hi.1
    · exact hi.2
  -- a terminal maximizer `u` with a nearest codeword `c`, `u_i ≠ c_i`
  obtain ⟨u, hu, hmax, c, hc, hdc, huc⟩ : ∃ u, IsTerminal C u ∧
      (∀ y, nsum C i y ≤ nsum C i u) ∧ ∃ c ∈ C, hammingDistVec u c = rho C u ∧ u i ≠ c i := by
    obtain ⟨c, hc, hd⟩ := exists_dS hC x₀
    have hρR := rho_le_covR C x₀
    have hns0 : nsum C i x₀ = dS (half C i (c i)) x₀ + dS (half C i (c i + 1)) x₀ := by
      unfold nsum
      rcases zmod2_cases (c i) with h' | h' <;> rw [h']
      · rfl
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
    have hhalf := dS_half_of_nearest (i := i) hc hd
    by_cases hxi : x₀ i ≠ c i
    · by_cases hR : rho C x₀ = covR C
      · exact ⟨x₀, hterm_of x₀ hR, hx₀, c, hc, hd, hxi⟩
      obtain ⟨u, hu, hmax, hdu, hui⟩ := walk hC hi (covR C) x₀ c (by omega) hx₀ hc hd hxi
      exact ⟨u, hu, hmax, c, hc, hdu, hui⟩
    push Not at hxi
    have hf1 := dS_half_flip (hhalf_ne (c i + 1)) x₀
    rw [if_neg (by rw [hxi]; exact zmod2_ne_add_one _)] at hf1
    have hf0 := dS_half_flip (hhalf_ne (c i)) x₀
    rw [if_pos hxi] at hf0
    by_cases hR : rho C x₀ = covR C
    · -- impossible: `x₀ + e_i` would be farther than `R`
      exfalso
      have hρ1 : rho C (x₀ + ind {i}) = min (dS (half C i (c i)) (x₀ + ind {i}))
          (dS (half C i (c i + 1)) (x₀ + ind {i})) := by
        rw [rho_eq_min hi]
        rcases zmod2_cases (c i) with h' | h' <;> rw [h']
        · rfl
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, min_comm]
      have := rho_le_covR C (x₀ + ind {i})
      have : covR C + 1 ≤ rho C (x₀ + ind {i}) := by
        rw [hρ1]; refine le_min (by omega) (by omega)
      omega
    set x₁ := x₀ + ind {i}
    have hns := nsum_flip hi x₀
    have hd1 : hammingDistVec x₁ c = rho C x₀ + 1 := by
      have := dist_flip x₀ c i; rw [if_pos hxi] at this; rw [rho_def]; show hammingDistVec (x₀ + ind {i}) c = _; omega
    have hρ1 : rho C x₁ = rho C x₀ + 1 := by
      rw [rho_eq_min hi]
      have hmin : min (dS (half C i (c i)) x₁) (dS (half C i (c i + 1)) x₁) = rho C x₀ + 1 := by
        rw [min_eq_left (by omega)]; omega
      rcases zmod2_cases (c i) with h' | h' <;> rw [h'] at hmin
      · rw [zero_add] at hmin; exact hmin
      · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hmin; rw [min_comm]; exact hmin
    have hmax1 : ∀ y, nsum C i y ≤ nsum C i x₁ := fun y => hns ▸ hx₀ y
    have hxi1 : x₁ i ≠ c i := by
      simp only [x₁, Pi.add_apply, ind, Finset.mem_singleton, if_true, hxi]
      generalize c i = a; revert a; decide
    obtain ⟨u, hu, hmax, hdu, hui⟩ :=
      walk hC hi (covR C) x₁ c (by omega) hmax1 hc (by omega) hxi1
    exact ⟨u, hu, hmax, c, hc, hdu, hui⟩
  have hbigu : 2 * covR C + 2 ≤ nsum C i u := hbig.trans (hmax x₀)
  have hρu := rho_le_covR C u
  have hci : c i = u i + 1 := (zmod2_ne_iff _ _).1 huc
  have hnsu := nsum_eq_self C i u
  have hhalf1 : dS (half C i (u i + 1)) u = rho C u := by
    rw [← hci]; exact dS_half_of_nearest hc hdc
  -- (i)
  have hI : ∀ c' ∈ C, hammingDistVec u c' = rho C u → c' i ≠ u i := by
    intro c' hc' hd' hc'i
    have := dS_half_of_nearest (i := i) hc' hd'
    rw [hc'i] at this
    omega
  have hfar : 2 * covR C + 2 ≤ dS (half C i (u i)) u + rho C u := by omega
  refine ⟨u, hu, hmax, hI, hfar, by omega, ?_⟩
  -- (ii)
  have hρpos : 1 ≤ rho C u := by
    by_contra h0
    have : hammingDistVec u c = 0 := by omega
    rw [hammingDistVec_eq_hammingDist, hammingDist_eq_zero] at this
    exact huc (this ▸ rfl)
  have hdist_v : ∀ c' ∈ C, c' i ≠ u i → hammingDistVec (u + ind {i}) c' + 1 =
      hammingDistVec u c' := by
    intro c' _ hne
    have := dist_flip u c' i; rw [if_neg (Ne.symm hne)] at this; omega
  have hρv : rho C (u + ind {i}) + 1 = rho C u := by
    have h1 := rho_le_flip hC u i
    have h2 := hdist_v c hc (Ne.symm huc)
    have h3 := rho_le_dist (x := u + ind {i}) hc
    omega
  refine ⟨hρv, ?_, ?_⟩
  · intro c' hc'
    constructor
    · intro hd'
      by_cases hc'i : c' i = u i
      · exfalso
        have := dist_flip u c' i; rw [if_pos hc'i.symm] at this
        have := rho_le_dist (x := u) hc'
        omega
      · have := hdist_v c' hc' hc'i; omega
    · intro hd'
      have := hdist_v c' hc' (hI c' hc' hd'); omega
  -- (iii)
  · intro h hh
    by_contra hlt
    push Not at hlt
    set w := u + ind {h}
    have hw : rho C w ≤ rho C u := hu h
    obtain ⟨cs, hcs, hds⟩ := exists_dS hC w
    have hwi : w i = u i := by simp [w, ind, Ne.symm hh]
    have hswap : u + ind {i} + ind {h} = w + ind {i} := by simp only [w]; abel
    by_cases hcsi : cs i = u i
    · -- `cs` lies in the far half
      have h1 : dS (half C i (u i)) u ≤ hammingDistVec u cs := dS_le ⟨hcs, hcsi⟩
      have h2 : hammingDistVec u cs ≤ hammingDistVec w cs + 1 := by
        have := dist_le_flip u cs h; simpa [w] using this
      have : rho C u + 2 ≤ dS (half C i (u i)) u := by omega
      simp only [rho_def] at *; omega
    · have h1 := dist_flip w cs i
      rw [if_neg (by rw [hwi]; exact Ne.symm hcsi)] at h1
      have h2 : rho C (u + ind {i} + ind {h}) ≤ hammingDistVec (w + ind {i}) cs := by
        rw [hswap]; exact rho_le_dist hcs
      simp only [rho_def] at *; omega

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
