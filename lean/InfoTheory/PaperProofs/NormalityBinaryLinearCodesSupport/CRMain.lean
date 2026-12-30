import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.CRBasic

/-!
# Completely regular codes: the cases `g_R ≥ 2` and `g_R = 1`, `b_{R-1} ≥ 2`

`R = covR C`, `C_R = {u : ρ(u) = R}`.  An *outer edge in direction `i`* is a pair
`{w, w + e_i} ⊆ C_R`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

theorem flip_flip_comm (u : Fin n → ZMod 2) (i h : Fin n) :
    u + ind {i} + ind {h} = u + ind {h} + ind {i} := by abel

theorem flip_apply_ne (x : Fin n → ZMod 2) {i h : Fin n} (hne : h ≠ i) :
    (x + ind {h}) i = x i := by
  simp [ind, Ne.symm hne]

theorem flip_apply_self (x : Fin n → ZMod 2) (i : Fin n) : (x + ind {i}) i = x i + 1 := by
  simp [ind]

variable {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty)
include hC


/-- An outer edge in direction `i` makes `i` nonconstant and gives a norm sum `≥ 2R + 1`. -/
theorem outer_edge {w : Fin n → ZMod 2} {i : Fin n} (hw : rho C w = covR C)
    (hw' : rho C (w + ind {i}) = covR C) :
    Nonconst C i ∧ 2 * covR C + 1 ≤ nsum C i w := by
  obtain ⟨c, hc⟩ := near_nonempty hC w
  obtain ⟨c', hc'⟩ := near_nonempty hC (w + ind {i})
  have hci : c i = w i := by
    by_contra hne
    have := (mismatch_down hC hc (Ne.symm hne)).1; omega
  have hci' : c' i = w i + 1 := by
    refine (zmod2_ne_iff (w i) (c' i)).1 fun h1 => ?_
    have h2 : (w + ind {i}) i ≠ c' i := by
      rw [flip_apply_self, ← h1]; exact fun h => zmod2_ne_add_one _ h.symm
    have := (mismatch_down hC hc' h2).1
    rw [add_add_cancel] at this; omega
  have hne1 : (half C i (w i)).Nonempty := ⟨c, (mem_near.1 hc).1, hci⟩
  have hne2 : (half C i (w i + 1)).Nonempty := ⟨c', (mem_near.1 hc').1, hci'⟩
  have hnc : Nonconst C i := by
    rcases zmod2_cases (w i) with h | h
    · rw [h] at hne1 hne2; exact ⟨hne1, by simpa using hne2⟩
    · rw [h, show (1 : ZMod 2) + 1 = 0 by decide] at hne2; rw [h] at hne1; exact ⟨hne2, hne1⟩
  refine ⟨hnc, ?_⟩
  rw [nsum_eq_self]
  have a1 : covR C ≤ dS (half C i (w i)) w := hw ▸ rho_le_half hne1 w
  have a2 : covR C + 1 ≤ dS (half C i (w i + 1)) w := by
    refine le_dS hne2 fun d hd => ?_
    have hdi : w i ≠ d i := by rw [hd.2]; exact zmod2_ne_add_one _
    have := flip_diff hC hdi
    have := rho_le_dist (C := C) (x := w + ind {i}) hd.1
    omega
  omega

/-- **Claim (case `g_R ≥ 2`).**  At an outer word with at least two nearest codewords, every
coordinate agrees with some nearest codeword. -/
theorem claim_agree (hCR : IsCR C) {u : Fin n → ZMod 2} (hu : rho C u = covR C)
    (hg : 2 ≤ (near C u).card) (i : Fin n) : ∃ c ∈ near C u, c i = u i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c0, hc0⟩ := near_nonempty hC u
  have hi : i ∈ down C u := mem_down.2 (mismatch_down hC hc0 (Ne.symm (hcon c0 hc0))).1
  have hnear : near C (u + ind {i}) = near C u := by
    rw [near_down hC hi]; exact Finset.filter_true_of_mem fun c hc => Ne.symm (hcon c hc)
  -- every nearest codeword differs from `u` wherever `c0` does
  have hall : ∀ c ∈ near C u, ∀ k, u k ≠ c0 k → u k ≠ c k := by
    intro c hc k hk
    have hk' : k ∈ down C u := mem_down.2 (mismatch_down hC hc0 hk).1
    have hcard : ((near C u).filter fun c => u k ≠ c k).card = (near C u).card := by
      rw [← near_down hC hk', ← hnear]
      exact card_near_eq hC hCR _ _ _ rfl (by
        have := mem_down.1 hk'; have := mem_down.1 hi; omega)
    exact Finset.filter_card_eq hcard c hc
  have huniq : ∀ c ∈ near C u, c = c0 := by
    intro c hc
    have hsub : Finset.univ.filter (fun k => u k ≠ c0 k) ⊆
        Finset.univ.filter (fun k => u k ≠ c k) := by
      intro k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hall c hc k
    have hcard : (Finset.univ.filter (fun k => u k ≠ c k)).card ≤
        (Finset.univ.filter (fun k => u k ≠ c0 k)).card := by
      have e1 := (mem_near.1 hc).2; have e2 := (mem_near.1 hc0).2
      unfold hammingDistVec at e1 e2; omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    funext k
    by_cases hk : u k = c0 k
    · have : k ∉ Finset.univ.filter (fun k => u k ≠ c k) := by
        rw [← heq]; simp [hk]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      rw [← this, hk]
    · have h1 := hall c hc k hk
      rcases zmod2_cases (u k) with a | a <;> rcases zmod2_cases (c k) with b | b <;>
        rcases zmod2_cases (c0 k) with d | d <;> simp_all
  have : (near C u).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => (huniq a ha).trans (huniq b hb).symm
  omega

/-- If no codeword takes value `b` at `i`, outward walks never flip `i`. -/
theorem half_nonempty_of_claim (hCR : IsCR C) (i : Fin n) (b : ZMod 2)
    (hcl : ∀ u, rho C u = covR C → ∃ c ∈ near C u, c i = u i) : (half C i b).Nonempty := by
  by_contra hemp
  have hno : ∀ c ∈ C, c i ≠ b := fun c hc hci => hemp ⟨c, hc, hci⟩
  have hP : ∀ x h, x i = b → h ∈ up C x → (x + ind {h}) i = b := by
    intro x h hx hh
    by_cases hhi : h = i
    · subst hhi
      obtain ⟨c, hc⟩ := near_nonempty hC x
      have := (near_up hC hh hc).2
      exact absurd (this ▸ hx) (hno c (mem_near.1 hc).1)
    · rw [flip_apply_ne _ hhi]; exact hx
  obtain ⟨u, hu, hub⟩ := walk_out hC hCR (fun x => x i = b) hP (fun _ => b) rfl
  obtain ⟨c, hc, hci⟩ := hcl u hu
  exact hno c (mem_near.1 hc).1 (hci.trans hub)

theorem exists_big_of_gNorm {i : Fin n} (hi : Nonconst C i) (h : ¬ gNorm C i ≤ 2 * (covR C : ℕ∞) + 1) :
    ∃ x, 2 * covR C + 2 ≤ nsum C i x := by
  obtain ⟨u, hu⟩ := exists_max_nsum C i
  refine ⟨u, ?_⟩
  rw [gNorm_eq hi hu] at h
  have : ¬ nsum C i u ≤ 2 * covR C + 1 := fun h' => h (by exact_mod_cast h')
  omega

/-- **Case `g_R ≥ 2`.**  Every coordinate is nonconstant, and `N⁽ⁱ⁾ = 2R + 1` if there is an
outer edge in direction `i`, `N⁽ⁱ⁾ = 2R` otherwise. -/
theorem case_many (hCR : IsCR C) (hg : ∀ u, rho C u = covR C → 2 ≤ (near C u).card)
    (i : Fin n) :
    Nonconst C i ∧ gNorm C i =
      if ∃ w, rho C w = covR C ∧ rho C (w + ind {i}) = covR C then 2 * covR C + 1
      else 2 * covR C := by
  have hcl : ∀ u, rho C u = covR C → ∃ c ∈ near C u, c i = u i :=
    fun u hu => claim_agree hC hCR hu (hg u hu) i
  have hi : Nonconst C i := ⟨half_nonempty_of_claim hC hCR i 0 hcl,
    half_nonempty_of_claim hC hCR i 1 hcl⟩
  refine ⟨hi, ?_⟩
  have hle : gNorm C i ≤ 2 * (covR C : ℕ∞) + 1 := by
    by_contra h
    obtain ⟨u, hterm, -, hall, -⟩ := terminal_obstruction hC hi (exists_big_of_gNorm hC hi h)
    obtain ⟨c, hc, hci⟩ := hcl u (terminal_outer hC hCR hterm)
    exact hall c (mem_near.1 hc).1 (mem_near.1 hc).2 hci
  obtain ⟨u, hterm, hgu⟩ := terminal_attains hC hi
  have huR := terminal_outer hC hCR hterm
  obtain ⟨c, hc, hci⟩ := hcl u huR
  have hd1 : dS (half C i (u i)) u = covR C := by
    rw [← hci, dS_half_of_nearest (mem_near.1 hc).1 (mem_near.1 hc).2, huR]
  have hge : 2 * covR C ≤ nsum C i u := huR ▸ two_rho_le_nsum hi u
  split_ifs with hedge
  · obtain ⟨w, hw, hw'⟩ := hedge
    have h1 := (outer_edge hC hw hw').2
    apply le_antisymm (by push_cast; exact hle)
    obtain ⟨v, hv⟩ := exists_max_nsum C i
    rw [gNorm_eq hi hv]
    exact_mod_cast h1.trans (hv w)
  · rw [hgu]
    have hnu : nsum C i u ≤ 2 * covR C + 1 := by
      have := hgu ▸ hle; exact_mod_cast this
    by_contra hne
    have h2R1 : nsum C i u = 2 * covR C + 1 := by
      have : nsum C i u ≠ 2 * covR C := fun h => hne (by rw [h])
      omega
    apply hedge
    refine ⟨u, huR, ?_⟩
    rw [nsum_eq_self, hd1] at h2R1
    have hne2 : (half C i (u i + 1)).Nonempty := by
      rcases zmod2_cases (u i) with h | h <;> rw [h]
      · exact hi.2
      · exact hi.1
    have hlow : covR C ≤ rho C (u + ind {i}) := le_dS hC fun d hd => by
      by_cases hdi : u i = d i
      · have := flip_same hC hdi; have := rho_le_dist (C := C) (x := u) hd; omega
      · have hmem : d ∈ half C i (u i + 1) := ⟨hd, ((zmod2_ne_iff _ _).1 hdi)⟩
        have := flip_diff hC hdi; have := dS_le (x := u) hmem; omega
    exact le_antisymm (rho_le_covR C _) hlow

/-! ### Case `g_R = 1` -/

/-- With `g_R = 1` every word has a unique nearest codeword. -/
theorem near_card_one (hCR : IsCR C) (hg : ∀ u, rho C u = covR C → (near C u).card = 1)
    (x : Fin n → ZMod 2) : (near C x).card = 1 := by
  obtain ⟨u, hu, hsub⟩ := walk_out hC hCR (fun y => near C x ⊆ near C y)
    (fun y h hy hh c hc => (near_up hC hh (hy hc)).1) x (subset_refl _)
  have := Finset.card_le_card hsub
  have := (near_nonempty hC x).card_pos
  rw [hg u hu] at *; omega

theorem near_eq_of_card_one {x c c' : Fin n → ZMod 2} (h1 : (near C x).card = 1)
    (hc : c ∈ near C x) (hc' : c' ∈ near C x) : c = c' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  rw [ha, Finset.mem_singleton] at hc hc'
  rw [hc, hc']

/-- With unique nearest codewords, stepping from an outer word towards agreement stays outer. -/
theorem outer_stay (h1 : ∀ x, (near C x).card = 1) {u c : Fin n → ZMod 2}
    (hu : rho C u = covR C) (hc : c ∈ near C u) {h : Fin n} (huh : u h = c h) :
    rho C (u + ind {h}) = covR C := by
  apply le_antisymm (rho_le_covR C _)
  by_contra hlt
  push Not at hlt
  obtain ⟨c', hc'⟩ := near_nonempty hC (u + ind {h})
  have e1 := dist_le_flip u c' h
  have e2 := (mem_near.1 hc').2
  have e3 : rho C u ≤ hammingDistVec u c' := rho_le_dist (mem_near.1 hc').1
  have hc'u : c' ∈ near C u := mem_near.2 ⟨(mem_near.1 hc').1, by omega⟩
  have := near_eq_of_card_one hC (h1 u) hc hc'u
  subst this
  have := flip_same hC huh
  have := (mem_near.1 hc).2
  omega

/-- **Case `g_R = 1`, `b_{R-1} ≥ 2`.**  Every coordinate is nonconstant with
`N⁽ⁱ⁾ = 2R + 1`. -/
theorem case_one_many (hCR : IsCR C) (hg : ∀ u, rho C u = covR C → (near C u).card = 1)
    (hb : ∀ v, rho C v + 1 = covR C → 2 ≤ (up C v).card) (i : Fin n) :
    Nonconst C i ∧ gNorm C i = 2 * covR C + 1 := by
  have h1 := near_card_one hC hCR hg
  -- an outer edge in direction `i`
  have hedge : ∃ w, rho C w = covR C ∧ rho C (w + ind {i}) = covR C := by
    obtain ⟨u, hu⟩ := exists_rho_eq_covR C
    obtain ⟨c, hc⟩ := near_nonempty hC u
    by_cases hui : u i = c i
    · exact ⟨u, hu, outer_stay hC h1 hu hc hui⟩
    · obtain ⟨hv, hcv⟩ := mismatch_down hC hc hui
      obtain ⟨h, hh, hhi⟩ : ∃ h ∈ up C (u + ind {i}), h ≠ i := by
        by_contra hcon; push Not at hcon
        have hsub : up C (u + ind {i}) ⊆ {i} := fun h hh => Finset.mem_singleton.2 (hcon h hh)
        have := Finset.card_le_card hsub
        have := hb (u + ind {i}) (by omega)
        rw [Finset.card_singleton] at *; omega
      have hvh := mem_up.1 hh
      have huh : u h = c h := by
        by_contra hne
        have hne' : (u + ind {i}) h ≠ c h := by rw [flip_apply_ne _ (Ne.symm hhi)]; exact hne
        have := (mismatch_down hC hcv hne').1; omega
      have hw := outer_stay hC h1 hu hc huh
      obtain ⟨c', hc'⟩ := near_nonempty hC (u + ind {h})
      have hwi : (u + ind {h}) i = c' i := by
        by_contra hne
        have := (mismatch_down hC hc' hne).1
        rw [← flip_flip_comm] at this; omega
      exact ⟨u + ind {h}, hw, outer_stay hC h1 hw hc' hwi⟩
  obtain ⟨w, hw, hw'⟩ := hedge
  obtain ⟨hi, hsum⟩ := outer_edge hC hw hw'
  refine ⟨hi, ?_⟩
  have hle : gNorm C i ≤ 2 * (covR C : ℕ∞) + 1 := by
    by_contra h
    obtain ⟨u, hterm, -, -, -, -, hv, -, hiii⟩ :=
      terminal_obstruction hC hi (exists_big_of_gNorm hC hi h)
    have huR := terminal_outer hC hCR hterm
    have hsub : up C (u + ind {i}) ⊆ {i} := by
      intro h hh
      rw [Finset.mem_singleton]
      by_contra hhi
      have := hiii h hhi
      have := mem_up.1 hh
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    have := hb (u + ind {i}) (by omega)
    omega
  apply le_antisymm (by push_cast; exact hle)
  obtain ⟨v, hv⟩ := exists_max_nsum C i
  rw [gNorm_eq hi hv]
  exact_mod_cast hsum.trans (hv w)

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
