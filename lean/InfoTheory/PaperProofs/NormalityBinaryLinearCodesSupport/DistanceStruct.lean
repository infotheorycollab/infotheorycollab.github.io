import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Terminal
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Multiplicity

/-!
# The coset-leader partition behind Theorem 4

Let `C` be a full-support binary linear code with covering radius `R ≥ 3`, every nonzero
codeword of weight `≥ 2R - 2` and no codeword of weight `2R - 1`.  If coordinate `i` is
unacceptable, Lemma 2 gives a terminal word `u` with `ρ(u) = t`; with `v = u + e_i` we show:
`t = R`, and the coset leaders `E` of `v + C` (weight `R - 1`) vanish at `i`, have pairwise
disjoint supports, and cover every coordinate `h ≠ i`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

theorem nonconst_of_fullSupport {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : FullSupport C)
    (i : Fin n) : Nonconst (C : Set (Fin n → ZMod 2)) i := by
  obtain ⟨c, hc, hci⟩ := exists_one hC i
  exact ⟨⟨0, C.zero_mem, rfl⟩, ⟨c, hc, hci⟩⟩

theorem exists_big_nsum {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : FullSupport C)
    {i : Fin n} (hN : ¬ Acceptable C i) :
    ∃ x, 2 * covR (C : Set (Fin n → ZMod 2)) + 2 ≤ nsum (C : Set (Fin n → ZMod 2)) i x := by
  have hN' : ¬ normAt C i ≤ ((2 * coveringRadius C + 1 : ℕ) : ℕ∞) := not_normAt_le_iff.1 hN
  obtain ⟨x, hx⟩ := exists_bad_word hN'
  have hi := nonconst_of_fullSupport hC i
  refine ⟨x, ?_⟩
  obtain ⟨c₀, ⟨hc₀, hc₀i⟩, hd₀⟩ := exists_dS hi.1 x
  obtain ⟨c₁, ⟨hc₁, hc₁i⟩, hd₁⟩ := exists_dS hi.2 x
  have := hx c₀ hc₀ hc₀i c₁ hc₁ hc₁i
  rw [covR_eq]; unfold nsum; omega

theorem weight_add_eq_dist (v c : Fin n → ZMod 2) : weight (v + c) = hammingDistVec v c :=
  (dist_eq_weight v c).symm

theorem vec_add_add_cancel (v a b : Fin n → ZMod 2) : (v + a) + (v + b) = a + b := by
  funext k; simp only [Pi.add_apply]
  generalize v k = p; generalize a k = q; generalize b k = r; revert p q r; decide

theorem vec_add_comm_cancel (v y : Fin n → ZMod 2) : v + (y + v) = y := by
  funext k; simp only [Pi.add_apply]
  generalize v k = p; generalize y k = q; revert p q; decide

/-- The data of the coset-leader partition. -/
structure LeaderData (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) where
  v : Fin n → ZMod 2
  E : Finset (Fin n → ZMod 2)
  mem_coset : ∀ e ∈ E, e + v ∈ C
  weight_eq : ∀ e ∈ E, weight e + 1 = coveringRadius C
  at_i : ∀ e ∈ E, e i = 0
  disj : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ov e e' = 0
  cover : ∀ h, h ≠ i → ∃ e ∈ E, e h ≠ 0
  two_le : 2 ≤ E.card
  far : ∀ e ∈ E, ∀ c ∈ C, c i = 1 → coveringRadius C + 2 ≤ hammingDistVec (ind {i} + e) c
  coset_min : ∀ c ∈ C, coveringRadius C ≤ hammingDistVec (v + ind {i}) c
  coset_leader : ∀ c ∈ C, hammingDistVec (v + ind {i}) c = coveringRadius C → v + c ∈ E
  dist_eq : ∃ c ∈ C, c ≠ 0 ∧ weight c + 2 = 2 * coveringRadius C
  coset_min_v : ∀ c ∈ C, coveringRadius C ≤ weight (v + c) + 1
  leaders_all : ∀ y, y + v ∈ C → weight y + 1 = coveringRadius C → y ∈ E

/-- **The partition lemma.** -/
theorem exists_leaderData (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) (i : Fin n) (hN : ¬ Acceptable C i) :
    Nonempty (LeaderData C i) := by
  classical
  exact (by
    set R := coveringRadius C with hRdef
    have hRc : R = coveringRadius C := rfl
    set S : Set (Fin n → ZMod 2) := (C : Set (Fin n → ZMod 2)) with hSdef
    have hSne : S.Nonempty := ⟨0, C.zero_mem⟩
    have hi := nonconst_of_fullSupport hC i
    have hcov : covR S = R := covR_eq C
    obtain ⟨u, hu, hmax, hI, hfar, hfar2, hρv, hLv, hiii⟩ :=
      terminal_obstruction hSne hi (exists_big_nsum hC hN)
    rw [hcov] at hfar
    set t := rho S u with htdef
    have htR : t ≤ R := hcov ▸ rho_le_covR S u
    set v := u + ind {i} with hvdef
    have hρpos : 1 ≤ t := by omega
    have hn := length_ge_of_unacceptable hC hN
    -- nearest codewords of `v`
    have hrho : ∀ x, rho S x = dS S x := fun _ => rfl
    have hvi : v i = u i + 1 := by simp [hvdef, ind]
    have hLv' : ∀ c ∈ C, hammingDistVec v c = rho S v → c i = v i := by
      intro c hc hd'
      have := hI c hc ((hLv c hc).1 hd')
      rw [hvi]; exact (zmod2_ne_iff (u i) (c i)).1 (Ne.symm this)
    obtain ⟨c₀, hc₀, hd₀'⟩ := exists_dS hSne v
    have hd₀ : hammingDistVec v c₀ = rho S v := hd₀'.trans (hrho v).symm
    -- every `h ≠ i` lies in the support of a leader
    have hcover : ∀ h, h ≠ i → ∃ c ∈ C, hammingDistVec v c + 1 = t ∧ (v + c) h ≠ 0 := by
      intro h hh
      have h1 := hiii h hh
      obtain ⟨c, hc, hdc⟩ := exists_dS hSne (v + ind {h})
      have h2 := rho_le_dist (C := S) (x := v) hc
      have h3 := dist_le_flip v c h
      have hdc' : hammingDistVec (v + ind {h}) c = rho S (v + ind {h}) := hdc
      have hvt : hammingDistVec v c + 1 = t := by
        by_contra hne
        -- `d(v, c) = t`: an odd codeword of weight `≤ 2R - 1`
        have hdvc : hammingDistVec v c = t := by omega
        have hw := weight_add_add_ov (v + c₀) (v + c)
        rw [vec_add_add_cancel, weight_add_eq_dist v c₀, weight_add_eq_dist v c, hdvc] at hw
        have hne0 : c₀ + c ≠ 0 := by
          intro h0
          have : weight (c₀ + c) = 0 := by rw [h0]; exact weight_eq_zero_iff.2 rfl
          omega
        have := hd _ (C.add_mem hc₀ hc) hne0
        have := hno _ (C.add_mem hc₀ hc)
        omega
      refine ⟨c, hc, hvt, ?_⟩
      intro hz
      have hvh : v h = c h := by
        have : v h + c h = 0 := hz
        have := congrArg (· + c h) this
        simpa [add_assoc, zmod2_add_self] using this
      have := dist_flip v c h
      rw [if_pos hvh] at this
      omega
    -- the leader set
    let L : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun c => c ∈ C ∧ hammingDistVec v c + 1 = t
    let E : Finset (Fin n → ZMod 2) := L.image (v + ·)
    have hmemE : ∀ e, e ∈ E ↔ ∃ c ∈ C, hammingDistVec v c + 1 = t ∧ e = v + c := by
      intro e
      simp only [E, L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, ⟨hc, hd'⟩, rfl⟩; exact ⟨c, hc, hd', rfl⟩
      · rintro ⟨c, hc, hd', rfl⟩; exact ⟨c, ⟨hc, hd'⟩, rfl⟩
    have hEwt : ∀ e ∈ E, weight e + 1 = t := by
      intro e he
      obtain ⟨c, _, hd', rfl⟩ := (hmemE e).1 he
      rw [weight_add_eq_dist]; exact hd'
    have hvv : ∀ c : Fin n → ZMod 2, v + c + v = c := by
      intro c; funext k; simp only [Pi.add_apply]
      generalize v k = p; generalize c k = q; revert p q; decide
    -- two distinct leaders force `t = R` and disjointness
    have hpair : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → t = R ∧ ov e e' = 0 := by
      intro e he e' he' hne
      obtain ⟨c, hc, hd', rfl⟩ := (hmemE e).1 he
      obtain ⟨c', hc', hd'', rfl⟩ := (hmemE e').1 he'
      have hw := weight_add_add_ov (v + c) (v + c')
      rw [vec_add_add_cancel, weight_add_eq_dist v c, weight_add_eq_dist v c'] at hw
      have hne0 : c + c' ≠ 0 := by
        intro h0; apply hne
        have : c = c' := by
          funext k; have := congrFun h0 k
          simp only [Pi.add_apply, Pi.zero_apply] at this
          generalize c k = p at this; generalize c' k = q at this; revert p q; decide
        rw [this]
      have := hd _ (C.add_mem hc hc') hne0
      constructor <;> omega
    have hc₀E : v + c₀ ∈ E := (hmemE _).2 ⟨c₀, hc₀, by rw [hd₀]; exact hρv, rfl⟩
    -- a second leader exists
    obtain ⟨h₁, hh₁i, hh₁⟩ : ∃ h, h ≠ i ∧ (v + c₀) h = 0 := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.erase i ⊆ supp (v + c₀) := by
        intro k hk
        rw [mem_supp]; exact hall k (Finset.ne_of_mem_erase hk)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        card_supp] at this
      have := hEwt _ hc₀E
      omega
    obtain ⟨c₂, hc₂, hd₂, hc₂h⟩ := hcover h₁ hh₁i
    have hc₂E : v + c₂ ∈ E := (hmemE _).2 ⟨c₂, hc₂, hd₂, rfl⟩
    have hne₀₂ : v + c₀ ≠ v + c₂ := fun h => hc₂h (by rw [← h]; exact hh₁)
    obtain ⟨htR', -⟩ := hpair _ hc₀E _ hc₂E hne₀₂
    -- leaders vanish at `i`
    have hEi : ∀ e ∈ E, e i = 0 := by
      intro e he
      obtain ⟨c, hc, hd', rfl⟩ := (hmemE e).1 he
      have hcL : hammingDistVec v c = rho S v := by omega
      have := hLv' c hc hcL
      simp [Pi.add_apply, this, zmod2_add_self]
    refine ⟨{
      v := v
      E := E
      mem_coset := fun e he => by
        obtain ⟨c, hc, -, rfl⟩ := (hmemE e).1 he
        rw [hvv c]; exact hc
      weight_eq := fun e he => by have := hEwt e he; omega
      at_i := hEi
      disj := fun e he e' he' hne => (hpair e he e' he' hne).2
      cover := fun h hh => by
        obtain ⟨c, hc, hd', hch⟩ := hcover h hh
        exact ⟨v + c, (hmemE _).2 ⟨c, hc, hd', rfl⟩, hch⟩
      two_le := by
        have : ({v + c₀, v + c₂} : Finset _) ⊆ E := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact hc₀E
          · exact hc₂E
        have h2 := Finset.card_le_card this
        rwa [Finset.card_pair hne₀₂] at h2
      far := fun e he c hc hci => by
        obtain ⟨c', hc', hd', rfl⟩ := (hmemE e).1 he
        have hc'i : c' i = u i + 1 := by
          have hcL : hammingDistVec v c' = rho S v := by omega
          have := hLv' c' hc' hcL
          rw [this]; simp [hvdef, ind]
        have e1 : ind {i} + (v + c') = u + c' := by
          rw [hvdef]; funext k; simp only [Pi.add_apply]
          generalize u k = p; generalize (ind {i} : Fin n → ZMod 2) k = q
          generalize c' k = r; revert p q r; decide
        rw [e1, dist_add_shift u c' c]
        have hmem : c' + c ∈ half S i (u i) := ⟨C.add_mem hc' hc, by
          rw [Pi.add_apply, hc'i, hci, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]⟩
        have := dS_le (x := u) hmem
        omega
      coset_min := fun c hc => by
        have hu' : v + ind {i} = u := add_add_cancel u _
        rw [hu']
        have := rho_le_dist (C := S) (x := u) hc
        omega
      coset_leader := fun c hc hdc => by
        have hu' : v + ind {i} = u := add_add_cancel u _
        rw [hu'] at hdc
        have hcL : hammingDistVec u c = rho S u := by omega
        have := (hLv c hc).2 hcL
        exact (hmemE _).2 ⟨c, hc, by omega, rfl⟩
      dist_eq := by
        refine ⟨c₀ + c₂, C.add_mem hc₀ hc₂, ?_, ?_⟩
        · intro h0; apply hne₀₂
          have : c₀ = c₂ := by
            funext k; have := congrFun h0 k
            simp only [Pi.add_apply, Pi.zero_apply] at this
            generalize c₀ k = p at this; generalize c₂ k = q at this; revert p q; decide
          rw [this]
        · have hw := weight_add_add_ov (v + c₀) (v + c₂)
          rw [vec_add_add_cancel] at hw
          have := (hpair _ hc₀E _ hc₂E hne₀₂).2
          have h1 := hEwt _ hc₀E
          have h2 := hEwt _ hc₂E
          omega
      coset_min_v := fun c hc => by
        rw [weight_add_eq_dist]
        have := rho_le_dist (C := S) (x := v) hc
        omega
      leaders_all := fun y hy hwy => by
        refine (hmemE y).2 ⟨y + v, hy, ?_, ?_⟩
        · rw [← weight_add_eq_dist, vec_add_comm_cancel]; omega
        · rw [vec_add_comm_cancel] }⟩)

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
