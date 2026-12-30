import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Terminal

/-!
# Completely regular codes: basic structure

For a nonempty code `C ⊆ 𝔽₂ⁿ` we use the nearest set `𝓛(x)` (`near`), the outward and inward
neighbour directions of `x` (`up`, `down`), and complete regularity (`IsCR`): the numbers
`|up x|` and `|down x|` depend only on `ρ(x)`.

* `card_near_eq`: in a completely regular code `|𝓛(x)|` depends only on `ρ(x)`
  (double counting `ρ(x)·|𝓛(x)| = Σ_{h ∈ down x} |𝓛(x + e_h)|`);
* `up_nonempty`: every word with `ρ(x) < R` has an outward neighbour;
* `walk_out`: any property preserved by outward steps reaches the outer layer `C_R`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- The nearest codewords `𝓛(x)`. -/
noncomputable def near (C : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    Finset (Fin n → ZMod 2) := by
  classical exact Finset.univ.filter fun c => c ∈ C ∧ hammingDistVec x c = rho C x

/-- Outward directions: `ρ(x + e_h) = ρ(x) + 1`. -/
noncomputable def up (C : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun h => rho C (x + ind {h}) = rho C x + 1

/-- Inward directions: `ρ(x + e_h) = ρ(x) - 1`. -/
noncomputable def down (C : Set (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun h => rho C (x + ind {h}) + 1 = rho C x

/-- `C` is completely regular: its distance partition is equitable, i.e. the numbers
`b_j = |{h : x + e_h ∈ C_{j+1}}|` and `c_j = |{h : x + e_h ∈ C_{j-1}}|` depend only on `j = ρ(x)`. -/
def IsCR (C : Set (Fin n → ZMod 2)) : Prop :=
  C.Nonempty ∧ ∃ bb cc : ℕ → ℕ, ∀ x, (up C x).card = bb (rho C x) ∧ (down C x).card = cc (rho C x)

theorem mem_near {C : Set (Fin n → ZMod 2)} {x c : Fin n → ZMod 2} :
    c ∈ near C x ↔ c ∈ C ∧ hammingDistVec x c = rho C x := by
  classical
  unfold near; simp

theorem mem_up {C : Set (Fin n → ZMod 2)} {x : Fin n → ZMod 2} {h : Fin n} :
    h ∈ up C x ↔ rho C (x + ind {h}) = rho C x + 1 := by unfold up; simp

theorem mem_down {C : Set (Fin n → ZMod 2)} {x : Fin n → ZMod 2} {h : Fin n} :
    h ∈ down C x ↔ rho C (x + ind {h}) + 1 = rho C x := by unfold down; simp

theorem dist_eq_zero_iff' {x c : Fin n → ZMod 2} : hammingDistVec x c = 0 ↔ x = c := by
  rw [dist_eq_weight, weight_eq_zero_iff]
  constructor
  · intro h
    have := add_add_cancel x c
    rw [h, zero_add] at this; exact this.symm
  · rintro rfl; exact vec_add_self x

theorem exists_mismatch {x c : Fin n → ZMod 2} (h : 1 ≤ hammingDistVec x c) :
    ∃ k, x k ≠ c k := by
  by_contra hc; push Not at hc
  have : x = c := funext hc
  rw [dist_eq_zero_iff'.2 this] at h
  omega

section
variable {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty)
include hC

theorem near_nonempty (x : Fin n → ZMod 2) : (near C x).Nonempty := by
  obtain ⟨c, hc, hd⟩ := exists_dS hC x
  exact ⟨c, mem_near.2 ⟨hc, hd⟩⟩

theorem flip_same {x c : Fin n → ZMod 2} {h : Fin n} (hxc : x h = c h) :
    hammingDistVec (x + ind {h}) c = hammingDistVec x c + 1 := by
  have := dist_flip x c h; rw [if_pos hxc] at this; omega

theorem flip_diff {x c : Fin n → ZMod 2} {h : Fin n} (hxc : x h ≠ c h) :
    hammingDistVec (x + ind {h}) c + 1 = hammingDistVec x c := by
  have := dist_flip x c h; rw [if_neg hxc] at this; omega

/-- Flipping a mismatch of a nearest codeword moves one layer inward and keeps it nearest. -/
theorem mismatch_down {x c : Fin n → ZMod 2} (hc : c ∈ near C x) {h : Fin n} (hxc : x h ≠ c h) :
    rho C (x + ind {h}) + 1 = rho C x ∧ c ∈ near C (x + ind {h}) := by
  obtain ⟨hcC, hd⟩ := mem_near.1 hc
  have e := flip_diff hC hxc
  have h1 : rho C (x + ind {h}) ≤ hammingDistVec (x + ind {h}) c := rho_le_dist hcC
  have h2 := rho_le_flip hC x h
  refine ⟨by omega, mem_near.2 ⟨hcC, by omega⟩⟩

theorem near_down {x : Fin n → ZMod 2} {h : Fin n} (hh : h ∈ down C x) :
    near C (x + ind {h}) = (near C x).filter fun c => x h ≠ c h := by
  have hh' := mem_down.1 hh
  ext c
  rw [Finset.mem_filter]
  constructor
  · intro hc
    obtain ⟨hcC, hd⟩ := mem_near.1 hc
    have h1 := dist_le_flip x c h
    have h2 : rho C x ≤ hammingDistVec x c := rho_le_dist hcC
    by_cases hxc : x h = c h
    · have := flip_same hC hxc; omega
    · exact ⟨mem_near.2 ⟨hcC, by omega⟩, hxc⟩
  · rintro ⟨hc, hxc⟩
    exact (mismatch_down hC hc hxc).2

/-- An outward step keeps every nearest codeword, and agrees with all of them at `h`. -/
theorem near_up {x : Fin n → ZMod 2} {h : Fin n} (hh : h ∈ up C x) {c : Fin n → ZMod 2}
    (hc : c ∈ near C x) : c ∈ near C (x + ind {h}) ∧ x h = c h := by
  have hh' := mem_up.1 hh
  obtain ⟨hcC, hd⟩ := mem_near.1 hc
  have h1 := dist_flip_le x c h
  have h2 : rho C (x + ind {h}) ≤ hammingDistVec (x + ind {h}) c := rho_le_dist hcC
  by_cases hxc : x h = c h
  · exact ⟨mem_near.2 ⟨hcC, by omega⟩, hxc⟩
  · have := flip_diff hC hxc; omega

theorem rho_eq_zero_iff {x : Fin n → ZMod 2} : rho C x = 0 ↔ x ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, hd⟩ := exists_dS hC x
    rw [← rho_def, h, dist_eq_zero_iff'] at hd
    exact hd ▸ hc
  · intro hx
    have := rho_le_dist (C := C) (x := x) hx
    rw [dist_eq_zero_iff'.2 rfl] at this
    omega

theorem near_of_mem {x : Fin n → ZMod 2} (hx : x ∈ C) : near C x = {x} := by
  ext c
  rw [mem_near, Finset.mem_singleton, (rho_eq_zero_iff hC).2 hx, dist_eq_zero_iff']
  constructor
  · rintro ⟨-, rfl⟩; rfl
  · rintro rfl; exact ⟨hx, rfl⟩

/-- Double counting: `ρ(x)·|𝓛(x)| = Σ_{h ∈ down x} |𝓛(x + e_h)|`. -/
theorem double_count (x : Fin n → ZMod 2) :
    rho C x * (near C x).card = ∑ h ∈ down C x, (near C (x + ind {h})).card := by
  rw [Finset.sum_congr rfl fun h hh => by rw [near_down hC hh]]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mul_one, ← Finset.card_filter]
  have : (down C x).filter (fun h => x h ≠ c h) = Finset.univ.filter (fun h => x h ≠ c h) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · intro hxc; exact ⟨mem_down.2 (mismatch_down hC hc hxc).1, hxc⟩
  rw [this]
  exact (mem_near.1 hc).2.symm

/-- In a completely regular code `|𝓛(x)|` depends only on `ρ(x)`. -/
theorem card_near_eq (hCR : IsCR C) :
    ∀ j x y, rho C x = j → rho C y = j → (near C x).card = (near C y).card := by
  obtain ⟨-, bb, cc, hbc⟩ := hCR
  intro j
  induction j with
  | zero =>
    intro x y hx hy
    rw [near_of_mem hC ((rho_eq_zero_iff hC).1 hx), near_of_mem hC ((rho_eq_zero_iff hC).1 hy),
      Finset.card_singleton, Finset.card_singleton]
  | succ j ih =>
    intro x y hx hy
    have ex := double_count hC x
    have ey := double_count hC y
    rw [hx] at ex; rw [hy] at ey
    have hd : (down C x).card = (down C y).card := by rw [(hbc x).2, (hbc y).2, hx, hy]
    by_cases hne : (down C x).Nonempty
    · obtain ⟨h0, hh0⟩ := hne
      have hz : rho C (x + ind {h0}) = j := by have := mem_down.1 hh0; omega
      have sx : ∑ h ∈ down C x, (near C (x + ind {h})).card =
          (down C x).card * (near C (x + ind {h0})).card :=
        Finset.sum_const_nat fun h hh => ih _ _ (by have := mem_down.1 hh; omega) hz
      have sy : ∑ h ∈ down C y, (near C (y + ind {h})).card =
          (down C y).card * (near C (x + ind {h0})).card :=
        Finset.sum_const_nat fun h hh => ih _ _ (by have := mem_down.1 hh; omega) hz
      rw [sx] at ex; rw [sy, ← hd] at ey
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) (ex.trans ey.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hne' : down C y = ∅ := by
        rw [← Finset.card_eq_zero, ← hd, hne, Finset.card_empty]
      rw [hne, Finset.sum_empty] at ex
      rw [hne', Finset.sum_empty] at ey
      have h1 := (mul_eq_zero.1 ex).resolve_left (Nat.succ_ne_zero j)
      have h2 := (mul_eq_zero.1 ey).resolve_left (Nat.succ_ne_zero j)
      rw [h1, h2]

/-- Every layer `C_j`, `j ≤ R`, is nonempty. -/
theorem exists_layer : ∀ k, k ≤ covR C → ∃ y, rho C y = covR C - k := by
  intro k
  induction k with
  | zero => intro _; obtain ⟨y, hy⟩ := exists_rho_eq_covR C; exact ⟨y, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨y, hy⟩ := ih (by omega)
    obtain ⟨c, hc⟩ := near_nonempty hC y
    obtain ⟨h, hh⟩ := exists_mismatch (x := y) (c := c) (by rw [(mem_near.1 hc).2]; omega)
    exact ⟨y + ind {h}, by have := (mismatch_down hC hc hh).1; omega⟩

/-- `b_j ≥ 1` for `j < R`: every word strictly inside has an outward neighbour. -/
theorem up_nonempty (hCR : IsCR C) {x : Fin n → ZMod 2} (hx : rho C x < covR C) :
    (up C x).Nonempty := by
  obtain ⟨-, bb, cc, hbc⟩ := hCR
  obtain ⟨y, hy⟩ := exists_layer hC (covR C - (rho C x + 1)) (by omega)
  have hy' : rho C y = rho C x + 1 := by omega
  obtain ⟨c, hc⟩ := near_nonempty hC y
  obtain ⟨h, hh⟩ := exists_mismatch (x := y) (c := c) (by rw [(mem_near.1 hc).2]; omega)
  have h1 := (mismatch_down hC hc hh).1
  have hup : h ∈ up C (y + ind {h}) := by
    rw [mem_up, add_add_cancel]; omega
  have : 1 ≤ (up C x).card := by
    rw [(hbc x).1, ← show rho C (y + ind {h}) = rho C x by omega, ← (hbc _).1]
    exact Finset.card_pos.2 ⟨h, hup⟩
  exact Finset.card_pos.1 (by omega)

/-- A property preserved by outward steps reaches the outer layer. -/
theorem walk_out (hCR : IsCR C) (P : (Fin n → ZMod 2) → Prop)
    (hP : ∀ x h, P x → h ∈ up C x → P (x + ind {h})) :
    ∀ x, P x → ∃ u, rho C u = covR C ∧ P u := by
  have key : ∀ m x, covR C - rho C x ≤ m → P x → ∃ u, rho C u = covR C ∧ P u := by
    intro m
    induction m with
    | zero =>
      intro x hm hx
      exact ⟨x, le_antisymm (rho_le_covR C x) (by omega), hx⟩
    | succ m ih =>
      intro x hm hx
      by_cases hR : rho C x = covR C
      · exact ⟨x, hR, hx⟩
      · have hlt : rho C x < covR C := lt_of_le_of_ne (rho_le_covR C x) hR
        obtain ⟨h, hh⟩ := up_nonempty hC hCR hlt
        exact ih _ (by have := mem_up.1 hh; omega) (hP x h hx hh)
  exact fun x hx => key _ x le_rfl hx

/-- Terminal words lie in the outer layer. -/
theorem terminal_outer (hCR : IsCR C) {u : Fin n → ZMod 2} (hu : IsTerminal C u) :
    rho C u = covR C := by
  by_contra h
  obtain ⟨k, hk⟩ := up_nonempty hC hCR (lt_of_le_of_ne (rho_le_covR C u) h)
  have := hu k; have := mem_up.1 hk; omega

end

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
