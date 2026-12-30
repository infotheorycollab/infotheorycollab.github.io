import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.General
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Multiplicity

/-!
# Proposition 1(a): coordinate doubling

`Dᵢ(C) = {(c, cᵢ) : c ∈ C} ⊆ 𝔽₂ⁿ⁺¹`, twin coordinate `j = n + 1` (`Fin.last n`).
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

variable {n : ℕ}

/-- The doubling map `c ↦ (c, cᵢ)`. -/
def dbl (i : Fin n) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun x := Fin.snoc x (x i)
  map_add' x y := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
  map_smul' a x := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp

/-- The doubled code `Dᵢ(C)`. -/
def doubled (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) := C.map (dbl i)

theorem dbl_castSucc (i : Fin n) (x : Fin n → ZMod 2) (k : Fin n) :
    dbl i x (Fin.castSucc k) = x k := by simp [dbl]

theorem dbl_last (i : Fin n) (x : Fin n → ZMod 2) : dbl i x (Fin.last n) = x i := by simp [dbl]

theorem dist_split_last (X Y : Fin (n + 1) → ZMod 2) :
    hammingDistVec X Y = hammingDistVec (Fin.init X) (Fin.init Y) +
      (if X (Fin.last n) = Y (Fin.last n) then 0 else 1) := by
  unfold hammingDistVec
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.init, ne_eq, ite_not]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all

theorem dist_dbl (i : Fin n) (X : Fin (n + 1) → ZMod 2) (c : Fin n → ZMod 2) :
    hammingDistVec X (dbl i c) = hammingDistVec (Fin.init X) c +
      (if X (Fin.last n) = c i then 0 else 1) := by
  rw [dist_split_last, dbl_last]
  congr 2
  funext k; exact dbl_castSucc i c k

variable (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)

theorem mem_half_doubled {k : Fin (n + 1)} (hk : k = Fin.castSucc i ∨ k = Fin.last n)
    (a : ZMod 2) (Y : Fin (n + 1) → ZMod 2) :
    Y ∈ half (doubled C i : Set (Fin (n + 1) → ZMod 2)) k a ↔
      ∃ c ∈ half (C : Set (Fin n → ZMod 2)) i a, dbl i c = Y := by
  constructor
  · rintro ⟨hY, hYa⟩
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hY
    refine ⟨c, ⟨hc, ?_⟩, rfl⟩
    rcases hk with rfl | rfl
    · rwa [dbl_castSucc] at hYa
    · rwa [dbl_last] at hYa
  · rintro ⟨c, ⟨hc, hca⟩, rfl⟩
    refine ⟨Submodule.mem_map_of_mem hc, ?_⟩
    rcases hk with rfl | rfl
    · rw [dbl_castSucc]; exact hca
    · rw [dbl_last]; exact hca

/-- Half-code distances in `Dᵢ(C)`. -/
theorem dS_half_doubled {k : Fin (n + 1)} (hk : k = Fin.castSucc i ∨ k = Fin.last n)
    {a : ZMod 2} (ha : (half (C : Set (Fin n → ZMod 2)) i a).Nonempty)
    (X : Fin (n + 1) → ZMod 2) :
    dS (half (doubled C i : Set (Fin (n + 1) → ZMod 2)) k a) X =
      dS (half (C : Set (Fin n → ZMod 2)) i a) (Fin.init X) +
        (if X (Fin.last n) = a then 0 else 1) := by
  have hD : (half (doubled C i : Set (Fin (n + 1) → ZMod 2)) k a).Nonempty := by
    obtain ⟨c, hc⟩ := ha
    exact ⟨dbl i c, (mem_half_doubled C i hk a _).2 ⟨c, hc, rfl⟩⟩
  apply le_antisymm
  · obtain ⟨c, hc, hd⟩ := exists_dS ha (Fin.init X)
    have hY := (mem_half_doubled C i hk a (dbl i c)).2 ⟨c, hc, rfl⟩
    refine (dS_le hY).trans ?_
    rw [dist_dbl, hd, hc.2]
  · obtain ⟨Y, hY, hd⟩ := exists_dS hD X
    obtain ⟨c, hc, rfl⟩ := (mem_half_doubled C i hk a Y).1 hY
    rw [← hd, dist_dbl, hc.2]
    exact Nat.add_le_add_right (dS_le hc) _

theorem ite_sum (b : ZMod 2) : (if b = 0 then 0 else 1) + (if b = 1 then 0 else 1) = 1 := by
  revert b; decide

theorem nsum_doubled {k : Fin (n + 1)} (hk : k = Fin.castSucc i ∨ k = Fin.last n)
    (hi : Nonconst (C : Set (Fin n → ZMod 2)) i) (X : Fin (n + 1) → ZMod 2) :
    nsum (doubled C i : Set (Fin (n + 1) → ZMod 2)) k X =
      nsum (C : Set (Fin n → ZMod 2)) i (Fin.init X) + 1 := by
  unfold nsum
  rw [dS_half_doubled C i hk hi.1, dS_half_doubled C i hk hi.2]
  have := ite_sum (X (Fin.last n))
  omega

theorem nonconst_doubled {k : Fin (n + 1)} (hk : k = Fin.castSucc i ∨ k = Fin.last n)
    (hi : Nonconst (C : Set (Fin n → ZMod 2)) i) :
    Nonconst (doubled C i : Set (Fin (n + 1) → ZMod 2)) k := by
  obtain ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩ := hi
  exact ⟨⟨_, (mem_half_doubled C i hk 0 _).2 ⟨c₀, hc₀, rfl⟩⟩,
    ⟨_, (mem_half_doubled C i hk 1 _).2 ⟨c₁, hc₁, rfl⟩⟩⟩

/-- **Proposition 1(a), norms.**  `N⁽ⁱ⁾(Dᵢ(C)) = N⁽ʲ⁾(Dᵢ(C)) = N⁽ⁱ⁾(C) + 1`. -/
theorem normAt_doubled (hC : FullSupport C) {k : Fin (n + 1)}
    (hk : k = Fin.castSucc i ∨ k = Fin.last n) :
    normAt (doubled C i) k = normAt C i + 1 := by
  have hi : Nonconst (C : Set (Fin n → ZMod 2)) i := by
    obtain ⟨c, hc, hci⟩ := exists_one hC i
    exact ⟨⟨0, C.zero_mem, rfl⟩, ⟨c, hc, hci⟩⟩
  obtain ⟨u, hu⟩ := exists_max_nsum (C : Set (Fin n → ZMod 2)) i
  have hD := nonconst_doubled C i hk hi
  have hU : ∀ X, nsum (doubled C i : Set (Fin (n + 1) → ZMod 2)) k X ≤
      nsum (doubled C i : Set (Fin (n + 1) → ZMod 2)) k (Fin.snoc u 0) := by
    intro X
    rw [nsum_doubled C i hk hi, nsum_doubled C i hk hi, Fin.init_snoc]
    exact Nat.add_le_add_right (hu _) _
  rw [← gNorm_eq_normAt, ← gNorm_eq_normAt, gNorm_eq hD hU, gNorm_eq hi hu,
    nsum_doubled C i hk hi, Fin.init_snoc]
  push_cast; rfl

theorem rho_doubled_ge (X : Fin (n + 1) → ZMod 2) :
    rho (C : Set (Fin n → ZMod 2)) (Fin.init X) ≤
      rho (doubled C i : Set (Fin (n + 1) → ZMod 2)) X := by
  obtain ⟨Y, hY, hd⟩ := exists_dS (⟨0, (doubled C i).zero_mem⟩ :
    (doubled C i : Set (Fin (n + 1) → ZMod 2)).Nonempty) X
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hY
  rw [rho_def, rho_def, ← hd, dist_dbl]
  exact le_add_right (dS_le hc)

theorem rho_doubled_le (X : Fin (n + 1) → ZMod 2) :
    rho (doubled C i : Set (Fin (n + 1) → ZMod 2)) X ≤
      rho (C : Set (Fin n → ZMod 2)) (Fin.init X) + 1 := by
  obtain ⟨c, hc, hd⟩ := exists_dS (⟨0, C.zero_mem⟩ : (C : Set (Fin n → ZMod 2)).Nonempty)
    (Fin.init X)
  have hY : dbl i c ∈ (doubled C i : Set (Fin (n + 1) → ZMod 2)) := Submodule.mem_map_of_mem hc
  rw [rho_def, rho_def, ← hd]
  refine (dS_le hY).trans ?_
  rw [dist_dbl]
  split_ifs <;> omega

/-- **Proposition 1(a), covering radius.**
`R(C) ≤ R(Dᵢ(C)) ≤ min(R(C) + 1, ⌈N⁽ⁱ⁾(C)/2⌉)`. -/
theorem coveringRadius_doubled (hC : FullSupport C) (N : ℕ) (hN : normAt C i = N) :
    coveringRadius C ≤ coveringRadius (doubled C i) ∧
      coveringRadius (doubled C i) ≤ coveringRadius C + 1 ∧
      2 * coveringRadius (doubled C i) ≤ N + 1 := by
  have hi : Nonconst (C : Set (Fin n → ZMod 2)) i := by
    obtain ⟨c, hc, hci⟩ := exists_one hC i
    exact ⟨⟨0, C.zero_mem, rfl⟩, ⟨c, hc, hci⟩⟩
  rw [← covR_eq, ← covR_eq]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_rho_eq_covR (C : Set (Fin n → ZMod 2))
    have := rho_doubled_ge C i (Fin.snoc x 0)
    rw [Fin.init_snoc, hx] at this
    exact this.trans (rho_le_covR _ _)
  · obtain ⟨X, hX⟩ := exists_rho_eq_covR (doubled C i : Set (Fin (n + 1) → ZMod 2))
    rw [← hX]
    exact (rho_doubled_le C i X).trans (Nat.add_le_add_right (rho_le_covR _ _) _)
  · obtain ⟨X, hX⟩ := exists_rho_eq_covR (doubled C i : Set (Fin (n + 1) → ZMod 2))
    rw [← hX]
    have hD := nonconst_doubled C i (Or.inl rfl) hi
    have h1 := two_rho_le_nsum hD X
    rw [nsum_doubled C i (Or.inl rfl) hi] at h1
    obtain ⟨u, hu⟩ := exists_max_nsum (C : Set (Fin n → ZMod 2)) i
    have h2 := hu (Fin.init X)
    have h3 : (nsum (C : Set (Fin n → ZMod 2)) i u : ℕ∞) = N := by
      rw [← gNorm_eq hi hu, gNorm_eq_normAt, hN]
    have h4 : nsum (C : Set (Fin n → ZMod 2)) i u = N := by exact_mod_cast h3
    omega

/-- **Proposition 1(a), acceptability of the twins.** -/
theorem acceptable_doubled_iff (hC : FullSupport C) (N : ℕ) (hN : normAt C i = N)
    {k : Fin (n + 1)} (hk : k = Fin.castSucc i ∨ k = Fin.last n) :
    Acceptable (doubled C i) k ↔ N ≤ 2 * coveringRadius (doubled C i) := by
  unfold Acceptable
  rw [normAt_doubled C i hC hk, hN]
  constructor
  · intro h
    have : ((N + 1 : ℕ) : ℕ∞) ≤ ((2 * coveringRadius (doubled C i) + 1 : ℕ) : ℕ∞) := by
      push_cast; exact h
    have := ENat.natCast_le_natCast.1 this
    omega
  · intro h
    have : N + 1 ≤ 2 * coveringRadius (doubled C i) + 1 := by omega
    have := (ENat.natCast_le_natCast.2 this)
    push_cast at this
    exact this

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
