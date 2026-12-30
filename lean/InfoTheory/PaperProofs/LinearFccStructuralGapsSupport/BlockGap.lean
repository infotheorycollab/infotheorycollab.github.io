module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Quotient

/-! Direct sums and distinct-column obstruction in rank four. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k s : ℕ}

theorem no_four_separation (hq : Fintype.card K = 2) (hn : ShortNR K)
    (h₅ : ¬ LinearAt K 12 5 5) (h₇ : packingNumber K 7 2 = 8)
    {F : V K k →ₗ[K] V K 4} (hk : 4 < k) (hν : (points F).card = k)
    (ho : red (identity K k) 2 .unrestricted = linearLength K k 5 - k) :
    red F 2 .unrestricted = red F 2 .linear := by
  by_cases hu : k ≤ 8
  · have h := red_le (hn k hk hu)
    have hl : linearLength K k 5 ≤ k+7 := by omega
    exact False.elim (h₅ (linear_shorter (r := 7) (by decide) hk (linear_pad hl)))
  obtain ⟨h₁,h₂,_⟩ := four_exact hq h₇ (F := F) (by omega)
  exact h₁.trans h₂.symm

def prefixSix (s : ℕ) : V K (6+s) →ₗ[K] V K 6 where
  toFun x i := x (Fin.castAdd s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blockA (A : V K 6 →ₗ[K] V K 4) (s : ℕ) : V K (6+s) →ₗ[K] V K (4+s) :=
  join (A.comp (prefixSix s))
    (LinearMap.pi fun j => LinearMap.proj (Fin.natAdd 6 j))

omit [Fintype K] [DecidableEq K] in
theorem block_surj {A : V K 6 →ₗ[K] V K 4} (ha : QuotientA A) :
    Function.Surjective (blockA A s) := by
  intro z
  obtain ⟨x,hx⟩ := ha.1 (fun i => z (Fin.castAdd s i))
  refine ⟨Fin.addCases (motive := fun _ => K) x (fun j => z (Fin.natAdd 4 j)),?_⟩
  funext i
  cases i using Fin.addCases <;> simp [blockA,prefixSix,join,hx]

omit [Fintype K] in
theorem block_distinct {A : V K 6 →ₗ[K] V K 4} (ha : QuotientA A) :
    Distinct (blockA A s) := by
  apply distinct_kernel
  intro x hx hn
  let y : V K 6 := fun i => x (Fin.castAdd s i)
  have hy : A y = 0 := by
    funext i
    simpa [blockA,prefixSix,join,y] using congrFun hx (Fin.castAdd s i)
  have hz (j : Fin s) : x (Fin.natAdd 6 j) = 0 := by
    simpa [blockA,prefixSix,join] using congrFun hx (Fin.natAdd 4 j)
  have he : y ≠ 0 := by
    intro h
    apply hn
    funext i
    cases i using Fin.addCases with
    | left i => exact congrFun h i
    | right j => exact hz j
  have hw := exceptional_weight ((ha.2 y).mp hy) he
  rw [← hammingDist_zero_right,dist_sum] at hw
  rw [← hammingDist_zero_right,dist_sum,Fin.sum_univ_add]
  exact le_trans (show 3 ≤ hammingDist y 0 by rw [dist_sum,hw];decide)
    (by rw [dist_sum];exact Nat.le_add_right _ _)

omit [Fintype K] in
theorem block_restrict {A : V K 6 →ₗ[K] V K 4}
    (m : Mode) (hm : m = .linear ∨ m = .unrestricted) :
    red A 2 m ≤ red (blockA A s) 2 m := by
  let e := join (identity K 6) (0 : V K 6 →ₗ[K] V K s)
  have pull {r : ℕ} (p : V K (6+s) → V K r) (hp : Valid (blockA A s) 2 p) :
      Valid A 2 (p ∘ e) := by
    intro x y h
    have hh : blockA A s (e x) ≠ blockA A s (e y) := by
      intro he
      apply h
      funext i
      simpa [blockA,prefixSix,join,e,identity] using congrFun he (Fin.castAdd s i)
    simpa [e,identity,join_dist] using hp _ _ hh
  apply red_le
  rcases hm with rfl|rfl
  · obtain ⟨p,hp⟩ := attained (blockA A s) 2 .linear
    exact ⟨p.comp e,pull p hp⟩
  obtain ⟨p,hp⟩ := attained (blockA A s) 2 .unrestricted
  exact ⟨p ∘ e,pull p hp⟩

theorem block_gap (hq : Fintype.card K = 2) {A : V K 6 →ₗ[K] V K 4}
    (ha : QuotientA A) (h₇ : NoSeven K) (h₈ : ShortNR K) (h₄ : LinearAt K 11 4 5)
    (hs : s = 1 ∨ s = 2) :
    red (blockA A s) 2 .unrestricted = 7 ∧ red (blockA A s) 2 .linear = 8 := by
  obtain ⟨h₁,h₂,_⟩ := quotient_gap hq ha h₇ h₈ h₄
  have h₃ := block_restrict (A := A) (s := s) .linear (.inl rfl)
  have h₅ := block_restrict (A := A) (s := s) .unrestricted (.inr rfl)
  have h₆ := unrestricted_fcc_bound (F := blockA A s) (h₈ _ (by omega) (by omega))
  have hg : LinearAt K (9+8) 9 5 := zetterberg_upper (m := 4) hq (by decide) (by decide)
  have hu := (linear_class_bound (t := 2) (blockA A s)).trans
    (linear_at_le (linear_shorter (k := 6+s) (by decide) (by omega) hg))
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
