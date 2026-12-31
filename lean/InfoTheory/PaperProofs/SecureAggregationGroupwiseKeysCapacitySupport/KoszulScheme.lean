import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulPlucker
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exterior-Power Basis, Lemma 3 (`lem:r1-rank`), and Lemma 4 (`lem:koszul`)

Uses `wedgeFin : (Fin k → Fin N → F) → ExtPow F N k` (zero casts!) to prove:
- `wedgeFin_span_eq_top`: exterior power of a spanning family spans `ExtPow F N k`.
- **Lemma 3** (`lem:r1-rank` / `lem_r1_rank`): Full Round-1 Privacy Rank.
- **Lemma 4** (`lem:koszul` / `lem_koszul`): Koszul Cancellation Identity.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section WedgeFin

variable {F : Type} [Field F]

/-- Cast-free `k`-fold wedge product `v 0 ∧ v 1 ∧ ⋯ ∧ v (k - 1) ∈ ExtPow F N k`. -/
def wedgeFin {N : ℕ} : ∀ {k : ℕ}, (Fin k → Fin N → F) → ExtPow F N k
  | 0, _ => fun _ => 1
  | _ + 1, v => wedgeVec (v 0) (wedgeFin (fun j => v j.succ))

/-- Standard basis vector `e_s : Fin N → F`. -/
def stdVec {N : ℕ} (s : Fin N) : Fin N → F := Pi.single s 1

lemma wedgeVec_stdVec {N k : ℕ} (s : Fin N) (α : ExtPow F N k) :
    wedgeVec (stdVec (F := F) s) α = wedgeBasis s α := by
  funext J
  dsimp [wedgeVec, stdVec]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Wedging a strictly increasing family of standard basis vectors yields `Pi.single`. -/
lemma wedgeFin_stdVec_strictMono {N : ℕ} :
    ∀ {k : ℕ} (f : Fin k → Fin N), StrictMono f →
      ∀ (J : {I : Finset (Fin N) // I.card = k}),
        wedgeFin (fun r => stdVec (F := F) (f r)) J =
          if J.1 = Finset.univ.image f then 1 else 0
  | 0, f, _, J => by
    have hJ : J.1 = ∅ := Finset.card_eq_zero.mp J.2
    simp [wedgeFin, hJ]
  | k + 1, f, hf, J => by
    dsimp [wedgeFin]
    rw [wedgeVec_stdVec]
    dsimp [wedgeBasis]
    have hf0_not : f 0 ∉ Finset.univ.image (fun j : Fin k => f j.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j h; exact ne_of_lt (hf (Fin.succ_pos j)) h.symm
    have himg : Finset.univ.image f = insert (f 0) (Finset.univ.image (fun j : Fin k => f j.succ)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨r, rfl⟩; refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) r
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    by_cases h0 : f 0 ∈ J.1
    · simp only [h0, ↓reduceDIte]
      have hih := wedgeFin_stdVec_strictMono (fun j : Fin k => f j.succ)
        (fun a b hab => hf (Fin.succ_lt_succ_iff.mpr hab))
        ⟨J.1.erase (f 0), by rw [Finset.card_erase_of_mem h0, J.2]; simp⟩
      rw [hih]
      by_cases hEq : J.1 = Finset.univ.image f
      · have hEr : J.1.erase (f 0) = Finset.univ.image (fun j : Fin k => f j.succ) := by
          rw [hEq, himg, Finset.erase_insert hf0_not]
        have hsgn : extSgn (F := F) (f 0) (J.1.erase (f 0)) = 1 := by
          unfold extSgn
          have hfilt : (J.1.erase (f 0)).filter (fun x => x < f 0) = ∅ := by
            rw [hEr, Finset.filter_eq_empty_iff]
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            exact not_lt.mpr (le_of_lt (hf (Fin.succ_pos j)))
          rw [hfilt]; simp
        rw [if_pos hEr, hsgn, mul_one, if_pos hEq]
      · have hEr : J.1.erase (f 0) ≠ Finset.univ.image (fun j : Fin k => f j.succ) := by
          intro h; apply hEq; rw [← Finset.insert_erase h0, h, himg]
        rw [if_neg hEr, mul_zero, if_neg hEq]
    · simp only [h0, ↓reduceDIte]
      have hne : J.1 ≠ Finset.univ.image f := by
        intro h; exact h0 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0))
      simp [hne]

/-- `wedgeVec u (wedgeFin v) = 0` whenever `u = v r` for some `r`. -/
lemma wedgeVec_wedgeFin_eq_zero_of_mem {N : ℕ} :
    ∀ {k : ℕ} (v : Fin k → Fin N → F) (r : Fin k),
      wedgeVec (v r) (wedgeFin v) = 0
  | 0, _, r => Fin.elim0 r
  | _ + 1, v, r => by
    refine Fin.cases ?_ ?_ r
    · exact wedgeVec_wedgeVec_self (v 0) (wedgeFin (fun j => v j.succ))
    · intro j
      dsimp [wedgeFin]
      rw [wedgeVec_anticomm (v j.succ) (v 0), wedgeVec_wedgeFin_eq_zero_of_mem (fun j' => v j'.succ) j,
          wedgeVec_zero_right, neg_zero]

/-- `wedgeVec u (wedgeFin v) = 0` whenever `u ∈ span (range v)`. -/
lemma wedgeVec_mem_span_wedgeFin_eq_zero {N k : ℕ} (v : Fin k → Fin N → F) {u : Fin N → F}
    (hu : u ∈ Submodule.span F (Set.range v)) :
    wedgeVec u (wedgeFin v) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨r, rfl⟩; exact wedgeVec_wedgeFin_eq_zero_of_mem v r
  · exact wedgeVec_zero_left (wedgeFin v)
  · intro x y _ _ hx hy; rw [wedgeVec_add_left, hx, hy, add_zero]
  · intro a x _ hx; rw [wedgeVec_smul_left, hx, smul_zero]

/-- `wedgeFin v = 0` if `v i = v j` for some `i ≠ j`. -/
lemma wedgeFin_eq_zero_of_eq {N : ℕ} :
    ∀ {k : ℕ} (v : Fin k → Fin N → F) {i j : Fin k}, i ≠ j → v i = v j → wedgeFin v = 0
  | 0, _, i, _, _, _ => Fin.elim0 i
  | _ + 1, v, i, j, hij, heq => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        dsimp [wedgeFin]; rw [heq]
        exact wedgeVec_wedgeFin_eq_zero_of_mem (fun r => v r.succ) j'
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        dsimp [wedgeFin]; rw [← heq]
        exact wedgeVec_wedgeFin_eq_zero_of_mem (fun r => v r.succ) i'
      | succ j' =>
        dsimp [wedgeFin]
        rw [wedgeFin_eq_zero_of_eq (fun r => v r.succ) (fun h => hij (congrArg Fin.succ h)) heq,
            wedgeVec_zero_right]

/-- Multilinearity of `wedgeFin` in coordinate `r`: updating `v r` by `u₁ + u₂`. -/
lemma wedgeFin_update_add {N : ℕ} :
    ∀ {k : ℕ} (v : Fin k → Fin N → F) (r : Fin k) (u₁ u₂ : Fin N → F),
      wedgeFin (Function.update v r (u₁ + u₂)) =
        wedgeFin (Function.update v r u₁) + wedgeFin (Function.update v r u₂)
  | 0, _, r, _, _ => Fin.elim0 r
  | _ + 1, v, r, u₁, u₂ => by
    refine Fin.cases ?_ ?_ r
    · dsimp [wedgeFin]
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      exact wedgeVec_add_left u₁ u₂ _
    · intro j
      dsimp [wedgeFin]
      have h0 : Function.update v j.succ (u₁ + u₂) 0 = v 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have h1 : Function.update v j.succ u₁ 0 = v 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have h2 : Function.update v j.succ u₂ 0 = v 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have hs : ∀ w, (fun i => Function.update v j.succ w i.succ) = Function.update (fun i => v i.succ) j w := by
        intro w; funext i
        by_cases h : i = j
        · subst h; simp
        · simp [Function.update_of_ne h, Function.update_of_ne (fun heq => h (Fin.succ_injective _ heq))]
      rw [h0, h1, h2, hs, hs, hs, wedgeFin_update_add, wedgeVec_add_right]

/-- Multilinearity of `wedgeFin` in coordinate `r`: scaling `v r` by `c`. -/
lemma wedgeFin_update_smul {N : ℕ} :
    ∀ {k : ℕ} (v : Fin k → Fin N → F) (r : Fin k) (c : F) (u : Fin N → F),
      wedgeFin (Function.update v r (c • u)) = c • wedgeFin (Function.update v r u)
  | 0, _, r, _, _ => Fin.elim0 r
  | _ + 1, v, r, c, u => by
    refine Fin.cases ?_ ?_ r
    · dsimp [wedgeFin]
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      exact wedgeVec_smul_left c u _
    · intro j
      dsimp [wedgeFin]
      have h0 : Function.update v j.succ (c • u) 0 = v 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have h1 : Function.update v j.succ u 0 = v 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have hs : ∀ w, (fun i => Function.update v j.succ w i.succ) = Function.update (fun i => v i.succ) j w := by
        intro w; funext i
        by_cases h : i = j
        · subst h; simp
        · simp [Function.update_of_ne h, Function.update_of_ne (fun heq => h (Fin.succ_injective _ heq))]
      rw [h0, h1, hs, hs, wedgeFin_update_smul, wedgeVec_smul_right]

/-- `wedgeFin` with a zero vector in coordinate `r` is zero. -/
lemma wedgeFin_update_zero {N k : ℕ} (v : Fin k → Fin N → F) (r : Fin k) :
    wedgeFin (Function.update v r (0 : Fin N → F)) = 0 := by
  have := wedgeFin_update_smul v r (0 : F) (0 : Fin N → F)
  simpa using this

/-- Swapping two indices in `wedgeFin` negates the result. -/
lemma wedgeFin_comp_swap {N : ℕ} :
    ∀ {k : ℕ} (v : Fin k → Fin N → F) {i j : Fin k}, i ≠ j →
      wedgeFin (v ∘ Equiv.swap i j) = - wedgeFin v
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, v, i, j, hij => by
    -- By symmetry, reduce to `i = 0` or both `succ`
    have hswap0 : ∀ (v : Fin (k + 1) → Fin N → F) (m : Fin k),
        wedgeFin (v ∘ Equiv.swap 0 m.succ) = - wedgeFin v := by
      cases k with
      | zero => intro _ m; exact Fin.elim0 m
      | succ k' =>
        intro v m
        induction m using Fin.inductionOn with
        | zero =>
          dsimp [wedgeFin]
          have h1 : (v ∘ Equiv.swap (0 : Fin (k' + 2)) 1) 0 = v 1 := by simp
          have h2 : (v ∘ Equiv.swap (0 : Fin (k' + 2)) 1) 1 = v 0 := by simp
          have htail : (fun r : Fin k' => (v ∘ Equiv.swap (0 : Fin (k' + 2)) 1) r.succ.succ) =
              (fun r : Fin k' => v r.succ.succ) := by
            funext r; dsimp [Function.comp]
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by intro h; exact Fin.succ_ne_zero r (Fin.succ_injective _ h))]
          change wedgeVec ((v ∘ Equiv.swap 0 1) 0) (wedgeVec ((v ∘ Equiv.swap 0 1) 1)
            (wedgeFin (fun r : Fin k' => (v ∘ Equiv.swap 0 1) r.succ.succ))) =
            - wedgeVec (v 0) (wedgeVec (v 1) (wedgeFin (fun r : Fin k' => v r.succ.succ)))
          rw [h1, h2, htail]
          exact wedgeVec_anticomm (v 1) (v 0) _
        | succ m' _ =>
          have h01 : (0 : Fin (k' + 2)) ≠ 1 := fun h => absurd (congrArg Fin.val h) (by simp)
          have h0m : (0 : Fin (k' + 2)) ≠ m'.succ.succ := (Fin.succ_ne_zero _).symm
          have h1m : (1 : Fin (k' + 2)) ≠ m'.succ.succ := fun h => Fin.succ_ne_zero m' (Fin.succ_injective _ h.symm)
          have hconj : Equiv.swap (0 : Fin (k' + 2)) m'.succ.succ =
              (Equiv.swap (1 : Fin (k' + 2)) m'.succ.succ).trans
                ((Equiv.swap 0 1).trans (Equiv.swap 1 m'.succ.succ)) := by
            ext x
            by_cases h0 : x = 0
            · subst h0
              simp [Equiv.swap_apply_of_ne_of_ne h01 h0m]
            · by_cases h1 : x = 1
              · subst h1
                simp only [Equiv.swap_apply_of_ne_of_ne h01.symm h1m, Equiv.trans_apply,
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h0m.symm h1m.symm,
                  Equiv.swap_apply_right]
              · by_cases hm : x = m'.succ.succ
                · subst hm
                  simp only [Equiv.swap_apply_right, Equiv.trans_apply, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne h01 h0m]
                · simp [Equiv.swap_apply_of_ne_of_ne h0 hm, Equiv.swap_apply_of_ne_of_ne h1 hm,
                        Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hstep1 : ∀ w : Fin (k' + 2) → Fin N → F,
              wedgeFin (w ∘ Equiv.swap (1 : Fin (k' + 2)) m'.succ.succ) = - wedgeFin w := by
            intro w
            dsimp [wedgeFin]
            have hw0 : (w ∘ Equiv.swap (1 : Fin (k' + 2)) m'.succ.succ) 0 = w 0 := by
              dsimp [Function.comp]
              rw [Equiv.swap_apply_of_ne_of_ne h01 h0m]
            have hwt : (fun r : Fin (k' + 1) => (w ∘ Equiv.swap (1 : Fin (k' + 2)) m'.succ.succ) r.succ) =
                (fun r : Fin (k' + 1) => w r.succ) ∘ Equiv.swap 0 m'.succ := by
              funext r; dsimp [Function.comp]
              by_cases hr0 : r = 0
              · subst hr0; simp
              · by_cases hrm : r = m'.succ
                · subst hrm; simp
                · have h1 : r.succ ≠ 1 := fun h => hr0 (Fin.succ_injective _ h)
                  have h2 : r.succ ≠ m'.succ.succ := fun h => hrm (Fin.succ_injective _ h)
                  simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hr0 hrm]
            change wedgeVec ((w ∘ Equiv.swap 1 m'.succ.succ) 0)
              (wedgeFin (fun r => (w ∘ Equiv.swap 1 m'.succ.succ) r.succ)) =
              - wedgeVec (w 0) (wedgeFin (fun r => w r.succ))
            rw [hw0, hwt, wedgeFin_comp_swap (fun r => w r.succ) (Fin.succ_ne_zero m').symm]
            have := wedgeVec_smul_right (-1 : F) (w 0) (wedgeFin (fun r => w r.succ))
            simpa using this
          have hstep01 : ∀ w : Fin (k' + 2) → Fin N → F,
              wedgeFin (w ∘ Equiv.swap (0 : Fin (k' + 2)) 1) = - wedgeFin w := by
            intro w
            dsimp [wedgeFin]
            have h1 : (w ∘ Equiv.swap (0 : Fin (k' + 2)) 1) 0 = w 1 := by simp
            have h2 : (w ∘ Equiv.swap (0 : Fin (k' + 2)) 1) 1 = w 0 := by simp
            have htail : (fun r : Fin k' => (w ∘ Equiv.swap (0 : Fin (k' + 2)) 1) r.succ.succ) =
                (fun r : Fin k' => w r.succ.succ) := by
              funext r; dsimp [Function.comp]
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by intro h; exact Fin.succ_ne_zero r (Fin.succ_injective _ h))]
            change wedgeVec ((w ∘ Equiv.swap 0 1) 0) (wedgeVec ((w ∘ Equiv.swap 0 1) 1)
              (wedgeFin (fun r : Fin k' => (w ∘ Equiv.swap 0 1) r.succ.succ))) =
              - wedgeVec (w 0) (wedgeVec (w 1) (wedgeFin (fun r : Fin k' => w r.succ.succ)))
            rw [h1, h2, htail]
            exact wedgeVec_anticomm (w 1) (w 0) _
          have hcomp : v ∘ Equiv.swap (0 : Fin (k' + 2)) m'.succ.succ =
              ((v ∘ Equiv.swap 1 m'.succ.succ) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 m'.succ.succ := by
            funext x; dsimp [Function.comp]; rw [hconj]; rfl
          rw [hcomp, hstep1, hstep01, hstep1, neg_neg]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' => exact hswap0 v j'
    | succ i' =>
      induction j using Fin.cases with
      | zero => rw [Equiv.swap_comm]; exact hswap0 v i'
      | succ j' =>
        have hv0 : (v ∘ Equiv.swap i'.succ j'.succ) 0 = v 0 := by
          dsimp [Function.comp]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
        have hvt : (fun r : Fin k => (v ∘ Equiv.swap i'.succ j'.succ) r.succ) =
            (fun r : Fin k => v r.succ) ∘ Equiv.swap i' j' := by
          funext r; dsimp [Function.comp]
          by_cases hri : r = i'
          · subst hri; simp
          · by_cases hrj : r = j'
            · subst hrj; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hri (Fin.succ_injective _ h))
                  (fun h => hrj (Fin.succ_injective _ h)),
                  Equiv.swap_apply_of_ne_of_ne hri hrj]
        change wedgeVec ((v ∘ Equiv.swap i'.succ j'.succ) 0)
          (wedgeFin (fun r => (v ∘ Equiv.swap i'.succ j'.succ) r.succ)) =
          - wedgeVec (v 0) (wedgeFin (fun r => v r.succ))
        rw [hv0, hvt, wedgeFin_comp_swap (fun r => v r.succ) (fun h => hij (congrArg Fin.succ h))]
        have := wedgeVec_smul_right (-1 : F) (v 0) (wedgeFin (fun r => v r.succ))
        simpa using this

/-- Permuting the arguments of `wedgeFin` multiplies by `Equiv.Perm.sign σ` (in particular, a nonzero scalar `±1`). -/
lemma wedgeFin_comp_perm {N k : ℕ} (v : Fin k → Fin N → F) (σ : Equiv.Perm (Fin k)) :
    wedgeFin (v ∘ σ) = (Equiv.Perm.sign σ : F) • wedgeFin v := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hcomp : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih (v ∘ Equiv.swap x y), wedgeFin_comp_swap v hxy, map_mul, Equiv.Perm.sign_swap hxy]
    ext J; simp [Pi.smul_apply, smul_eq_mul]

/-- Canonical ordered wedge of a `k`-subset `I` of vectors `{z_0, ..., z_{N-1}}`. -/
def wedgeSubset {N k : ℕ} (z : Fin N → Fin N → F) (I : {I : Finset (Fin N) // I.card = k}) :
    ExtPow F N k :=
  wedgeFin (fun r : Fin k => z (I.1.orderEmbOfFin I.2 r))

/-- Any `wedgeFin (z ∘ f)` is either `0` (if `f` is not injective) or `± wedgeSubset z ⟨image f, _⟩`. -/
lemma wedgeFin_comp_eq_smul_wedgeSubset {N k : ℕ} (z : Fin N → Fin N → F) (f : Fin k → Fin N) :
    (¬ Function.Injective f → wedgeFin (z ∘ f) = 0) ∧
    (∀ hf : Function.Injective f,
      ∃ s : F, s ≠ 0 ∧
        wedgeFin (z ∘ f) = s • wedgeSubset z ⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]⟩) := by
  constructor
  · intro hnot
    unfold Function.Injective at hnot
    push_neg at hnot
    rcases hnot with ⟨i, j, heq, hij⟩
    exact wedgeFin_eq_zero_of_eq (z ∘ f) hij (congrArg z heq)
  · intro hf
    let I : Finset (Fin N) := Finset.univ.image f
    have hI : I.card = k := by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    let emb := I.orderEmbOfFin hI
    -- `f` and `emb` are bijections `Fin k → I`, so `f = emb ∘ σ` for a unique `σ : Perm (Fin k)`
    let e1 : Fin k ≃ ↥I := Equiv.ofBijective (fun r => ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
      ⟨fun a b h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩⟩
    let e2 : Fin k ≃ ↥I := Equiv.ofBijective (fun r => ⟨emb r, Finset.orderEmbOfFin_mem I hI r⟩)
      ⟨fun a b h => emb.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        have hmem : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
        rcases hmem with ⟨r, rfl⟩; exact ⟨r, rfl⟩⟩
    let σ : Equiv.Perm (Fin k) := e1.trans e2.symm
    have hf_eq : f = emb ∘ σ := by
      funext r; dsimp [Function.comp, σ]
      have := congrArg Subtype.val (e2.apply_symm_apply (e1 r))
      exact this.symm
    refine ⟨(Equiv.Perm.sign σ : F), ?_, ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · have hc : z ∘ f = (fun r => z (emb r)) ∘ σ := by rw [hf_eq]; rfl
      rw [hc, wedgeFin_comp_perm]; rfl

/-- If `z : Fin N → Fin N → F` spans `Fin N → F`, then `{wedgeSubset z I | I.card = k}`
    spans `ExtPow F N k`. -/
lemma wedgeSubset_span_eq_top {N k : ℕ} (z : Fin N → Fin N → F)
    (hspan : Submodule.span F (Set.range z) = ⊤) :
    Submodule.span F (Set.range (wedgeSubset z (k := k))) = ⊤ := by
  let S := Submodule.span F (Set.range (wedgeSubset z (k := k)))
  -- Step 1: For every `m ≤ k` and every `v : Fin k → Fin N → F` whose coordinates `r ≥ m` are in `range z`, `wedgeFin v ∈ S`
  have hmem : ∀ (m : ℕ), m ≤ k → ∀ (v : Fin k → Fin N → F),
      (∀ r : Fin k, m ≤ r.1 → ∃ j : Fin N, v r = z j) → wedgeFin v ∈ S := by
    intro m
    induction m with
    | zero =>
      intro _ v hv
      choose f hf using fun r : Fin k => hv r (Nat.zero_le _)
      have hvf : v = z ∘ f := funext hf
      rw [hvf]
      by_cases hinj : Function.Injective f
      · obtain ⟨s, _, hs⟩ := (wedgeFin_comp_eq_smul_wedgeSubset z f).2 hinj
        rw [hs]
        exact Submodule.smul_mem S s (Submodule.subset_span ⟨_, rfl⟩)
      · rw [(wedgeFin_comp_eq_smul_wedgeSubset z f).1 hinj]
        exact Submodule.zero_mem S
    | succ m' ih =>
      intro hm v hv
      let r0 : Fin k := ⟨m', by omega⟩
      have hv0 : v r0 ∈ Submodule.span F (Set.range z) := by rw [hspan]; trivial
      suffices ∀ u ∈ Submodule.span F (Set.range z), wedgeFin (Function.update v r0 u) ∈ S by
        simpa [Function.update_eq_self] using this (v r0) hv0
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        refine ih (by omega) (Function.update v r0 (z j)) fun r hr => ?_
        by_cases hrr0 : r = r0
        · subst hrr0; exact ⟨j, by simp⟩
        · have hge : m' + 1 ≤ r.1 := by
            have hne : r.1 ≠ m' := fun h => hrr0 (Fin.ext h)
            omega
          simpa [Function.update_of_ne hrr0] using hv r hge
      · rw [wedgeFin_update_zero]; exact Submodule.zero_mem S
      · intro x y _ _ hx hy; rw [wedgeFin_update_add]; exact Submodule.add_mem S hx hy
      · intro c x _ hx; rw [wedgeFin_update_smul]; exact Submodule.smul_mem S c hx
  -- Step 2: Every standard basis vector `Pi.single I 1` is `wedgeFin (stdVec ∘ I.orderEmbOfFin) ∈ S`
  rw [eq_top_iff]
  intro α _
  have hdecomp : α = ∑ I : {I : Finset (Fin N) // I.card = k}, α I • Pi.single I (1 : F) := by
    funext J
    rw [Finset.sum_apply, Finset.sum_eq_single J]
    · simp
    · intro I _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ J) h
  rw [hdecomp]
  refine Submodule.sum_mem S fun I _ => Submodule.smul_mem S (α I) ?_
  have hstd : Pi.single I (1 : F) = wedgeFin (fun r : Fin k => stdVec (F := F) (I.1.orderEmbOfFin I.2 r)) := by
    funext J
    rw [wedgeFin_stdVec_strictMono (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2).strictMono J]
    have himg : Finset.univ.image (I.1.orderEmbOfFin I.2) = I.1 := by
      ext x
      have h : x ∈ Set.range (I.1.orderEmbOfFin I.2) ↔ x ∈ (I.1 : Set (Fin N)) := by
        rw [Finset.range_orderEmbOfFin]
      simpa [Finset.mem_image, Set.mem_range] using h
    rw [himg]
    by_cases hJI : J = I
    · subst hJI; simp
    · have hne : J.1 ≠ I.1 := fun h => hJI (Subtype.ext h)
      simp [Pi.single_eq_of_ne hJI, hne]
  rw [hstd]
  exact hmem k le_rfl _ (fun r hr => absurd r.2 (not_lt.mpr hr))

/-- Changing basis of a `k`-dimensional subspace `W ⊆ F^N` multiplies `wedgeFin` by a nonzero scalar
    (namely `det A`, or directly by multilinearity + `wedgeFin_comp_perm`). -/
lemma wedgeFin_change_of_basis {N k : ℕ} (v w : Fin k → Fin N → F)
    (A : Matrix (Fin k) (Fin k) F) (hvw : ∀ r : Fin k, w r = fun t => ∑ s : Fin k, A r s * v s t) :
    wedgeFin w = A.det • wedgeFin v := by
  -- Prove by expanding `w r = ∑_s A r s • v s` across all `r : Fin k` using multilinearity!
  suffices h : ∀ (m : ℕ) (hm : m ≤ k) (u : Fin k → Fin N → F),
      (∀ r : Fin k, r.1 < m → u r = w r) →
      wedgeFin u = ∑ f : Fin m → Fin k,
        (∏ r : Fin m, A ⟨r.1, lt_of_lt_of_le r.2 hm⟩ (f r)) •
          wedgeFin (fun r : Fin k => if h : r.1 < m then v (f ⟨r.1, h⟩) else u r) by
    have hfull := h k le_rfl w (fun _ _ => rfl)
    have heq1 : (∑ f : Fin k → Fin k, (∏ r : Fin k, A r (f r)) • wedgeFin (v ∘ f)) = wedgeFin w := by
      rw [hfull]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 1
      have harg : (fun r : Fin k => if h : r.1 < k then v (f ⟨r.1, h⟩) else w r) = v ∘ f := by
        funext r; simp [r.2]
      rw [harg]
    rw [← heq1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin k → Fin k => Function.Injective f)]
    have hnoninj : (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin k => ¬ Function.Injective f),
        (∏ r : Fin k, A r (f r)) • wedgeFin (v ∘ f)) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      have hnot := (Finset.mem_filter.mp hf).2
      unfold Function.Injective at hnot; push Not at hnot
      rcases hnot with ⟨i, j, heq, hij⟩
      rw [wedgeFin_eq_zero_of_eq (v ∘ f) hij (congrArg v heq), smul_zero]
    rw [hnoninj, add_zero, Matrix.det_apply, Finset.sum_smul]
    refine Finset.sum_bij (fun f hf => (Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2))⁻¹)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro f1 _ f2 _ h
      have h' := inv_injective h
      funext r; exact congrArg (fun σ : Equiv.Perm (Fin k) => σ r) h'
    · intro σ _
      exact ⟨⇑(σ⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ⁻¹).injective⟩, by ext r; simp⟩
    · intro f hf
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2)
      have hvf : v ∘ f = v ∘ σ := rfl
      rw [hvf, wedgeFin_comp_perm v σ, smul_smul]
      congr 1
      have hprod : (∏ r : Fin k, A r (f r)) = ∏ r : Fin k, A (σ⁻¹ r) r := by
        refine Fintype.prod_equiv σ _ _ fun r => by simp [σ]
      have hsign : ((Equiv.Perm.sign σ⁻¹ : ℤ) : F) = (Equiv.Perm.sign σ : F) := by
        rw [Equiv.Perm.sign_inv]
      change (∏ r : Fin k, A r (f r)) * (Equiv.Perm.sign σ : F) =
        (Equiv.Perm.sign σ⁻¹) • ∏ r : Fin k, A (σ⁻¹ r) r
      rw [hprod, Units.smul_def, zsmul_eq_mul, mul_comm]
      congr 1
      exact hsign.symm
  -- Induction on `m`
  intro m
  induction m with
  | zero =>
    intro _ u _
    rw [Finset.sum_eq_single (fun r => Fin.elim0 r)]
    · simp
    · intro f _ hne; exact absurd (funext fun r => Fin.elim0 r) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m' ih =>
    intro hm u hu
    let r0 : Fin k := ⟨m', by omega⟩
    have hur0 : u r0 = ∑ s : Fin k, A r0 s • v s := by
      rw [hu r0 (Nat.lt_succ_self m'), hvw r0]
      funext t; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : ∀ (S : Finset (Fin k)),
        wedgeFin (Function.update u r0 (∑ s ∈ S, A r0 s • v s)) =
          ∑ s ∈ S, A r0 s • wedgeFin (Function.update u r0 (v s)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [wedgeFin_update_zero]
      | @insert a t ha ihS =>
        rw [Finset.sum_insert ha, wedgeFin_update_add, wedgeFin_update_smul, ihS, Finset.sum_insert ha]
    have h1 : wedgeFin u = ∑ s : Fin k, A r0 s • wedgeFin (Function.update u r0 (v s)) := by
      rw [← hexp Finset.univ, ← hur0, Function.update_eq_self]
    rw [h1]
    have h2 : ∀ s : Fin k,
        wedgeFin (Function.update u r0 (v s)) =
          ∑ f : Fin m' → Fin k,
            (∏ r : Fin m', A ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_succ_le hm)⟩ (f r)) •
              wedgeFin (fun r : Fin k =>
                if h : r.1 < m' then v (f ⟨r.1, h⟩) else Function.update u r0 (v s) r) := by
      intro s
      refine ih (Nat.le_of_succ_le hm) (Function.update u r0 (v s)) fun r hr => ?_
      have hne : r ≠ r0 := fun h => by subst h; exact lt_irrefl m' hr
      rw [Function.update_of_ne hne, hu r (Nat.lt_succ_of_lt hr)]
    simp_rw [h2, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun (p : Fin k × (Fin m' → Fin k)) _ =>
        fun r : Fin (m' + 1) => if h : r.1 < m' then p.2 ⟨r.1, h⟩ else p.1)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨s1, f1⟩ _ ⟨s2, f2⟩ _ heq
      refine Prod.ext ?_ ?_
      · have := congrFun heq ⟨m', Nat.lt_succ_self m'⟩; simpa using this
      · funext r; have := congrFun heq ⟨r.1, Nat.lt_succ_of_lt r.2⟩; simpa [r.2] using this
    · intro g _
      refine ⟨(g ⟨m', Nat.lt_succ_self m'⟩, fun r : Fin m' => g ⟨r.1, Nat.lt_succ_of_lt r.2⟩), Finset.mem_univ _, ?_⟩
      funext r
      by_cases h : r.1 < m'
      · simp [h]
      · have hr2 := r.2
        have hr : r = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (by dsimp; omega)
        subst hr; simp
    · intro ⟨s, f⟩ _
      dsimp only
      congr 1
      · rw [Fin.prod_univ_castSucc]
        have hlast : (if h : m' < m' then f ⟨m', h⟩ else s) = s := by simp
        rw [mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => by simp [r.2]
        · exact congrArg (A r0) hlast.symm
      · congr 1; funext r
        by_cases h1 : r.1 < m'
        · simp [h1, Nat.lt_succ_of_lt h1]
        · by_cases h2 : r.1 < m' + 1
          · have hr : r = r0 := Fin.ext (by dsimp [r0]; omega)
            subst hr; simp [h1, h2]
          · have hne : r ≠ r0 := fun h => by subst h; dsimp [r0] at h2; omega
            simp [h1, h2, Function.update_of_ne hne]

end WedgeFin

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
