import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic

/- Existence of an MR-LRC. The proof needs only one prime, so specialize
   a product over ℤ before reducing. No degree or finite-field size estimate. -/

noncomputable section
namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds
namespace GenericMinor

abbrev Row (g a h : ℕ) := (Fin g × Fin a) ⊕ Fin h
abbrev Col (g r : ℕ) := Fin g × Fin r
abbrev Vars (g r h a : ℕ) := Row g a h × Col g r

variable {g r h a : ℕ} {E : Finset (Col g r)}

theorem matching (hadm : IsAdmissible g r h a E) :
    ∃ e : Row g a h ≃ ↥E, ∀ u : Fin g × Fin a, (e (.inl u)).val.1 = u.1 := by
  classical
  have hcard := card_of_isAdmissible hadm
  obtain ⟨d, _, _, hd⟩ := hadm
  have embeddings (i : Fin g) : Nonempty (Fin a ↪ ↥(groupSlice E i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe, hd]
    omega
  let b := fun i => Classical.choice (embeddings i)
  let f : Fin g × Fin a → ↥E := fun u =>
    ⟨(u.1, (b u.1 u.2).val), mem_groupSlice.mp (b u.1 u.2).property⟩
  have hf : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    have hi : i = j := congrArg (fun z : ↥E => z.val.1) h
    subst j
    have hs : s = t := (b i).injective (Subtype.ext (congrArg (fun z : ↥E => z.val.2) h))
    subst t
    rfl
  let e₀ : Row g a h ≃ ↥E := Fintype.equivOfCardEq (by
    simp [Row, Fintype.card_sum, Fintype.card_prod, hcard])
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun u : Fin g × Fin a => e₀ (.inl u)) f
    (fun _ _ h => Sum.inl.inj (e₀.injective h)) hf
  refine ⟨e₀.trans σ, fun u => ?_⟩
  change (σ (e₀ (.inl u))).val.1 = u.1
  rw [hσ u]

def entry (i : Row g a h) (j : Col g r) : MvPolynomial (Vars g r h a) ℤ :=
  match i with
  | .inl u => if u.1 = j.1 then MvPolynomial.X (.inl u, j) else 0
  | .inr t => MvPolynomial.X (.inr t, j)

def minor (e : Row g a h ≃ ↥E) : Matrix (Row g a h) (Row g a h)
    (MvPolynomial (Vars g r h a) ℤ) := Matrix.of fun i j => entry i (e j).val

theorem minor_ne (e : Row g a h ≃ ↥E)
    (he : ∀ u : Fin g × Fin a, (e (.inl u)).val.1 = u.1) : (minor e).det ≠ 0 := by
  let x : Vars g r h a → ℤ := fun p => if (e p.1).val = p.2 then 1 else 0
  have eval_one : (MvPolynomial.eval x).mapMatrix (minor e) = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      cases i with
      | inl u => simp [minor, entry, x, he u]
      | inr t => simp [minor, entry, x]
    · have hne : (e i).val ≠ (e j).val := fun heq => h (e.injective (Subtype.ext heq))
      rw [ite_eq_right h]
      cases i with
      | inl u =>
        by_cases hu : u.1 = (e j).val.1
        · simp only [minor, Matrix.of_apply, entry, ite_eq_left hu, MvPolynomial.eval_X, x, ite_eq_right hne]
        · simp [minor, entry, hu]
      | inr t => simp only [minor, Matrix.of_apply, entry, MvPolynomial.eval_X, x, ite_eq_right hne]
  intro hz
  have h := congrArg (MvPolynomial.eval x) hz
  rw [RingHom.map_det, eval_one, Matrix.det_one, map_zero] at h
  exact one_ne_zero h

theorem specialize {σ : Type} (P : MvPolynomial σ ℤ) (hp : P ≠ 0) :
    ∃ (p : ℕ) (_ : Nat.Prime p) (φ : MvPolynomial σ ℤ →+* ZMod p), φ P ≠ 0 := by
  classical
  have hex : ∃ x : σ → ℤ, MvPolynomial.eval x P ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h x, map_zero])
  obtain ⟨x, hx⟩ := hex
  let n := MvPolynomial.eval x P
  obtain ⟨p, hlarge, hp'⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  refine ⟨p, hp', (Int.castRingHom (ZMod p)).comp (MvPolynomial.eval x), ?_⟩
  change (n : ZMod p) ≠ 0
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  exact fun hd => (Nat.not_le_of_lt (show n.natAbs < p from hlarge))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd)

def localBlock {F : Type} [Field F] (φ : MvPolynomial (Vars g r h a) ℤ →+* F)
    (i : Fin g) : Matrix (Fin a) (Fin r) F :=
  Matrix.of fun s j => φ (MvPolynomial.X (.inl (i,s), (i,j)))

def globalBlock {F : Type} [Field F] (φ : MvPolynomial (Vars g r h a) ℤ →+* F)
    (i : Fin g) : Matrix (Fin h) (Fin r) F :=
  Matrix.of fun t j => φ (MvPolynomial.X (.inr t, (i,j)))

theorem of_minor {F : Type} [Field F] (φ : MvPolynomial (Vars g r h a) ℤ →+* F)
    (e : Row g a h ≃ ↥E) (hne : φ (minor e).det ≠ 0) :
    ColsNonsingular (parityCheckMatrix (localBlock φ) (globalBlock φ)) E := by
  apply (colsNonsingular_iff_isUnit_det _ E e).mpr
  rw [RingHom.map_det] at hne
  have hmat : (parityCheckMatrix (localBlock φ) (globalBlock φ)).submatrix id
      (fun i => (e i).val) = φ.mapMatrix (minor e) := by
    ext i j
    cases i with
    | inl u =>
      rcases he : (e j).val with ⟨k,l⟩
      by_cases hk : u.1 = k
      · subst k
        simp [parityCheckMatrix, localBlock, minor, entry, he, RingHom.mapMatrix_apply]
      · simp [parityCheckMatrix, localBlock, minor, entry, he, hk, RingHom.mapMatrix_apply]
    | inr t => rfl
  rw [hmat]
  exact isUnit_iff_ne_zero.mpr hne

-- When no patterns exist the empty product is 1, as demanded by IsMRLRC.
-- The stronger unrestricted result keeps qStar applications independent of side arithmetic.
theorem exists_code (g r h a : ℕ) : ∃ q, ExistsMRLRC q g r h a := by
  classical
  let I := {E : Finset (Col g r) // IsAdmissible g r h a E}
  let : Fintype I := Fintype.ofFinite _
  choose e he using fun i : I => matching i.property
  obtain ⟨p, hp, φ, hφ⟩ := specialize (∏ i : I, (minor (e i)).det)
    (Finset.prod_ne_zero_iff.mpr fun i _ => minor_ne (e i) (he i))
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ZMod p, inferInstance, inferInstance, ZMod.card p, localBlock φ, globalBlock φ, ?_⟩
  intro E hE
  rw [map_prod] at hφ
  exact of_minor φ (e ⟨E,hE⟩) (Finset.prod_ne_zero_iff.mp hφ ⟨E,hE⟩ (Finset.mem_univ _))

end GenericMinor

theorem exists_mrlrc_large_field {g r h a : ℕ}
    (_hg : 1 ≤ g) (_ha : 1 ≤ a) (_har : a < r) (_hh : 1 ≤ h) (_hcond : h ≤ g * (r - a)) :
    ∃ q, ExistsMRLRC q g r h a :=
  GenericMinor.exists_code g r h a

theorem existsMRLRC_qStar (g r h a : ℕ) : ExistsMRLRC (qStar g r h a) g r h a :=
  Nat.sInf_mem (s := {q | ExistsMRLRC q g r h a}) (GenericMinor.exists_code g r h a)

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
