import InfoTheory.Problems.BatchCodesOptimalRedundancy
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log

noncomputable section
namespace InfoTheory.PaperProofs.BatchUpper
open InfoTheory.Problems.BatchCodesOptimalRedundancy
open Finset Polynomial

abbrev B := ZMod 2

/-- A systematic array with parity map A. The two sets are the systematic
and parity reads. Correctness is stated as uniqueness given the reads. -/
def Serves {I J F : Type} (A : (I → F) → (J → F)) (k : ℕ) :=
  ∀ q : Fin k → I, ∃ (D : Fin k → Set I) (R : Fin k → Set J),
    (∀ i j, i ≠ j → ∀ x, x ∈ D i → x ∉ D j) ∧
    (∀ i j, i ≠ j → ∀ x, x ∈ R i → x ∉ R j) ∧
    ∀ i (u v : I → F), (∀ x ∈ D i, u x = v x) →
      (∀ x ∈ R i, A u x = A v x) → u (q i) = v (q i)

variable {I J F : Type} {k b : ℕ}

theorem realizes {A : (I → B) →ₗ[B] (J → B)} [Fintype I] [Fintype J]
    (h : Serves A k) : IsLinearBinaryBatchCode (Fintype.card I)
      (Fintype.card I + Fintype.card J) k := by
  classical
  let e := Fintype.equivFin I
  let g := (Fintype.equivFinOfCardEq (α := I ⊕ J) (Fintype.card_sum)).symm
  let enc : (Fin (Fintype.card I) → B) →ₗ[B] (_ → B) :=
    { toFun := fun u j => Sum.elim (u ∘ e) (A (u ∘ e)) (g j)
      map_add' := by
        intro x y
        change (fun j => Sum.elim ((x ∘ e) + (y ∘ e)) (A ((x ∘ e) + (y ∘ e))) (g j)) = _
        rw [map_add]
        funext j
        simp only [Pi.add_apply]
        cases g j <;> rfl
      map_smul' := by
        intro c x
        change (fun j => Sum.elim (c • (x ∘ e)) (A (c • (x ∘ e))) (g j)) = _
        rw [map_smul]
        funext j
        simp only [RingHom.id_apply, Pi.smul_apply]
        cases g j <;> rfl }
  refine ⟨enc, fun q => ?_⟩
  obtain ⟨D,R,hd,hr,hq⟩ := h (e.symm ∘ q)
  let S := fun i => univ.filter fun j => Sum.elim (fun x => x ∈ D i) (fun x => x ∈ R i) (g j)
  let W := fun i (z : Fin (Fintype.card I + Fintype.card J) → B) => {u | ∀ j ∈ S i, enc u j = z j}
  let read := fun i (Z : Set (Fin (Fintype.card I) → B)) => if p : Z.Nonempty then p.choose (q i) else 0
  refine ⟨S, fun i z => read i (W i z), ?_, ?_, ?_⟩
  · intro i j hij x
    simp only [S, mem_filter, mem_univ, true_and]
    cases g x with
    | inl a => exact fun h' => hd i j hij a h'.1 h'.2
    | inr a => exact fun h' => hr i j hij a h'.1 h'.2
  · intro i z z' hz
    have hw : W i z = W i z' := by
      ext u
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hz j hj]
    exact congrArg (read i) hw
  · intro u i
    have hp : (W i (enc u)).Nonempty := ⟨u, fun _ _ => rfl⟩
    simp only [read, dite_eq_left hp]
    have H := hp.choose_spec
    have hh := hq i (hp.choose ∘ e) (u ∘ e)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hh
    apply hh
    · intro x hx
      simpa [enc] using H (g.symm (.inl x)) (by simp [S, hx])
    · intro x hx
      simpa [enc] using H (g.symm (.inr x)) (by simp [S, hx])


theorem shorten [Fintype I] [Fintype J] {A : (I → B) →ₗ[B] (J → B)}
    (h : Serves A k) {n : ℕ} (hn : n ≤ Fintype.card I) :
    minBatchRedundancy n k ≤ Fintype.card J := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card I by simpa)
  let pad : (Fin n → B) →ₗ[B] (I → B) :=
    { toFun := fun u x => if p : ∃ j, e j = x then u p.choose else 0
      map_add' := by intro u v; funext x; simp only [Pi.add_apply]; split <;> simp
      map_smul' := by intro c u; funext x; simp only [Pi.smul_apply]; split <;> simp }
  have at_e (u : Fin n → B) (j) : pad u (e j) = u j := by
    simp [pad]
  have hs : Serves (A.comp pad) k := by
    intro q
    obtain ⟨D,R,hd,hr,hq⟩ := h (e ∘ q)
    refine ⟨fun i => e ⁻¹' D i,R,fun i j hij x => hd i j hij (e x),hr,?_⟩
    intro i u v hu hv
    rw [← at_e u, ← at_e v]
    apply hq i (pad u) (pad v) _ hv
    intro x hx
    by_cases p : ∃ j, e j = x
    · obtain ⟨j,rfl⟩ := p
      rw [at_e, at_e]
      exact hu _ hx
    · simp [pad,p]
  apply Nat.sInf_le
  change IsLinearBinaryBatchCode _ _ _
  simpa using realizes hs

/-- All b bits are read on each selected symbol, even for repeated cells. -/
theorem expand [Field F] [Algebra B F] (basis : F ≃ₗ[B] (Fin b → B))
    {A : (I → F) →ₗ[F] (J → F)} (h : Serves A k) :
    ∃ A' : (I × Fin b → B) →ₗ[B] (J × Fin b → B), Serves A' k := by
  let pack : (I × Fin b → B) →ₗ[B] (I → F) :=
    { toFun := fun u x => basis.symm (fun t => u (x,t))
      map_add' := by intro u v; funext x; exact map_add basis.symm (fun t => u (x,t)) (fun t => v (x,t))
      map_smul' := by intro c u; funext x; exact map_smul basis.symm c (fun t => u (x,t)) }
  let unpack : (J → F) →ₗ[B] (J × Fin b → B) :=
    { toFun := fun u x => basis (u x.1) x.2
      map_add' := by intro u v; funext x; simp
      map_smul' := by intro c u; funext x; simp }
  refine ⟨unpack.comp ((A.restrictScalars B).comp pack), fun q => ?_⟩
  obtain ⟨D,R,hd,hr,hq⟩ := h (Prod.fst ∘ q)
  refine ⟨fun i => Prod.fst ⁻¹' D i, fun i => Prod.fst ⁻¹' R i,
    fun i j hij x => hd i j hij x.1, fun i j hij x => hr i j hij x.1,?_⟩
  intro i u v hu hv
  have eq := hq i (pack u) (pack v)
    (fun x hx => congrArg basis.symm (funext fun t => hu (x,t) hx))
    (fun x hx => basis.injective (funext fun t => hv (x,t) hx))
  simpa [pack] using congrFun (congrArg basis eq) (q i).2

variable {P : Type} [Fintype P] {t : ℕ}

/-- Systematic interpolation at P followed by t evaluations.
Any t erased data coordinates can be reconstructed. -/
theorem innerCode [Field F] (a : (P ⊕ Fin t) ↪ F) :
    ∃ M : (P → F) →ₗ[F] (Fin t → F), ∀ (s : Finset P), s.card ≤ t →
      ∀ u v : P → F, (∀ x ∉ s, u x = v x) → M u = M v → u = v := by
  classical
  let L := Lagrange.interpolate univ (fun x : P => a (.inl x))
  let M : (P → F) →ₗ[F] (Fin t → F) :=
    { toFun := fun u j => eval (a (.inr j)) (L u)
      map_add' := by intro u v; funext j; simp
      map_smul' := by intro c u; funext j; simp [Polynomial.eval_smul] }
  refine ⟨M, fun s hs u v huv hm => ?_⟩
  have ha : Set.InjOn (fun x : P => a (.inl x)) ↑(univ : Finset P) :=
    fun _ _ _ _ eq => Sum.inl.inj (a.injective eq)
  have node (w : P → F) (x : P) : eval (a (.inl x)) (L w) = w x :=
    Lagrange.eval_interpolate_at_node w ha (mem_univ x)
  let S := (univ \ s).disjSum (univ : Finset (Fin t))
  have hc : (univ : Finset P).card ≤ S.card := by
    simp only [S, card_disjSum, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
    omega
  have deg (w : P → F) : (L w).degree < S.card :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt w ha) (by exact_mod_cast hc)
  have hL : L u = L v := by
    apply eq_of_degrees_lt_of_eval_index_eq S a.injective.injOn (deg u) (deg v)
    rintro (x | j) hx
    · rw [node, node]
      exact huv x (by simpa [S] using hx)
    · exact congrFun hm j
  funext x
  rw [← node u x, ← node v x, hL]

/-- Serve slot zero by a singleton. Each other slot uses a different
slope, omitting one abscissa per competing slot (including slot zero). -/
theorem array [CommRing P] [Field F] (a : (P ⊕ Fin t) ↪ F) (s : Fin t → P)
    (hs : ∀ i j, i ≠ j → IsUnit (s i - s j)) :
    ∃ A : (P × P → F) →ₗ[F] (Fin t × P × Fin t → F), Serves A (t+1) := by
  classical
  obtain ⟨M,hm⟩ := innerCode a
  let L := fun (i : Fin t) (c x : P) => (x,c + s i * x)
  let A : (P × P → F) →ₗ[F] (Fin t × P × Fin t → F) :=
    { toFun := fun u j => M (u ∘ L j.1 j.2.1) j.2.2
      map_add' := by
        intro u v; funext j
        exact congrFun (map_add M (u ∘ L j.1 j.2.1) (v ∘ L j.1 j.2.1)) _
      map_smul' := by
        intro c u; funext j
        exact congrFun (map_smul M c (u ∘ L j.1 j.2.1)) _ }
  refine ⟨A, fun q => ?_⟩
  let c := fun i => (q (Fin.succ i)).2 - s i * (q i.succ).1
  let blocked := fun (i j : Fin t) =>
    if j = i then (q 0).1 else Ring.inverse (s i - s j) * (c j - c i)
  let E := fun i => univ.image (blocked i)
  let D : Fin (t+1) → Set (P × P) := Fin.cases {q 0}
    (fun i => {z | ∃ x ∉ E i, L i (c i) x = z})
  let R : Fin (t+1) → Set (Fin t × P × Fin t) := Fin.cases ∅
    (fun i => {z | z.1 = i ∧ z.2.1 = c i})
  have zero (i : Fin t) : q 0 ∉ D i.succ := by
    simp only [D, Fin.cases_succ, Set.mem_ofPred_eq]
    rintro ⟨x,hx,eq⟩
    apply hx
    exact mem_image.mpr ⟨i, mem_univ _, by simpa [blocked] using (congrArg Prod.fst eq).symm⟩
  refine ⟨D,R,?_,?_,?_⟩
  · intro i j hij z hi hj
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact hij rfl
    · simp only [D, Fin.cases_zero, Set.mem_singleton_iff] at hi
      exact zero _ (hi ▸ hj)
    · simp only [D, Fin.cases_zero, Set.mem_singleton_iff] at hj
      exact zero _ (hj ▸ hi)
    · rename_i i j
      have hne : i ≠ j := fun eq => hij (congrArg Fin.succ eq)
      simp only [D, Fin.cases_succ, Set.mem_ofPred_eq] at hi hj
      obtain ⟨x,hx,rfl⟩ := hi
      obtain ⟨y,_,eq⟩ := hj
      have hxy : y = x := congrArg Prod.fst eq
      subst y
      have he : c j + s j * x = c i + s i * x := congrArg Prod.snd eq
      apply hx
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      simp only [blocked, Ne.symm hne, ↓reduceIte]
      rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ (hs i j hne)]
      linear_combination he
  · intro i j hij z hi hj
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [R] at hi hj
    exact hij (congrArg Fin.succ (hi.1.symm.trans hj.1))
  · intro i u v hu hv
    cases i using Fin.cases with
    | zero => exact hu _ (by simp [D])
    | succ i =>
      have eq := hm (E i) (card_image_le.trans (by simp)) (u ∘ L i (c i)) (v ∘ L i (c i))
        (fun x hx => hu _ (by simp only [D,Fin.cases_succ]; exact ⟨x,hx,rfl⟩))
        (funext fun j => hv (i,c i,j) (by simp [R]))
      simpa [L,c] using congrFun eq (q i.succ).1

/-- The grid may also be over a residue ring with pairwise unit slope
differences. This permits bounded rounding of the side length for fixed k. -/
theorem grid {p k : ℕ} [NeZero p] (hk : 2 ≤ k)
    (b : ℕ) (hc : p+k-1 ≤ 2^b) (s : Fin (k-1) → ZMod p)
    (hs : ∀ i j, i ≠ j → IsUnit (s i - s j)) :
    (∃ A : ((ZMod p × ZMod p) × Fin b → B) →ₗ[B] ((Fin (k-1) × ZMod p × Fin (k-1)) × Fin b → B),
      Serves A k) ∧
    IsLinearBinaryBatchCode (p^2*b) (p^2*b + (k-1)^2*p*b) k ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ p^2*b → minBatchRedundancy n k ≤ (k-1)^2*p*b := by
  classical
  have hpos : b ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hc
    have := NeZero.pos p
    omega
  letI := Fintype.ofFinite (GaloisField 2 b)
  let basis := (Module.finBasisOfFinrankEq B (GaloisField 2 b)
    (GaloisField.finrank 2 hpos)).equivFun
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ZMod p ⊕ Fin (k-1)) ≤ Fintype.card (GaloisField 2 b) by
      rw [Fintype.card_sum, ZMod.card, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        GaloisField.card 2 b hpos]
      omega)
  obtain ⟨A,hA⟩ := array a s hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hA
  obtain ⟨A',hA'⟩ := expand basis hA
  have hi : Fintype.card ((ZMod p × ZMod p) × Fin b) = p^2*b := by simp [ZMod.card,pow_two]
  have hj : Fintype.card ((Fin (k-1) × ZMod p × Fin (k-1)) × Fin b) = (k-1)^2*p*b := by
    simp only [Fintype.card_prod,ZMod.card,Fintype.card_fin]; ring
  refine ⟨⟨A',hA'⟩, by simpa only [hi,hj] using realizes hA', fun n _ hn => ?_⟩
  rw [← hi] at hn
  rw [← hj]
  exact shorten hA' hn

/-- Theorem 2, including the systematic encoder and all shortenings.
Nat.clog is the integer ceiling logarithm. -/
theorem upper {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hpk : k-1 ≤ p)
    (b : ℕ) (hb : b = Nat.clog 2 (p+k-1)) :
    (∃ A : ((ZMod p × ZMod p) × Fin b → B) →ₗ[B] ((Fin (k-1) × ZMod p × Fin (k-1)) × Fin b → B),
      Serves A k) ∧
    IsLinearBinaryBatchCode (p^2*b) (p^2*b + (k-1)^2*p*b) k ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ p^2*b → minBatchRedundancy n k ≤ (k-1)^2*p*b := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hc : p+k-1 ≤ 2^b := by rw [hb]; exact Nat.le_pow_clog (by decide) _
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k-1)) ≤ Fintype.card (ZMod p) by rw [Fintype.card_fin, ZMod.card]; exact hpk)
  exact grid hk b hc s fun i j hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (s.injective.ne hij))

open Lean in
run_cmd do
  for result in [``upper, ``innerCode, ``array, ``expand, ``shorten, ``realizes] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchUpper
