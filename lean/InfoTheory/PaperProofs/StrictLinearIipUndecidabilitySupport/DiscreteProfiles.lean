import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.LawEntropy
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.TypeOrbits

/-! The actual three finite level families. A rational law is specified by
an equiprobable list of rows. Replicating a row encodes its integer numerator.
The group profile is the simultaneous logarithm of the subgroup indices. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Finset InfoTheory.Bridge

variable {n k d : ℕ}

noncomputable def normProfile (h : Vector n) : Vector n := fun S => h S / h univ

theorem normProfile_mem {h : Vector n} (he : IsEntropicVector n h) (hp : 0 < h univ) :
    normProfile h ∈ slice n := by
  have hm := almostEntropic_smul (entropic_almostEntropic he) (inv_nonneg.mpr hp.le)
  have he : normProfile h = (h univ)⁻¹ • h := by ext S; simp [normProfile,div_eq_inv_mul]
  exact ⟨he.symm ▸ hm, div_self hp.ne'⟩

theorem normProfile_smul {h : Vector n} {r : ℝ} (hr : 0 < r) :
    normProfile (r • h) = normProfile h := by
  ext S
  exact mul_div_mul_left _ _ hr.ne'

def project (x : Fin d → Fin n → Fin k) (S : Finset (Fin n)) (i : Fin d) (j : S) := x i j.val

noncomputable def lawVector (hd : 0 < d) (x : Fin d → Fin n → Fin k) : Vector n :=
  letI : NeZero d := ⟨hd.ne'⟩
  fun S => shannonEntropy (ProbDist.uniform.map (project x S))

noncomputable def symVector (hd : 0 < d) (x : Fin d → Fin n → Fin k) : Vector n :=
  fun S => Real.log (classSize hd (project x S))

def lawLevels (a N : ℕ) : Set (Vector (a+1)) :=
  {v | ∃ d k, ∃ hd : 0 < d, d ≤ N ∧ 0 < k ∧ k ≤ N ∧ ∃ x : Fin d → Fin (a+1) → Fin k,
    0 < lawVector hd x univ ∧ v = normProfile (lawVector hd x)}

def symLevels (a N : ℕ) : Set (Vector (a+1)) :=
  {v | ∃ d k, ∃ hd : 0 < d, d ≤ N ∧ 0 < k ∧ k ≤ N ∧ ∃ x : Fin d → Fin (a+1) → Fin k,
    0 < symVector hd x univ ∧ v = normProfile (symVector hd x)}

variable {G : Type} [Group G]

def jointSubgroup (H : Fin n → Subgroup G) (S : Finset (Fin n)) : Subgroup G :=
  ⨅ i : S, H i.val

noncomputable def groupVector (H : Fin n → Subgroup G) : Vector n :=
  fun S => Real.log (jointSubgroup H S).index

def groupLevels (a N : ℕ) : Set (Vector (a+1)) :=
  {v | ∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G ≤ N ∧
    ∃ H : Fin (a+1) → Subgroup G, 0 < groupVector H univ ∧ v = normProfile (groupVector H)}

theorem law_subset (a N : ℕ) : lawLevels a N ⊆ slice (a+1) := by
  rintro v ⟨d,k,hd,_,_,_,x,hp,rfl⟩
  letI : NeZero d := ⟨hd.ne'⟩
  exact normProfile_mem (entropic_of_rows ProbDist.uniform x) hp

theorem sym_is_group (hd : 0 < d) (x : Fin d → Fin n → Fin k) :
    symVector hd x = groupVector (fun i => preserve fun j => x j i) := by
  ext S
  have he : jointSubgroup (fun i => preserve fun j => x j i) S = preserve (project x S) := by
    ext σ
    rw [jointSubgroup,Subgroup.mem_iInf]
    change (∀ i : S, ∀ j, x (σ j) i.val = x j i.val) ↔ ∀ j, project x S (σ j) = project x S j
    exact ⟨fun h j => funext fun i => h i j,fun h i j => congrFun (h j) i⟩
  rw [symVector,groupVector,he,preserve_index hd]

theorem sym_subset_group (a N : ℕ) : symLevels a N ⊆ groupLevels a (Nat.factorial N) := by
  rintro v ⟨d,k,hd,hdN,_,_,x,hp,rfl⟩
  rw [sym_is_group] at hp ⊢
  refine ⟨Equiv.Perm (Fin d),inferInstance,inferInstance,?_,_,hp,rfl⟩
  rw [Fintype.card_perm,Fintype.card_fin]
  exact Nat.factorial_le hdN


variable [Fintype G]

theorem log_index (H : Subgroup G) :
    Real.log H.index = Real.log (Fintype.card G) - Real.log (Nat.card H) := by
  have hc : H.index * Nat.card H = Fintype.card G := H.index_mul_card.trans Nat.card_eq_fintype_card
  have hi : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.index_ne_zero_of_finite
  have hn : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← hc,Nat.cast_mul,Real.log_mul hi hn,add_sub_cancel_right]

theorem group_subset_law (a N : ℕ) : groupLevels a N ⊆ lawLevels a N := by
  classical
  rintro v ⟨G,g,f,hN,H,hp,rfl⟩
  let d := Fintype.card G
  let e := (Fintype.equivFin G).symm
  have hd : 0 < d := Fintype.card_pos
  letI : NeZero d := ⟨hd.ne'⟩
  have hq (i) : Nonempty ((G ⧸ H i) ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact Fintype.card_le_of_surjective _ QuotientGroup.mk_surjective
  let q (i) := (hq i).some
  let x (j : Fin d) (i : Fin (a+1)) := q i (e j)
  have hm (S : Finset (Fin (a+1))) (j : Fin d) :
      mult (project x S) j = Nat.card (jointSubgroup H S) := by
    let b := e.trans (Equiv.mulLeft (e j)⁻¹)
    have h (l : Fin d) : project x S l = project x S j ↔ b l ∈ jointSubgroup H S := by
      rw [eq_comm,funext_iff,jointSubgroup,Subgroup.mem_iInf]
      exact forall_congr' fun i => (q i.val).injective.eq_iff.trans QuotientGroup.eq
    rw [mult,← Fintype.card_subtype,Nat.card_eq_fintype_card]
    exact Fintype.card_congr (b.subtypeEquiv h)
  have he : Real.log 2 • lawVector hd x = groupVector H := by
    ext S
    have ht := entropy_mult (project x S)
    rw [massProduct,prod_congr rfl (fun i _ => hm S i),prod_const,card_univ,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at ht
    rw [Pi.smul_apply,smul_eq_mul,lawVector,groupVector,log_index]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0)
    rw [← mul_assoc,ht,mul_sub]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← he] at hp ⊢
  refine ⟨d,d,hd,hN,hd,hN,x,?_,normProfile_smul hl⟩
  exact (mul_pos_iff_of_pos_left hl).mp hp

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.normProfile_mem,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.normProfile_smul,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.law_subset,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.sym_is_group,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.sym_subset_group,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.log_index,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.group_subset_law] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
