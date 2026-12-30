import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RowEnumeration
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.DiscreteProfiles
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.LogarithmDigits
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EffectiveCutoff

/-! From positive integer counts and exact scaled log identities, construct
a two-sided rational sampling routine for every finite level. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

structure LogModel where
  value : ∀ {n d k : ℕ}, 0 < d → (Fin d → Fin n → Fin k) → Vector n
  A : Raw → ℕ
  B : Raw → ℕ → ℕ
  algA : Primrec A
  algB : Primrec₂ B
  posA : ∀ p, 0 < A p
  posB : ∀ p m, 0 < B p m
  scale : Raw → ℝ
  pos : ∀ p, 0 < scale p
  identity : ∀ p m, scale p * value (Nat.succ_pos _) (rows p) (maskSubset (ar p) m) =
    Real.log (A p) - Real.log (B p m)

namespace LogModel
variable (D : LogModel)

def levels (a N : ℕ) : Set (Vector (a+1)) :=
  {v | ∃ d k, ∃ hd : 0 < d, d ≤ N ∧ 0 < k ∧ k ≤ N ∧ ∃ x : Fin d → Fin (a+1) → Fin k,
    0 < D.value hd x univ ∧ v = normProfile (D.value hd x)}

noncomputable def score (p : Raw) : Vector (ar p) := D.value (Nat.succ_pos _) (rows p)

theorem levels_iff (a N : ℕ) (v : Vector (a+1)) :
    v ∈ D.levels a N ↔ ∃ t ∈ tables a N, 0 < D.score (a,t) univ ∧
      v = normProfile (D.score (a,t)) := by
  constructor
  · rintro ⟨_|d,_|k,hd,hN,hk,hM,x,hp,rfl⟩
    all_goals try omega
    obtain ⟨xs,hxs,he⟩ := rows_on_table hN hM x
    refine ⟨(d,k,xs),hxs,?_,?_⟩ <;> unfold score <;> rw [he]
    exact hp
  · rintro ⟨⟨d,k,xs⟩,ht,hp,rfl⟩
    obtain ⟨hN,hM,_⟩ := mem_tables.mp ht
    exact ⟨d+1,k+1,Nat.succ_pos _,hN,Nat.succ_pos _,hM,rows (a,d,k,xs),hp,rfl⟩

theorem levels_finite (a N : ℕ) : (D.levels a N).Finite := by
  apply ((tables a N).finite_toSet.image (fun t => normProfile (D.score (a,t)))).subset
  intro x hx
  obtain ⟨t,ht,_,rfl⟩ := (D.levels_iff a N x).mp hx
  exact ⟨t,ht,rfl⟩

theorem levels_mono (a : ℕ) : Monotone (D.levels a) := by
  rintro N M h v ⟨d,k,hd,h₁,hk,h₂,hx⟩
  exact ⟨d,k,hd,h₁.trans h,hk,h₂.trans h,hx⟩

def C (p : Raw) := D.B p (2 ^ ar p - 1)

theorem prim_C : Primrec D.C :=
  D.algB.comp Primrec.id (Primrec.nat_sub.comp (prim_pow2.comp prim_ar) (Primrec.const 1))

theorem top_eq (p : Raw) :
    D.scale p * D.score p univ = Real.log (D.A p) - Real.log (D.C p) := by
  simpa only [score,C,maskSubset_top] using D.identity p (2 ^ ar p - 1)

theorem accepted (p : Raw) : D.C p < D.A p ↔ 0 < D.score p univ := by
  rw [← mul_pos_iff_of_pos_left (D.pos p),D.top_eq,sub_pos,
    Real.log_lt_log_iff (show (0:ℝ) < D.C p from Nat.cast_pos.mpr (D.posB _ _)) (Nat.cast_pos.mpr (D.posA _)),
    Nat.cast_lt]


def sample (p : Raw) (k : ℕ) : Point :=
  (IneqCode.table p.1 (fun m => (digit (D.A p) (D.B p m) (D.C p) (k+1),0)),k)

def samples (q : Query) : List Point :=
  (tables q.1 q.2.1).filterMap fun t =>
    if D.C (q.1,t) < D.A (q.1,t) then some (D.sample (q.1,t) q.2.2) else none

theorem prim_sample : Primrec₂ D.sample := by
  let X := (Raw × ℕ) × ℕ
  have hp : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun x : X => x.1.2+1) := Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hd := prim_digit (D.algA.comp hp) (D.algB.comp hp Primrec.snd) (D.prim_C.comp hp) hq
  exact ((IneqCode.prim_table (Primrec.fst.comp Primrec.fst)
    (hd.pair (Primrec.const 0)).to₂).pair Primrec.snd).to₂

theorem prim_samples : Primrec D.samples := by
  have hp : Primrec (fun x : Query × Table => (x.1.1,x.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  exact Primrec.listFilterMap (prim_tables.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.ite (Primrec.nat_lt.comp (D.prim_C.comp hp) (D.algA.comp hp))
      (Primrec.option_some.comp (D.prim_sample.comp hp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) (Primrec.const none)).to₂

theorem mem_samples (a N k : ℕ) (y : Point) :
    y ∈ D.samples (a,N,k) ↔ ∃ t ∈ tables a N, 0 < D.score (a,t) univ ∧ y = D.sample (a,t) k := by
  simp [samples,List.mem_filterMap,D.accepted,eq_comm]


theorem sample_at (p : Raw) (k : ℕ) (m : Fin (2 ^ ar p)) :
    codePoint p.1 (D.sample p k) (maskSubset (ar p) m.val) =
    (digit (D.A p) (D.B p m) (D.C p) (k+1) : ℝ) / ((k+1 : ℕ) : ℝ) := by
  let e : Fin (2 ^ ar p) ≃ Finset (Fin (ar p)) :=
    Equiv.ofBijective _ (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  change ((k+1 : ℕ) : ℝ)⁻¹ * (((D.sample p k).1.coefficients (e.symm (e m))) : ℝ) = _
  rw [e.symm_apply_apply,div_eq_inv_mul]
  simp [sample,IneqCode.coefficients,IneqCode.atMask_table _ m.isLt,SignedCode.value]

theorem sample_bound (p : Raw) (k : ℕ) (hp : 0 < D.score p univ)
    (hs : normProfile (D.score p) ∈ slice (ar p)) :
    dist (codePoint p.1 (D.sample p k)) (normProfile (D.score p)) ≤ radius k := by
  apply (dist_pi_le_iff (radius_pos k).le).mpr
  intro S
  obtain ⟨m,rfl⟩ := (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
    (ar p)).2 S
  let T := maskSubset (ar p) m.val
  have hA := (D.accepted p).mpr hp
  have hD := D.identity p m
  change D.scale p * D.score p T = _ at hD
  have hC := D.top_eq p
  have he : normProfile (D.score p) T = ratio (D.A p) (D.B p m) (D.C p) := by
    rw [ratio,← hD,← hC,mul_div_mul_left _ _ (D.pos p).ne']
    rfl
  obtain ⟨hl,hu⟩ := slice_coord_bounds hs T
  change 0 ≤ D.score p T / D.score p univ at hl
  change D.score p T / D.score p univ ≤ 1 at hu
  have h₁ := mul_nonneg (D.pos p).le (show 0 ≤ D.score p T by simpa using (le_div_iff₀ hp).mp hl)
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_one hp).mp hu) (D.pos p).le
  have ha : (0:ℝ) < D.A p := Nat.cast_pos.mpr (D.posA _)
  have hb : (0:ℝ) < D.B p m := Nat.cast_pos.mpr (D.posB _ _)
  have hc : (0:ℝ) < D.C p := Nat.cast_pos.mpr (D.posB _ _)
  have hB : D.C p ≤ D.B p m := by
    rw [← Nat.cast_le (α := ℝ),← Real.log_le_log_iff hc hb]
    linarith only [h₂,hD,hC]
  have hle : D.B p m ≤ D.A p := by
    rw [← Nat.cast_le (α := ℝ),← Real.log_le_log_iff hb ha]
    linarith only [h₁,hD]
  change dist (codePoint p.1 (D.sample p k) T) (normProfile (D.score p) T) ≤ _
  rw [he,D.sample_at]
  exact digit_approx (D.posB _ _) hB hA hle (Nat.succ_pos _)

def presentation (hs : ∀ a N, D.levels a N ⊆ slice (a+1)) : Presentation D.levels where
  subset := hs
  finite := D.levels_finite
  mono := D.levels_mono
  samples := D.samples
  effective := D.prim_samples.to_comp
  arity a N k y hy := by
    obtain ⟨t,_,_,rfl⟩ := (D.mem_samples a N k y).mp hy
    rfl
  forward a N k x hx := by
    have h := hs _ _ hx
    obtain ⟨t,ht,hp,rfl⟩ := (D.levels_iff _ _ _).mp hx
    exact ⟨_,(D.mem_samples _ _ _ _).mpr ⟨t,ht,hp,rfl⟩,
      by rw [dist_comm]; exact D.sample_bound (a,t) k hp h⟩
  backward a N k y hy := by
    obtain ⟨t,ht,hp,rfl⟩ := (D.mem_samples _ _ _ _).mp hy
    have hx := (D.levels_iff a N _).mpr ⟨t,ht,hp,rfl⟩
    exact ⟨_,hx,D.sample_bound (a,t) k hp (hs _ _ hx)⟩

end LogModel
end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.LogModel.levels_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.LogModel.levels_finite,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.LogModel.levels_mono,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.LogModel.prim_samples,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.LogModel.sample_bound] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
