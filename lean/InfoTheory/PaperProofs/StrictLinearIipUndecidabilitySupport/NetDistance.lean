import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.InnerHausdorff

/-! A primitive recursive exact test for coverage of one finite rational net by another. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open InfoTheory.Problems.LinearInformationInequalityDecidability

abbrev Point := RationalEntropyCode

def below (k m : ℕ) (x y : Point) : Bool :=
  let X := SignedCode.scale (y.2+1) (x.1.atMask m)
  let Y := SignedCode.scale (x.2+1) (y.1.atMask m)
  decide ((k+1) * (X.1 + Y.2) < (k+1) * (X.2 + Y.1) + (x.2+1) * (y.2+1))

variable {α : Type} [Primcodable α]

theorem prim_below {k m : α → ℕ} {x y : α → Point} (hk : Primrec k) (hm : Primrec m)
    (hx : Primrec x) (hy : Primrec y) : Primrec fun a => below (k a) (m a) (x a) (y a) := by
  have hd := Primrec.succ.comp (Primrec.snd.comp hx)
  have he := Primrec.succ.comp (Primrec.snd.comp hy)
  have hX := SignedCode.prim_scale.comp he (IneqCode.prim_atMask.comp (Primrec.fst.comp hx) hm)
  have hY := SignedCode.prim_scale.comp hd (IneqCode.prim_atMask.comp (Primrec.fst.comp hy) hm)
  have hK := Primrec.succ.comp hk
  exact Primrec.nat_lt.decide.comp (Primrec.nat_mul.comp hK
      (Primrec.nat_add.comp (Primrec.fst.comp hX) (Primrec.snd.comp hY)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hK
      (Primrec.nat_add.comp (Primrec.snd.comp hX) (Primrec.fst.comp hY)))
      (Primrec.nat_mul.comp hd he))

private theorem value_mask (a : ℕ) (v : Point) (m : Fin (2^(a+1))) :
    codePoint a v (maskSubset (a+1) m.val) =
      ((v.1.atMask m.val).value : ℝ) / (v.2+1 : ℕ) := by
  let e : Fin (2 ^ (a+1)) ≃ Finset (Fin (a+1)) :=
    Equiv.ofBijective _ (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  change ((v.2 + 1 : ℕ) : ℝ)⁻¹ * ((IneqCode.coefficients (a, v.1.2)
      (e.symm (e m))) : ℝ) = _
  rw [e.symm_apply_apply, div_eq_inv_mul]
  rfl

theorem below_iff (a k : ℕ) (x y : Point) (m : Fin (2^(a+1))) :
    below k m.val x y = true ↔
      codePoint a x (maskSubset (a+1) m.val) - codePoint a y (maskSubset (a+1) m.val)
        < 1 / ((k+1 : ℕ) : ℝ) := by
  rw [value_mask, value_mask]
  rw [below]
  rw [decide_eq_true_eq]
  simp only [SignedCode.scale, SignedCode.value, Int.cast_sub,
    Int.cast_natCast]
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

def nearby (a k : ℕ) (x y : Point) : Bool :=
  (List.range (2 ^ (a+1))).all fun m => below k m x y && below k m y x

theorem prim_nearby {a k : α → ℕ} {x y : α → Point} (ha : Primrec a) (hk : Primrec k)
    (hx : Primrec x) (hy : Primrec y) : Primrec fun z => nearby (a z) (k z) (x z) (y z) :=
  Primrec.list_all (Primrec.list_range.comp (prim_pow2.comp (Primrec.succ.comp ha)))
    (Primrec.and.comp (prim_below (hk.comp Primrec.fst) Primrec.snd
      (hx.comp Primrec.fst) (hy.comp Primrec.fst))
      (prim_below (hk.comp Primrec.fst) Primrec.snd
        (hy.comp Primrec.fst) (hx.comp Primrec.fst))).to₂

theorem nearby_iff (a k : ℕ) (x y : Point) :
    nearby a k x y = true ↔ dist (codePoint a x) (codePoint a y) < 1 / ((k+1 : ℕ) : ℝ) := by
  rw [dist_pi_lt_iff (by positivity)]
  simp only [nearby, List.all_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · intro h S
    obtain ⟨m, rfl⟩ := (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
      (a+1)).2 S
    have hu := (below_iff a k x y m).mp (h m m.isLt).1
    have hl := (below_iff a k y x m).mp (h m m.isLt).2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hl], hu⟩
  · intro h m hm
    have hr := h (maskSubset (a+1) m)
    rw [Real.dist_eq, abs_lt] at hr
    exact ⟨(below_iff a k x y ⟨m,hm⟩).mpr hr.2, (below_iff a k y x ⟨m,hm⟩).mpr
      (by dsimp; linarith only [hr.1])⟩

def covers (a k : ℕ) (xs ys : List Point) : Bool :=
  xs.all fun x => ys.any fun y => nearby a k x y

theorem prim_covers {a k : α → ℕ} {xs ys : α → List Point} (ha : Primrec a)
    (hk : Primrec k) (hx : Primrec xs) (hy : Primrec ys) :
    Primrec fun z => covers (a z) (k z) (xs z) (ys z) := by
  have h : Primrec₂ (fun (p : α × Point) (y : Point) => nearby (a p.1) (k p.1) p.2 y) :=
    (prim_nearby (ha.comp (Primrec.fst.comp Primrec.fst))
      (hk.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.list_all hx (Primrec.list_any (hy.comp Primrec.fst) h).to₂

theorem covers_iff (a k : ℕ) (xs ys : List Point) :
    covers a k xs ys = true ↔ ∀ x ∈ xs, ∃ y ∈ ys,
      dist (codePoint a x) (codePoint a y) < 1 / ((k+1 : ℕ) : ℝ) := by
  simp [covers, nearby_iff]

end Cutoff
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_covers,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.covers_iff] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
