import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerClean

/-! A finite, noncyclic chain with one bucket per layer. Every s consecutive
compartments share an endpoint for the corresponding layer residue. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset Fin.NatCast

variable {s J R n B : ℕ} [NeZero s]

def offset (a : ℕ) (r : Fin s) : Fin s := r - (a : Fin s)

def endpoint (a : ℕ) (r : Fin s) := a + (offset a r).val

theorem endpoint_mod (a : ℕ) (r : Fin s) : endpoint a r % s = r.val := by
  rw [← Fin.val_natCast]
  rw [endpoint, Nat.cast_add,Fin.cast_val_eq_self,offset,add_comm,sub_add_cancel]

def band (a : Fin (J*s)) (r : Fin s) : Fin (J+1) :=
  ⟨endpoint a.val r / s, (Nat.div_lt_iff_lt_mul (NeZero.pos s)).mpr (by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add a.isLt (offset a.val r).isLt)⟩

theorem band_eq {a b : Fin (J*s)} {r : Fin s} :
    band a r = band b r ↔ endpoint a.val r = endpoint b.val r := by
  constructor
  · intro h
    have hd : endpoint a.val r / s = endpoint b.val r / s := congrArg Fin.val h
    have ha := Nat.mod_add_div (endpoint a.val r) s
    have hb := Nat.mod_add_div (endpoint b.val r) s
    rw [endpoint_mod,hd] at ha
    rw [endpoint_mod] at hb
    exact ha.symm.trans hb
  · intro h
    exact Fin.ext (by simp [band,h])

def residue (j : Fin (R*s)) : Fin s := (finProdFinEquiv.symm j).2

def chainRow (g : Fin n → Fin (J*s)) (i : Fin n) (j : Fin (R*s)) (a : Fin B) :
    Fin ((R*s)*((J+1)*B)) :=
  finProdFinEquiv (j,finProdFinEquiv (band (g i) (residue j),a))

def sameBand (g : Fin n → Fin (J*s)) (i k : Fin n) (j : Fin (R*s)) : Prop :=
  endpoint (g i).val (residue j) = endpoint (g k).val (residue j)

theorem chain_groups (g : Fin n → Fin (J*s)) :
    Groups (chainRow (B := B) (R := R) g) (sameBand g) := by
  intro i k j l a b
  simp only [chainRow,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,h,h'⟩
    exact ⟨rfl,h',band_eq.mp h⟩
  · rintro ⟨rfl,h,h'⟩
    exact ⟨rfl,band_eq.mpr h',h⟩

theorem offset_sum (a : ℕ) (f : Fin s → ℝ) :
    (∑ j : Fin (R*s), f (offset a (residue j))) = R*∑ u, f u := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := R) (n := s)), Fintype.sum_prod_type]
  simp only [residue,Equiv.symm_apply_apply]
  have he : (∑ j : Fin s, f (offset a j)) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.subRight (a:Fin s)) f
  simp [he]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``chain_groups,``offset_sum] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
