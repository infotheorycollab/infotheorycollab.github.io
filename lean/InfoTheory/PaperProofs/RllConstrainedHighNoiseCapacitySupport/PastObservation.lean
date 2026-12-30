import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CapacityConverse

/-! The law of the present input and past outputs, under the actual
memoryless channel and a stationary family of input marginals. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {B : Type} [Fintype B] (W : DMC Bool B) (S : StationaryInput)

def inputPast (n : ℕ) : ProbDist (Bool × (Fin n → B)) :=
  ((dmcPrecomp (W.power n) (front n)).joint (S.law (n+1))).map
    (Prod.map (fun x => x (Fin.last n)) id)

lemma inputPast_test (n : ℕ) (f : Bool × (Fin n → B) → ℝ) :
    av (inputPast W S n) f = av (S.law (n+1)) (fun x =>
      av (dmcRow (W.power n) (front n x)) (fun y => f (x (Fin.last n), y))) := by
  unfold inputPast av
  rw [← sum_pmf_mul_comp, Fintype.sum_prod_type]
  simp only [DMC.joint, dmcPrecomp, dmcRow, Prod.map_apply, id_eq, mul_assoc, mul_sum]

lemma inputPast_snd (n : ℕ) :
    (inputPast W S n).snd = ((W.power n).joint (S.law n)).snd := by
  have h : (S.law (n+1)).map (front n) = S.law n := by
    have e : (fun x : Words (n+1) => fun j : Fin n => bitAt (0+j.val) x) = front n := by
      funext x j
      simp [front, bitAt, show j.val < n+1 by omega]
      rfl
    exact e ▸ S.window (n+1) 0 n (by omega)
  unfold inputPast
  rw [← map_snd_eq_snd, map_comp_eq]
  change (((dmcPrecomp (W.power n) (front n)).joint (S.law (n+1))).map Prod.snd) = _
  rw [map_snd_eq_snd, ← h]
  apply probDist_eq_of_pmf
  intro y
  exact sum_pmf_mul_comp _ (front n) (fun x => (W.power n).trans x y)

def forgetFirst (n : ℕ) (y : Fin (n+1) → B) := fun i : Fin n => y i.succ

lemma power_forget (n : ℕ) (x : Words (n+1)) :
    (dmcRow (W.power (n+1)) x).map (forgetFirst n) =
      dmcRow (W.power n) (back n x) := by
  apply probDist_eq_of_pmf
  intro y
  exact product_read_pmf (fun i => dmcRow W (x i)) Fin.succ (fun _ _ h => Fin.succ_inj.mp h)
    (forgetFirst n) id Function.injective_id (fun _ _ => rfl) y

lemma inputPast_back (n : ℕ) :
    (inputPast W S (n+1)).map (Prod.map id (forgetFirst n)) = inputPast W S n := by
  have h : (S.law (n+2)).map (back (n+1)) = S.law (n+1) := by
    have e : (fun x : Words (n+2) => fun j : Fin (n+1) => bitAt (1+j.val) x) = back (n+1) := by
      funext x j
      simp [back, bitAt, Nat.add_comm 1, show j.val+1 < n+2 by omega]
      rfl
    exact e ▸ S.window (n+2) 1 (n+1) (by omega)
  apply av_ext
  intro f
  let g := Prod.map (id : Bool → Bool) (forgetFirst (B := B) n)
  rw [show av ((inputPast W S (n+1)).map g) f = av (inputPast W S (n+1)) (f ∘ g)
    from (sum_pmf_mul_comp _ g f).symm, inputPast_test, inputPast_test, ← h]
  unfold av
  rw [← sum_pmf_mul_comp]
  refine sum_congr rfl fun x _ => ?_
  have e := power_forget W n (front (n+1) x)
  change _ = dmcRow (W.power n) (front n (back (n+1) x)) at e
  rw [← e, ← sum_pmf_mul_comp]
  rfl

theorem inputPast_anti : Antitone (fun n => condEntropy (inputPast W S n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := condEntropy_le_map_right (inputPast W S (n+1)) (forgetFirst n)
  rw [inputPast_back] at h
  exact h

end
run_cmd do
  for result in #[``inputPast_test, ``inputPast_snd, ``power_forget, ``inputPast_back,
      ``inputPast_anti] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
