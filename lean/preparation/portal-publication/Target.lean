import Mathlib

def wishpool_target_prop : Prop := (
let G (n : ℕ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) :=
  { Adj := fun x y => dist x y = 1
    symm.symm x y := by simp [dist_comm] }
∃ c : ℝ, 1 < c ∧
  Filter.Tendsto
    (fun n : ℕ => Real.rpow ((G n).chromaticNumber.toNat : ℝ) (1 / (n : ℝ)))
    Filter.atTop (nhds c)
)
