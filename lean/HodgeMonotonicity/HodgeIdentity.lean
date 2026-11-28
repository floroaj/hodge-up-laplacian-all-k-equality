import HodgeMonotonicity.Basic

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# The Full-Simplex Hodge Identity

For **all** `n j : ℕ` and all `z : Chain n j`:
`upQuad n j (fullFaces n j) z + downQuad n j z = n * normSq z`.
-/

open Finset

namespace HodgeMonotonicity

variable {n : ℕ}

lemma upQuad_full_eq_nsq {j : ℕ} (z : Chain n j) :
    upQuad n j (fullFaces n j) z = nsq (cobd z.ext) := by
  rw [upQuad_eq, nsq_eq, sum_face (j := j + 1) (fun s => cobd z.ext s ^ 2)
    (fun s hs => by simp [z.hom.cobd s hs])]
  rfl

/-- **Full-Simplex Hodge Identity**, valid for every `n` and every `j`. -/
theorem hodge_identity (n j : ℕ) (z : Chain n j) :
    upQuad n j (fullFaces n j) z + downQuad n j z = (n : ℝ) * normSq z := by
  rw [upQuad_full_eq_nsq, downQuad_eq, normSq_eq_nsq]
  exact nsq_cobd_add_nsq_bd z.ext

end HodgeMonotonicity
