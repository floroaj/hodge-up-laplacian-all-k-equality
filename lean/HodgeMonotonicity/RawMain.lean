import HodgeMonotonicity.Exterior

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# The raw monotonicity theorem

Works on `Ext n`.  For `x` supported on subsets of size `e + 1`, `S` a set of `(e+1)`-subsets,
`T` a set of `(e+2)`-subsets whose `(e+1)`-subfaces all lie in `S` (downward closure):
if `∑_{τ ∈ S} (δ y)_τ² ≤ μ ‖y‖²` for every `y` supported on `e`-subsets, then
`∑_{σ ∈ T} (δ x)_σ² ≤ μ ‖x‖²`.
-/

open Finset

namespace HodgeMonotonicity

variable {n : ℕ}

/-- Weight `1` off `S` and `0` on `S`. -/
def wt (S : Finset (Finset (Fin n))) (τ : Finset (Fin n)) : ℝ := if τ ∈ S then 0 else 1

lemma wt_mul_self (S : Finset (Finset (Fin n))) (τ : Finset (Fin n)) :
    wt S τ * wt S τ = wt S τ := by unfold wt; split_ifs <;> simp

/-- Restriction of `x` to the complement of `S`. -/
def restr (S : Finset (Finset (Fin n))) (x : Ext n) : Ext n := fun τ => wt S τ * x τ

lemma Hom.restr {d : ℕ} {x : Ext n} (hx : Hom d x) (S : Finset (Finset (Fin n))) :
    Hom d (restr S x) := by
  intro s hs; show wt S s * x s = 0; rw [hx s hs, mul_zero]

lemma sum_split (S : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ) :
    ∑ τ, f τ = ∑ τ ∈ S, f τ + ∑ τ, wt S τ * f τ := by
  have h : ∀ τ, f τ = (if τ ∈ S then f τ else 0) + wt S τ * f τ := by
    intro τ; unfold wt; split_ifs <;> simp
  calc ∑ τ, f τ = ∑ τ, ((if τ ∈ S then f τ else 0) + wt S τ * f τ) :=
        Finset.sum_congr rfl (fun τ _ => h τ)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

lemma nsq_restr (S : Finset (Finset (Fin n))) (x : Ext n) :
    nsq (restr S x) = ∑ τ, wt S τ * x τ ^ 2 := by
  rw [nsq_eq]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have := wt_mul_self S τ
  show (wt S τ * x τ) ^ 2 = _
  nlinarith [this]

lemma ip_restr (S : Finset (Finset (Fin n))) (x y : Ext n) :
    ip (restr S x) y = ∑ τ, wt S τ * (x τ * y τ) := by
  unfold ip restr
  exact Finset.sum_congr rfl fun τ _ => by ring

lemma nsq_sub_nonneg (u v : Ext n) : 0 ≤ nsq u - 2 * ip u v + nsq v := by
  have : nsq u - 2 * ip u v + nsq v = ∑ s, (u s - v s) ^ 2 := by
    unfold nsq ip
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Step A: Hodge form of the hypothesis. -/
lemma stepA {e : ℕ} (S : Finset (Finset (Fin n))) (μ : ℝ)
    (H : ∀ y : Ext n, Hom e y → ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y)
    (y : Ext n) (hy : Hom e y) :
    ((n : ℝ) - μ) * nsq y ≤ ∑ τ, wt S τ * (cobd y τ) ^ 2 + nsq (bd y) := by
  have h1 := nsq_cobd_add_nsq_bd y
  have h2 := sum_split S (fun τ => (cobd y τ) ^ 2)
  have h3 := H y hy
  rw [nsq_eq (cobd y)] at h1
  nlinarith

/-- `Q`: contribution of `S`-complement faces. -/
noncomputable def Qsum (S : Finset (Finset (Fin n))) (x : Ext n) : ℝ :=
  ∑ τ, wt S τ * ∑ w, (contr w (cobd x) τ) ^ 2

/-- Step B: the signed-contraction identity. -/
lemma stepB (S : Finset (Finset (Fin n))) (x : Ext n) :
    ∑ w, ∑ τ, wt S τ * (cobd (contr w x) τ) ^ 2
      = Qsum S x - n * nsq (restr S x) + 2 * ip (restr S x) (cobd (bd x)) := by
  have h1 : ∀ w τ, cobd (contr w x) τ = x τ - contr w (cobd x) τ := by
    intro w τ; have := contr_cobd w x τ; linarith
  have h2 : ∀ τ, ∑ w, contr w (cobd x) τ = bd (cobd x) τ := fun τ => rfl
  have h3 : ∀ τ, bd (cobd x) τ = n * x τ - cobd (bd x) τ := fun τ => by
    have := hodge_op x τ; linarith
  have key : ∀ τ, ∑ w, (cobd (contr w x) τ) ^ 2
      = -(n * x τ ^ 2) + 2 * (x τ * cobd (bd x) τ) + ∑ w, (contr w (cobd x) τ) ^ 2 := by
    intro τ
    have e1 : ∀ w, (cobd (contr w x) τ) ^ 2
        = x τ ^ 2 - 2 * x τ * contr w (cobd x) τ + (contr w (cobd x) τ) ^ 2 := fun w => by
      rw [h1]; ring
    simp_rw [e1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h3]
    simp
    ring
  rw [Finset.sum_comm]
  have : ∀ τ, ∑ w, wt S τ * (cobd (contr w x) τ) ^ 2 = wt S τ * ∑ w, (cobd (contr w x) τ) ^ 2 :=
    fun τ => (Finset.mul_sum _ _ _).symm
  simp_rw [this, key, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold Qsum
  rw [nsq_restr, ip_restr, Finset.mul_sum, Finset.mul_sum]
  have e3 : ∑ τ, wt S τ * -(↑n * x τ ^ 2) = -∑ τ, ↑n * (wt S τ * x τ ^ 2) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun τ _ => by ring
  have e4 : ∑ τ, wt S τ * (2 * (x τ * cobd (bd x) τ)) = ∑ τ, 2 * (wt S τ * (x τ * cobd (bd x) τ)) :=
    Finset.sum_congr rfl fun τ _ => by ring
  rw [e3, e4]
  ring

/-- Number of facets of `σ` lying outside `S`. -/
def omegaN (S : Finset (Finset (Fin n))) (σ : Finset (Fin n)) : ℕ :=
  (σ.filter fun w => σ.erase w ∉ S).card

lemma omega_eq (S : Finset (Finset (Fin n))) (σ : Finset (Fin n)) :
    (∑ w, if w ∈ σ then wt S (σ.erase w) else 0) = (omegaN S σ : ℝ) := by
  unfold omegaN
  rw [Finset.natCast_card_filter, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold wt; by_cases h : σ.erase w ∈ S <;> simp [h]

/-- Step C: double counting `Q = ∑_σ ω(σ) (δx)_σ²`. -/
lemma stepC (S : Finset (Finset (Fin n))) (x : Ext n) :
    Qsum S x = ∑ σ, (omegaN S σ : ℝ) * (cobd x σ) ^ 2 := by
  have h1 : ∀ w, ∑ τ, wt S τ * (contr w (cobd x) τ) ^ 2
      = ∑ σ, (if w ∈ σ then wt S (σ.erase w) * (cobd x σ) ^ 2 else 0) := by
    intro w
    rw [sum_mem_eq w (fun σ => wt S (σ.erase w) * (cobd x σ) ^ 2)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hw : w ∈ τ
    · simp [contr_apply, hw]
    · simp only [contr_apply, hw, ite_false, not_false_eq_true, ite_true, Finset.erase_insert hw]
      rw [mul_pow, insertSign_sq]; ring
  unfold Qsum
  calc ∑ τ, wt S τ * ∑ w, (contr w (cobd x) τ) ^ 2
      = ∑ τ, ∑ w, wt S τ * (contr w (cobd x) τ) ^ 2 := by simp_rw [Finset.mul_sum]
    _ = ∑ w, ∑ τ, wt S τ * (contr w (cobd x) τ) ^ 2 := Finset.sum_comm
    _ = ∑ w, ∑ σ, (if w ∈ σ then wt S (σ.erase w) * (cobd x σ) ^ 2 else 0) :=
        Finset.sum_congr rfl fun w _ => h1 w
    _ = ∑ σ, ∑ w, (if w ∈ σ then wt S (σ.erase w) * (cobd x σ) ^ 2 else 0) := Finset.sum_comm
    _ = ∑ σ, (omegaN S σ : ℝ) * (cobd x σ) ^ 2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← omega_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-- Step D: the pointwise nonnegativity. -/
lemma stepD {e : ℕ} (S T : Finset (Finset (Fin n)))
    (hT : ∀ σ ∈ T, ∀ τ : Finset (Fin n), τ ⊆ σ → τ.card = e + 1 → τ ∈ S)
    (x : Ext n) (hx : Hom (e + 1) x) (σ : Finset (Fin n)) :
    0 ≤ ((e : ℝ) + 1) * (wt T σ * (cobd x σ) ^ 2) - (omegaN S σ : ℝ) * (cobd x σ) ^ 2
      + (cobd (restr S x) σ) ^ 2 := by
  by_cases hc : σ.card = e + 2
  · by_cases hσ : σ ∈ T
    · have hω : omegaN S σ = 0 := by
        unfold omegaN
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw
        have := hT σ hσ (σ.erase w) (Finset.erase_subset _ _)
          (by rw [Finset.card_erase_of_mem hw, hc]; rfl)
        simpa using this
      have hwt : wt T σ = 0 := by simp [wt, hσ]
      rw [hω, hwt]; simp; positivity
    · have hwt : wt T σ = 1 := by simp [wt, hσ]
      have hle : omegaN S σ ≤ σ.card := Finset.card_filter_le _ _
      by_cases hlt : omegaN S σ ≤ e + 1
      · have : ((omegaN S σ : ℕ) : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast hlt
        rw [hwt]
        nlinarith [sq_nonneg (cobd x σ), sq_nonneg (cobd (restr S x) σ)]
      · have heq : omegaN S σ = σ.card := by omega
        have hall : σ.filter (fun w => σ.erase w ∉ S) = σ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by unfold omegaN at heq; omega)
        have hcob : cobd (restr S x) σ = cobd x σ := by
          unfold cobd
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [wedge_apply, wedge_apply]
          by_cases hw : w ∈ σ
          · have hmem : w ∈ σ.filter (fun w => σ.erase w ∉ S) := by rw [hall]; exact hw
            have hn : σ.erase w ∉ S := (Finset.mem_filter.mp hmem).2
            simp [restr, wt, hn, hw]
          · simp [hw]
        rw [hcob, hwt, heq, hc]
        push_cast
        exact le_of_eq (by ring)
  · have h1 : cobd x σ = 0 := hx.cobd σ hc
    have h2 : cobd (restr S x) σ = 0 := (hx.restr S).cobd σ hc
    rw [h1, h2]; simp

lemma nsq_neg (f : Ext n) : nsq (-f) = nsq f := by
  rw [nsq_eq, nsq_eq]; simp

/-- **Raw Rayleigh monotonicity.** -/
theorem raw_main {e : ℕ} (S T : Finset (Finset (Fin n)))
    (hT : ∀ σ ∈ T, ∀ τ : Finset (Fin n), τ ⊆ σ → τ.card = e + 1 → τ ∈ S)
    (μ : ℝ) (H : ∀ y : Ext n, Hom e y → ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y)
    (x : Ext n) (hx : Hom (e + 1) x) :
    ∑ σ ∈ T, (cobd x σ) ^ 2 ≤ μ * nsq x := by
  have hA : ∀ w, ((n : ℝ) - μ) * nsq (contr w x)
      ≤ ∑ τ, wt S τ * (cobd (contr w x) τ) ^ 2 + nsq (contr w (bd x)) := by
    intro w
    have := stepA S μ H (contr w x) (hx.contr w)
    rwa [bd_contr, nsq_neg] at this
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin n))) => hA w)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_nsq_contr, sum_nsq_contr, hx.sum_card,
    (hx.bd).sum_card] at hsum
  push_cast at hsum
  have hB := stepB S x
  have hC := stepC S x
  have hD : 0 ≤ ((e : ℝ) + 1) * ∑ σ, wt T σ * (cobd x σ) ^ 2 - Qsum S x
      + nsq (cobd (restr S x)) := by
    have := Finset.sum_nonneg (fun σ (_ : σ ∈ (Finset.univ : Finset (Finset (Fin n)))) =>
      stepD S T hT x hx σ)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← nsq_eq] at this
    rw [hC]; exact this
  have hsp := sum_split T (fun σ => (cobd x σ) ^ 2)
  have hsp' : nsq (cobd x) = ∑ σ ∈ T, (cobd x σ) ^ 2 + ∑ σ, wt T σ * (cobd x σ) ^ 2 := by
    rw [nsq_eq]; exact hsp
  have hH1 := nsq_cobd_add_nsq_bd x
  have hH2 := nsq_cobd_add_nsq_bd (restr S x)
  have hip : ip (restr S x) (cobd (bd x)) = ip (bd x) (bd (restr S x)) := by
    rw [ip_comm, ip_cobd]
  have hnn := nsq_sub_nonneg (bd x) (bd (restr S x))
  have hxn : 0 ≤ nsq x := nsq_nonneg x
  have key : 0 ≤ ((e : ℝ) + 1) * (∑ σ, wt T σ * (cobd x σ) ^ 2 + nsq (bd x)
      - ((n : ℝ) - μ) * nsq x) := by
    rw [hip] at hB
    nlinarith
  have key2 : 0 ≤ ∑ σ, wt T σ * (cobd x σ) ^ 2 + nsq (bd x) - ((n : ℝ) - μ) * nsq x := by
    have hpos : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    exact (mul_nonneg_iff_of_pos_left hpos).mp key
  nlinarith

/-! ### Explicit surplus identity -/

/-- The pointwise nonnegative surplus attached to a face `σ` (cf. Step D). -/
noncomputable def sigmaSurplus (e : ℕ) (S T : Finset (Finset (Fin n))) (x : Ext n)
    (σ : Finset (Fin n)) : ℝ :=
  ((e : ℝ) + 1) * (wt T σ * (cobd x σ) ^ 2) - (omegaN S σ : ℝ) * (cobd x σ) ^ 2
    + (cobd (restr S x) σ) ^ 2

/-- The slack in the hypothesis for a test chain `y`. -/
noncomputable def contrSlack (S : Finset (Finset (Fin n))) (μ : ℝ) (y : Ext n) : ℝ :=
  ∑ τ, wt S τ * (cobd y τ) ^ 2 + nsq (bd y) - ((n : ℝ) - μ) * nsq y

lemma sigmaSurplus_nonneg {e : ℕ} (S T : Finset (Finset (Fin n)))
    (hT : ∀ σ ∈ T, ∀ τ : Finset (Fin n), τ ⊆ σ → τ.card = e + 1 → τ ∈ S)
    (x : Ext n) (hx : Hom (e + 1) x) (σ : Finset (Fin n)) : 0 ≤ sigmaSurplus e S T x σ :=
  stepD S T hT x hx σ

lemma contrSlack_nonneg {e : ℕ} (S : Finset (Finset (Fin n))) (μ : ℝ)
    (H : ∀ y : Ext n, Hom e y → ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y) (y : Ext n)
    (hy : Hom e y) : 0 ≤ contrSlack S μ y := by
  have := stepA S μ H y hy
  unfold contrSlack; linarith

lemma bd_sub (f g : Ext n) : bd (fun s => f s - g s) = fun s => bd f s - bd g s := by
  funext s
  unfold bd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [contr_apply]
  split_ifs <;> ring

/-- **Exact surplus identity** (an equality; nonnegativity of each summand is given by
`sigmaSurplus_nonneg`, `contrSlack_nonneg`, `nsq_sub_nonneg`). -/
theorem raw_surplus {e : ℕ} (S T : Finset (Finset (Fin n))) (μ : ℝ)
    (x : Ext n) (hx : Hom (e + 1) x) :
    ((e : ℝ) + 1) * (∑ σ, wt T σ * (cobd x σ) ^ 2 + nsq (bd x) - ((n : ℝ) - μ) * nsq x)
      = (nsq (bd x) - 2 * ip (bd x) (bd (restr S x)) + nsq (bd (restr S x)))
        + ∑ σ, sigmaSurplus e S T x σ + ∑ w, contrSlack S μ (contr w x) := by
  have E1 : ∑ w, contrSlack S μ (contr w x)
      = ∑ w, ∑ τ, wt S τ * (cobd (contr w x) τ) ^ 2 + (e : ℝ) * nsq (bd x)
        - ((n : ℝ) - μ) * (((e : ℝ) + 1) * nsq x) := by
    unfold contrSlack
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ w, nsq (bd (contr w x)) = (e : ℝ) * nsq (bd x) := by
      have : ∀ w, nsq (bd (contr w x)) = nsq (contr w (bd x)) := fun w => by
        rw [bd_contr, nsq_neg]
      simp_rw [this]
      rw [sum_nsq_contr, (hx.bd).sum_card]
    have h2 : ∑ w, nsq (contr w x) = ((e : ℝ) + 1) * nsq x := by
      rw [sum_nsq_contr, hx.sum_card]; push_cast; ring
    rw [h1, h2]
  have E2 := stepB S x
  have hip : ip (restr S x) (cobd (bd x)) = ip (bd x) (bd (restr S x)) := by
    rw [ip_comm, ip_cobd]
  have E3 : ∑ σ, sigmaSurplus e S T x σ
      = ((e : ℝ) + 1) * ∑ σ, wt T σ * (cobd x σ) ^ 2 - Qsum S x + nsq (cobd (restr S x)) := by
    unfold sigmaSurplus
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← nsq_eq, stepC]
  have E4 := nsq_cobd_add_nsq_bd (restr S x)
  rw [hip] at E2
  rw [E1, E3]
  nlinarith [E2, E4]

end HodgeMonotonicity
