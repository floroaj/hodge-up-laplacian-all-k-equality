module
public import Mathlib

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Exterior-algebra layer

All chains live in `Ext n := Finset (Fin n) → ℝ` (functions on *all* subsets).  The
wedge/contraction operators `e_w`, `ι_w` satisfy the canonical anticommutation relations, and
`δ = ∑ e_w`, `∂ = ∑ ι_w` are transposes of each other.  The Hodge identity for the full simplex
`‖δx‖² + ‖∂x‖² = n ‖x‖²` then follows from `{ι_v, e_w} = δ_{vw}`.
-/

open Finset

namespace HodgeMonotonicity

variable {n : ℕ}

/-- Functions on all subsets of `Fin n`. -/
abbrev Ext (n : ℕ) := Finset (Fin n) → ℝ

/-- Insertion sign `ε(v, g) = (-1)^{#{u ∈ g | u < v}}`. -/
def insertSign (v : Fin n) (g : Finset (Fin n)) : ℝ := (-1 : ℝ) ^ (g.filter (· < v)).card

lemma insertSign_mul_self (v : Fin n) (g : Finset (Fin n)) :
    insertSign v g * insertSign v g = 1 := by
  unfold insertSign
  rw [← mul_pow]; simp

lemma insertSign_sq (v : Fin n) (g : Finset (Fin n)) : insertSign v g ^ 2 = 1 := by
  rw [sq]; exact insertSign_mul_self v g

lemma insertSign_insert {u w : Fin n} {g : Finset (Fin n)} (hu : u ∉ g) :
    insertSign w (insert u g) = insertSign w g * (if u < w then -1 else 1) := by
  unfold insertSign
  rw [Finset.filter_insert]
  by_cases h : u < w
  · have : u ∉ g.filter (· < w) := fun hh => hu (Finset.mem_filter.mp hh).1
    simp [h, Finset.card_insert_of_notMem this, pow_succ]
  · simp [h]

/-- Anticommutation of insertion signs. -/
lemma insertSign_anticomm {v w : Fin n} {s : Finset (Fin n)} (hvw : v ≠ w) (hv : v ∉ s)
    (hw : w ∉ s) :
    insertSign v s * insertSign w (insert v s) = - (insertSign w s * insertSign v (insert w s)) := by
  rw [insertSign_insert hv, insertSign_insert hw]
  rcases lt_or_gt_of_ne hvw with h | h
  · simp [h, not_lt.mpr h.le]; ring
  · simp [h, not_lt.mpr h.le]; ring

lemma insertSign_cross {v w : Fin n} {t : Finset (Fin n)} (hvw : v ≠ w) (hv : v ∉ t)
    (hw : w ∉ t) :
    insertSign v (insert w t) * insertSign w (insert v t) = - (insertSign v t * insertSign w t) := by
  rw [insertSign_insert hw, insertSign_insert hv]
  rcases lt_or_gt_of_ne hvw with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

/-- Wedge with `e_w`. -/
def wedge (w : Fin n) (x : Ext n) : Ext n :=
  fun s => if w ∈ s then insertSign w (s.erase w) * x (s.erase w) else 0

/-- Contraction `ι_w`. -/
def contr (w : Fin n) (x : Ext n) : Ext n :=
  fun s => if w ∈ s then 0 else insertSign w s * x (insert w s)

/-- Coboundary `δ = ∑ e_w`. -/
def cobd (x : Ext n) : Ext n := fun s => ∑ w, wedge w x s

/-- Boundary `∂ = ∑ ι_w`. -/
def bd (x : Ext n) : Ext n := fun s => ∑ w, contr w x s

/-- Inner product on `Ext n`. -/
def ip (x y : Ext n) : ℝ := ∑ s, x s * y s

/-- Squared norm on `Ext n`. -/
def nsq (x : Ext n) : ℝ := ip x x

lemma ip_comm (x y : Ext n) : ip x y = ip y x := by
  unfold ip; exact Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma nsq_nonneg (x : Ext n) : 0 ≤ nsq x :=
  by unfold nsq ip; exact Finset.sum_nonneg fun s _ => mul_self_nonneg (x s)

lemma nsq_eq (x : Ext n) : nsq x = ∑ s, x s ^ 2 := by
  unfold nsq ip; exact Finset.sum_congr rfl fun s _ => (sq _).symm

lemma sum_mem_eq (w : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ s, (if w ∈ s then f s else 0) = ∑ t, (if w ∉ t then f (insert w t) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun s => s.erase w) (fun t => insert w t)
  · intro a ha; simp at ha ⊢
  · intro a ha; simp at ha ⊢
  · intro a ha; simp at ha ⊢; exact ha
  · intro a ha; simp at ha ⊢; exact ha
  · intro a ha; simp at ha ⊢; rw [Finset.insert_eq_of_mem ha]

lemma ip_wedge (w : Fin n) (x y : Ext n) : ip (wedge w x) y = ip x (contr w y) := by
  unfold ip wedge contr
  have h1 : ∀ s : Finset (Fin n), (if w ∈ s then insertSign w (s.erase w) * x (s.erase w) else 0) * y s
      = if w ∈ s then insertSign w (s.erase w) * x (s.erase w) * y s else 0 := by
    intro s; split_ifs <;> simp
  simp_rw [h1]
  rw [sum_mem_eq w (fun s => insertSign w (s.erase w) * x (s.erase w) * y s)]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : w ∈ t
  · simp [h]
  · simp [h, Finset.erase_insert h]; ring

lemma ip_cobd (x y : Ext n) : ip (cobd x) y = ip x (bd y) := by
  have h1 : ip (cobd x) y = ∑ w, ip (wedge w x) y := by
    unfold ip cobd
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ip x (bd y) = ∑ w, ip x (contr w y) := by
    unfold ip bd
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun w _ => ip_wedge w x y


/-! ### Canonical anticommutation relations -/

lemma contr_contr_anticomm (v w : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    contr v (contr w x) s + contr w (contr v x) s = 0 := by
  by_cases hvw : v = w
  · subst hvw; simp [contr]
  · by_cases hv : v ∈ s
    · simp [contr, hv, hvw]
    · by_cases hw : w ∈ s
      · simp [contr, hw]
      · have hvw' : v ≠ w := hvw
        simp only [contr, hv, hw, if_false, Finset.mem_insert, hvw, hvw'.symm, or_self]
        rw [Finset.insert_comm w v s]
        have := insertSign_anticomm hvw' hv hw
        have e : insertSign v s * (insertSign w (insert v s) * x (insert v (insert w s)))
            + insertSign w s * (insertSign v (insert w s) * x (insert v (insert w s))) = 0 := by
          rw [← mul_assoc, ← mul_assoc, ← add_mul, this]; ring
        simpa using e

lemma contr_wedge_anticomm (v w : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    contr v (wedge w x) s + wedge w (contr v x) s = if v = w then x s else 0 := by
  by_cases hvw : v = w
  · subst hvw
    by_cases hv : v ∈ s
    · simp only [contr, wedge, hv, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        ite_false, ite_true, zero_add]
      have := insertSign_mul_self v (s.erase v)
      rw [Finset.insert_erase hv]
      rw [← mul_assoc, this, one_mul]
    · simp only [contr, wedge, hv, ite_false, Finset.mem_insert, true_or, ite_true,
        Finset.erase_insert hv, add_zero]
      have := insertSign_mul_self v s
      rw [← mul_assoc, this, one_mul]
  · have hv' : v ≠ w := hvw
    by_cases hv : v ∈ s
    · by_cases hw : w ∈ s
      · simp [contr, wedge, hv, hw, hvw]
      · simp [contr, wedge, hv, hw, hvw]
    · by_cases hw : w ∈ s
      · obtain ⟨t, hwt, rfl⟩ : ∃ t, w ∉ t ∧ s = insert w t :=
          ⟨s.erase w, by simp, (Finset.insert_erase hw).symm⟩
        have hvt : v ∉ t := fun h => hv (Finset.mem_insert_of_mem h)
        have key := insertSign_anticomm hv' hvt hwt
        have e1 : (insert v (insert w t)).erase w = insert v t := by
          rw [Finset.erase_insert_of_ne hv', Finset.erase_insert hwt]
        simp only [contr, wedge, hv, hvw, ite_false, ite_true, Finset.mem_insert, true_or,
          or_true, Finset.erase_insert hwt, e1, hvt, or_false]
        have h2 : insertSign v (insert w t) * insertSign w (insert v t)
              + insertSign w t * insertSign v t = 0 := by
          have := insertSign_cross hv' hvt hwt
          linarith [this, mul_comm (insertSign w t) (insertSign v t)]
        calc _ = (insertSign v (insert w t) * insertSign w (insert v t)
              + insertSign w t * insertSign v t) * x (insert v t) := by ring
          _ = 0 := by rw [h2]; ring
      · simp [contr, wedge, hv, hw, hvw]
        intro h; exact absurd h.symm hvw

/-! ### Operator identities -/

lemma contr_apply (v : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    contr v x s = if v ∈ s then 0 else insertSign v s * x (insert v s) := rfl

lemma wedge_apply (w : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    wedge w x s = if w ∈ s then insertSign w (s.erase w) * x (s.erase w) else 0 := rfl

lemma contr_bd_apply (v : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    contr v (bd x) s = ∑ w, contr v (contr w x) s := by
  rw [contr_apply]; unfold bd; split_ifs
  · simp [contr_apply, ‹v ∈ s›]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [contr_apply v (contr w x) s, if_neg ‹v ∉ s›]

lemma contr_cobd_apply (v : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    contr v (cobd x) s = ∑ w, contr v (wedge w x) s := by
  rw [contr_apply]; unfold cobd; split_ifs
  · simp [contr_apply, ‹v ∈ s›]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [contr_apply v (wedge w x) s, if_neg ‹v ∉ s›]

lemma wedge_bd_apply (w : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    wedge w (bd x) s = ∑ v, wedge w (contr v x) s := by
  rw [wedge_apply]; unfold bd; split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [wedge_apply w (contr v x) s, if_pos ‹w ∈ s›]
  · simp [wedge_apply, ‹w ∉ s›]

lemma bd_bd (x : Ext n) : bd (bd x) = 0 := by
  funext s
  have h : ∀ v w, contr v (contr w x) s = - contr w (contr v x) s := fun v w => by
    linarith [contr_contr_anticomm v w x s]
  have e : bd (bd x) s = ∑ v, ∑ w, contr v (contr w x) s := by
    show ∑ v, contr v (bd x) s = _
    exact Finset.sum_congr rfl fun v _ => contr_bd_apply v x s
  have e2 : ∑ v, ∑ w, contr v (contr w x) s = - ∑ v, ∑ w, contr v (contr w x) s := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => h w v
  show bd (bd x) s = 0
  rw [e]; linarith

lemma hodge_op (x : Ext n) (s : Finset (Fin n)) :
    bd (cobd x) s + cobd (bd x) s = n * x s := by
  have e1 : bd (cobd x) s = ∑ v, ∑ w, contr v (wedge w x) s :=
    Finset.sum_congr rfl fun v _ => contr_cobd_apply v x s
  have e2 : cobd (bd x) s = ∑ v, ∑ w, wedge w (contr v x) s := by
    calc cobd (bd x) s = ∑ w, ∑ v, wedge w (contr v x) s :=
          Finset.sum_congr rfl fun w _ => wedge_bd_apply w x s
      _ = _ := Finset.sum_comm
  rw [e1, e2, ← Finset.sum_add_distrib]
  have : ∀ v, ∑ w, contr v (wedge w x) s + ∑ w, wedge w (contr v x) s = x s := by
    intro v
    rw [← Finset.sum_add_distrib]
    simp_rw [contr_wedge_anticomm]
    simp
  simp [this]

lemma nsq_cobd_add_nsq_bd (x : Ext n) : nsq (cobd x) + nsq (bd x) = n * nsq x := by
  have h1 : nsq (cobd x) = ip x (bd (cobd x)) := ip_cobd x (cobd x)
  have h2 : nsq (bd x) = ip x (cobd (bd x)) := by
    unfold nsq; rw [← ip_cobd (bd x) x]; exact ip_comm _ _
  rw [h1, h2]
  unfold ip
  rw [← Finset.sum_add_distrib, nsq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := hodge_op x s
  calc x s * bd (cobd x) s + x s * cobd (bd x) s = x s * (bd (cobd x) s + cobd (bd x) s) := by ring
    _ = _ := by rw [this]; ring

lemma cobd_cobd (x : Ext n) : cobd (cobd x) = 0 := by
  have h : ∀ y, ip (cobd (cobd x)) y = 0 := by
    intro y
    rw [ip_cobd, ip_cobd, bd_bd]; simp [ip]
  have := h (cobd (cobd x))
  have h0 : nsq (cobd (cobd x)) = 0 := this
  funext s
  rw [nsq_eq] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h0 s (Finset.mem_univ _)
  simpa using this

lemma bd_contr (w : Fin n) (x : Ext n) : bd (contr w x) = - contr w (bd x) := by
  funext s
  have : contr w (bd x) s = ∑ v, contr w (contr v x) s := contr_bd_apply w x s
  have h2 : bd (contr w x) s = ∑ v, contr v (contr w x) s := rfl
  rw [h2]
  show _ = - contr w (bd x) s
  rw [this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v _ => by linarith [contr_contr_anticomm v w x s]

lemma contr_cobd (w : Fin n) (x : Ext n) (s : Finset (Fin n)) :
    contr w (cobd x) s = x s - cobd (contr w x) s := by
  rw [contr_cobd_apply]
  have : ∑ v, contr w (wedge v x) s + ∑ v, wedge v (contr w x) s = x s := by
    rw [← Finset.sum_add_distrib]
    simp_rw [contr_wedge_anticomm]
    simp
  have h2 : cobd (contr w x) s = ∑ v, wedge v (contr w x) s := rfl
  rw [h2]; linarith

lemma sum_nsq_contr (y : Ext n) : ∑ w, nsq (contr w y) = ∑ s, (s.card : ℝ) * y s ^ 2 := by
  have h : ∀ w, nsq (contr w y) = ∑ s, (if w ∈ s then y s ^ 2 else 0) := by
    intro w
    rw [nsq_eq, sum_mem_eq w (fun s => y s ^ 2)]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hw : w ∈ t
    · simp [contr_apply, hw]
    · have := insertSign_sq w t
      simp only [contr_apply, hw, ite_false, mul_pow, this, one_mul, not_false_eq_true, ite_true]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]

/-! ### Homogeneous elements -/

/-- `x` is supported on subsets of cardinality `d`. -/
def Hom (d : ℕ) (x : Ext n) : Prop := ∀ s : Finset (Fin n), s.card ≠ d → x s = 0

lemma Hom.wedge {d : ℕ} {x : Ext n} (hx : Hom d x) (w : Fin n) : Hom (d + 1) (wedge w x) := by
  intro s hs
  rw [wedge_apply]
  split_ifs with hw
  · rw [hx _ ?_, mul_zero]
    rw [Finset.card_erase_of_mem hw]
    have := Finset.card_pos.mpr ⟨w, hw⟩
    omega
  · rfl

lemma Hom.cobd {d : ℕ} {x : Ext n} (hx : Hom d x) : Hom (d + 1) (cobd x) := by
  intro s hs
  exact Finset.sum_eq_zero fun w _ => (hx.wedge w) s hs

lemma Hom.contr {d : ℕ} {x : Ext n} (hx : Hom (d + 1) x) (w : Fin n) : Hom d (contr w x) := by
  intro s hs
  rw [contr_apply]
  split_ifs with hw
  · rfl
  · rw [hx _ ?_, mul_zero]
    rw [Finset.card_insert_of_notMem hw]
    omega

lemma Hom.bd {d : ℕ} {x : Ext n} (hx : Hom (d + 1) x) : Hom d (bd x) := by
  intro s hs
  exact Finset.sum_eq_zero fun w _ => (hx.contr w) s hs

lemma Hom.sum_card {d : ℕ} {x : Ext n} (hx : Hom d x) :
    ∑ s, (s.card : ℝ) * x s ^ 2 = d * nsq x := by
  rw [nsq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s.card = d
  · rw [h]
  · rw [hx s h]; simp

end HodgeMonotonicity
