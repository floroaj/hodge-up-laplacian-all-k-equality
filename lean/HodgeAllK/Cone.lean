import HodgeAllK.Coordinates

open Finset HodgeMonotonicity
namespace HodgeAllK

variable {n : ℕ}

def inside (B : Finset (Fin n)) (f : Ext n) := ∀ s, f s ≠ 0 → s ⊆ B

def raise (I : Finset (Fin n)) (f : Ext n) : Ext n := fun s => ∑ v ∈ I, wedge v f s

theorem raise_hom {f : Ext n} {d : ℕ} (hf : Hom d f) (I : Finset (Fin n)) :
    Hom (d+1) (raise I f) := fun s hs => sum_eq_zero fun v _ => hf.wedge v s hs

theorem raise_support {f : Ext n} {s I : Finset (Fin n)} (h : raise I f s ≠ 0) :
    ∃ v ∈ I, v ∈ s ∧ f (s.erase v) ≠ 0 := by
  by_contra! hh
  exact h (sum_eq_zero fun v hv => by by_cases hvs : v ∈ s <;> simp [wedge_apply, hvs, hh v hv])

theorem bd_inside {f : Ext n} {B : Finset (Fin n)} (hf : inside B f) : inside B (bd f) := by
  intro s hs v hv
  by_contra hn
  apply hs
  apply sum_eq_zero
  intro u _
  by_cases hu : u ∈ s
  · simp [contr_apply, hu]
  · have hz : f (insert u s) = 0 := by_contra fun h => hn (hf _ h (mem_insert_of_mem hv))
    simp [contr_apply, hz]

theorem contr_outside {f : Ext n} {B : Finset (Fin n)} (hf : inside B f) {w} (hw : w ∉ B) :
    contr w f = 0 := by
  funext s
  have hz : f (insert w s) = 0 := by_contra fun h => hw (hf _ h (mem_insert_self ..))
  simp [contr_apply, hz]

theorem raise_adjoint (I : Finset (Fin n)) (f g : Ext n) :
    ip (raise I f) g = ∑ v ∈ I, ip f (contr v g) := by
  calc
    _ = ∑ v ∈ I, ip (wedge v f) g := by simp only [ip, raise, sum_mul]; rw [sum_comm]
    _ = _ := sum_congr rfl fun v _ => ip_wedge v f g

theorem contr_raise (I : Finset (Fin n)) (v : Fin n) (f : Ext n) (s : Finset (Fin n)) :
    contr v (raise I f) s + raise I (contr v f) s = if v ∈ I then f s else 0 := by
  have h : contr v (raise I f) s = ∑ w ∈ I, contr v (wedge w f) s := by
    by_cases hv : v ∈ s <;> simp [contr_apply, hv, raise, mul_sum]
  rw [h, raise, ← sum_add_distrib]
  simp only [contr_wedge_anticomm, sum_ite_eq]

theorem raise_bd (I : Finset (Fin n)) (f : Ext n) (s : Finset (Fin n)) :
    bd (raise I f) s = (I.card : ℝ) * f s - raise I (bd f) s := by
  have h := sum_congr (s₁ := univ) rfl (fun v _ => contr_raise I v f s)
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h
  have key : raise I (bd f) s = ∑ v, raise I (contr v f) s := by
    unfold raise
    simp_rw [wedge_bd_apply]
    rw [sum_comm]
  rw [key]
  change (∑ v, contr v (raise I f) s) = _
  linarith

theorem norm_raise {B I : Finset (Fin n)} {f : Ext n} (hf : inside B f) (hd : Disjoint I B) :
    nsq (raise I f) = (I.card : ℝ) * nsq f := by
  unfold nsq
  rw [raise_adjoint]
  have h (v) (hv : v ∈ I) : contr v (raise I f) = f := by
    funext s
    have hc := contr_raise I v f s
    rw [contr_outside hf (disjoint_left.mp hd hv), ite_eq_left hv] at hc
    simpa [raise, wedge_apply] using hc
  simp [sum_congr rfl (fun v hv => congrArg (ip f) (h v hv))]

theorem raise_orthogonal {B I : Finset (Fin n)} {f : Ext n} (g : Ext n) (hf : inside B f)
    (hd : Disjoint I B) : ip f (raise I g) = 0 := by
  rw [ip_comm, raise_adjoint]
  apply sum_eq_zero
  intro v hv
  simp [contr_outside hf (disjoint_left.mp hd hv), ip]

theorem norm_scale_sub (c : ℝ) (f g : Ext n) :
    nsq (fun s => c * f s - g s) = c^2 * nsq f - 2*c*ip f g + nsq g := by
  simp only [nsq_eq, ip, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The boundary of the sum of oriented cones has an interior and a cone
part with disjoint supports. This identity also applies to augmented degree zero. -/
theorem norm_bd_raise {B I : Finset (Fin n)} {f : Ext n} (hf : inside B f) (hd : Disjoint I B) :
    nsq (bd (raise I f)) = (I.card : ℝ)^2 * nsq f + (I.card : ℝ) * nsq (bd f) := by
  rw [show bd (raise I f) = _ from funext (raise_bd I f), norm_scale_sub,
    raise_orthogonal _ hf hd, norm_raise (bd_inside hf) hd]
  ring

end HodgeAllK
