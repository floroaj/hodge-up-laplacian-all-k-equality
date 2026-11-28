import HodgeMonotonicity.RawMain

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Raw Hodge-Laplacian equality

On the subcomplex chain space (chains supported on `S`):
`λ_max(L_k) = λ_max(L_{k-1}^up(S))` where `L_k = L_k^up(T) + L_k^down`.
-/

open Finset

namespace HodgeMonotonicity

variable {n : ℕ}

lemma ip_sq_le (a b : Ext n) : ip a b ^ 2 ≤ nsq a * nsq b := by
  simp only [nsq, ip]
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n))) a b
  calc (∑ s, a s * b s) ^ 2 ≤ (∑ s, a s ^ 2) * ∑ s, b s ^ 2 := this
    _ = _ := by simp only [sq]

/-- Linearity of the coboundary on `μ x - d`. -/
lemma cobd_lin (μ : ℝ) (x d : Ext n) (σ : Finset (Fin n)) :
    cobd (fun s => μ * x s - d s) σ = μ * cobd x σ - cobd d σ := by
  unfold cobd
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wedge_apply]
  split_ifs <;> ring

/-- The mask `d` of `δ ∂ x` to `S`. -/
noncomputable def maskS (S : Finset (Finset (Fin n))) (f : Ext n) : Ext n :=
  fun τ => if τ ∈ S then f τ else 0

lemma Hom.mask_S {d : ℕ} {f : Ext n} (hf : Hom d f) (S : Finset (Finset (Fin n))) :
    Hom d (maskS S f) := by
  intro s hs; unfold maskS; split_ifs
  · exact hf s hs
  · rfl

lemma nsq_maskS (S : Finset (Finset (Fin n))) (f : Ext n) :
    nsq (maskS S f) = ∑ τ ∈ S, f τ ^ 2 := by
  rw [nsq_eq]
  unfold maskS
  have : ∀ τ, (if τ ∈ S then f τ else 0) ^ 2 = if τ ∈ S then f τ ^ 2 else 0 := by
    intro τ; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma ip_maskS_left (S : Finset (Finset (Fin n))) (x f : Ext n) (hx : ∀ s, s ∉ S → x s = 0) :
    ip x (maskS S f) = ip x f := by
  unfold ip maskS
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ∈ S
  · simp [h]
  · simp [h, hx s h]

/-- **Hodge bound for `μ > 0`.** -/
theorem raw_hodge_pos {e : ℕ} (S T : Finset (Finset (Fin n)))
    (hT : ∀ σ ∈ T, ∀ τ : Finset (Fin n), τ ⊆ σ → τ.card = e + 1 → τ ∈ S)
    {μ : ℝ} (hμ : 0 < μ) (H : ∀ y : Ext n, Hom e y → ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y)
    (x : Ext n) (hx : Hom (e + 1) x) (hxS : ∀ s, s ∉ S → x s = 0) :
    ∑ σ ∈ T, (cobd x σ) ^ 2 + nsq (bd x) ≤ μ * nsq x := by
  set d : Ext n := maskS S (cobd (bd x)) with hd
  have hdHom : Hom (e + 1) d := ((hx.bd).cobd).mask_S S
  have hxd : ip x d = nsq (bd x) := by
    rw [hd, ip_maskS_left S x _ hxS, ip_comm, ip_cobd]; rfl
  have hdd : nsq d ≤ μ * nsq (bd x) := by
    rw [hd, nsq_maskS]; exact H (bd x) hx.bd
  set r : Ext n := fun s => μ * x s - d s with hr
  have hrHom : Hom (e + 1) r := by
    intro s hs; simp [hr, hx s hs, hdHom s hs]
  have hcr : ∀ σ ∈ T, cobd r σ = μ * cobd x σ := by
    intro σ hσ
    rw [hr, cobd_lin]
    have : cobd d σ = 0 := by
      by_cases hc : σ.card = e + 2
      · have h1 : cobd d σ = cobd (cobd (bd x)) σ := by
          unfold cobd
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [wedge_apply, wedge_apply]
          by_cases hw : w ∈ σ
          · have hmem : σ.erase w ∈ S := hT σ hσ _ (Finset.erase_subset _ _)
              (by rw [Finset.card_erase_of_mem hw, hc]; rfl)
            rw [if_pos hw, if_pos hw, show d (σ.erase w) = cobd (bd x) (σ.erase w) from if_pos hmem]
            rfl
          · rw [if_neg hw, if_neg hw]
        rw [h1, cobd_cobd]; rfl
      · exact hdHom.cobd σ hc
    rw [this, sub_zero]
  have hmain := raw_main (e := e) S T hT μ H r hrHom
  have hL : ∑ σ ∈ T, (cobd r σ) ^ 2 = μ ^ 2 * ∑ σ ∈ T, (cobd x σ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ hσ => by rw [hcr σ hσ]; ring
  have hnr : nsq r = μ ^ 2 * nsq x - 2 * μ * ip x d + nsq d := by
    unfold nsq ip
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hr]; ring
  rw [hL, hnr, hxd] at hmain
  have hx2 : 0 ≤ nsq x := nsq_nonneg x
  have key : μ ^ 2 * (∑ σ ∈ T, (cobd x σ) ^ 2 + nsq (bd x) - μ * nsq x) ≤ 0 := by
    nlinarith [hdd]
  have hμ2 : 0 < μ ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  have : 0 < μ ^ 2 * (∑ σ ∈ T, (cobd x σ) ^ 2 + nsq (bd x) - μ * nsq x) :=
    mul_pos hμ2 (by linarith)
  linarith

/-- **Hodge bound for `μ ≥ 0`.** -/
theorem raw_hodge {e : ℕ} (S T : Finset (Finset (Fin n)))
    (hT : ∀ σ ∈ T, ∀ τ : Finset (Fin n), τ ⊆ σ → τ.card = e + 1 → τ ∈ S)
    {μ : ℝ} (hμ : 0 ≤ μ) (H : ∀ y : Ext n, Hom e y → ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y)
    (x : Ext n) (hx : Hom (e + 1) x) (hxS : ∀ s, s ∉ S → x s = 0) :
    ∑ σ ∈ T, (cobd x σ) ^ 2 + nsq (bd x) ≤ μ * nsq x := by
  rcases hμ.lt_or_eq with hpos | h0
  · exact raw_hodge_pos S T hT hpos H x hx hxS
  · subst h0
    have h1 := raw_main (e := e) S T hT 0 H x hx
    have hdd : nsq (maskS S (cobd (bd x))) ≤ 0 := by
      rw [nsq_maskS]; simpa using H (bd x) hx.bd
    have hd0 : ∀ τ, maskS S (cobd (bd x)) τ = 0 := by
      intro τ
      have h2 : nsq (maskS S (cobd (bd x))) = 0 := le_antisymm hdd (nsq_nonneg _)
      rw [nsq_eq] at h2
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h2 τ
        (Finset.mem_univ _)
      simpa using this
    have hxd : nsq (bd x) = 0 := by
      have : ip x (maskS S (cobd (bd x))) = nsq (bd x) := by
        rw [ip_maskS_left S x _ hxS, ip_comm, ip_cobd]; rfl
      rw [← this]
      unfold ip
      exact Finset.sum_eq_zero fun s _ => by rw [hd0 s]; ring
    rw [hxd]; simpa using h1

/-- **Converse.** If the Hodge form is bounded by `μ` on `S`-supported chains then the up-form of
`S` is bounded by `μ`. -/
theorem raw_hodge_converse {e : ℕ} (S T : Finset (Finset (Fin n))) {μ : ℝ} (hμ : 0 ≤ μ)
    (Hh : ∀ x : Ext n, Hom (e + 1) x → (∀ s, s ∉ S → x s = 0) →
      ∑ σ ∈ T, (cobd x σ) ^ 2 + nsq (bd x) ≤ μ * nsq x)
    (y : Ext n) (hy : Hom e y) : ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y := by
  set c : Ext n := maskS S (cobd y) with hc
  have hcHom : Hom (e + 1) c := (hy.cobd).mask_S S
  have hcS : ∀ s, s ∉ S → c s = 0 := fun s hs => by simp [hc, maskS, hs]
  have hs : nsq c = ∑ τ ∈ S, (cobd y τ) ^ 2 := nsq_maskS S _
  have h1 : nsq c = ip (bd c) y := by
    have : ip c (cobd y) = nsq c := by
      rw [← ip_maskS_left S c (cobd y) hcS] ; rfl
    rw [← this, ip_comm, ip_cobd, ip_comm]
  have h2 : nsq (bd c) ≤ μ * nsq c := by
    have := Hh c hcHom hcS
    have h3 : 0 ≤ ∑ σ ∈ T, (cobd c σ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have h3 := ip_sq_le (bd c) y
  rw [← h1] at h3
  rw [← hs]
  by_cases h0 : nsq c = 0
  · rw [h0]; exact mul_nonneg hμ (nsq_nonneg y)
  · have hpos : 0 < nsq c := lt_of_le_of_ne (nsq_nonneg c) (Ne.symm h0)
    have h4 : nsq c ^ 2 ≤ μ * nsq c * nsq y := by
      calc nsq c ^ 2 ≤ nsq (bd c) * nsq y := h3
        _ ≤ μ * nsq c * nsq y := mul_le_mul_of_nonneg_right h2 (nsq_nonneg y)
    nlinarith

end HodgeMonotonicity
