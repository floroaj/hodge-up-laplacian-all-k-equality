import HodgeMonotonicity.HodgeIdentity
import HodgeMonotonicity.RawMain

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# The universal Rayleigh monotonicity theorem
-/

open Finset

namespace HodgeMonotonicity

variable {n : ℕ}

/-- Downward closure of a two-level family `(G, G')`: every face of `G'` that is a subset of a
member of... more precisely every `a`-face contained in a member of `G'` lies in `G`. -/
def DownClosed {a b : ℕ} (G : Finset (Face n a)) (G' : Finset (Face n b)) : Prop :=
  ∀ σ ∈ G', ∀ τ : Face n a, τ.1 ⊆ σ.1 → τ ∈ G

/-- **Universal Rayleigh monotonicity.**  For every `n`, `m` (so `k = m + 1 ≥ 1`), every
downward-closed pair `(G_k, G_{k+1})` and every `μ`: if `L_{k-1}^up(G_k) ≼ μ` then
`L_k^up(G_{k+1}) ≼ μ`. -/
theorem upQuad_le_of_pred (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) (μ : ℝ)
    (H : ∀ y : Chain n m, upQuad n m Gk y ≤ μ * normSq y) :
    ∀ x : Chain n (m + 1), upQuad n (m + 1) Gk1 x ≤ μ * normSq x := by
  intro x
  classical
  have hinj : Function.Injective (Subtype.val : Face n (m + 1) → Finset (Fin n)) :=
    Subtype.val_injective
  have hinj' : Function.Injective (Subtype.val : Face n (m + 1 + 1) → Finset (Fin n)) :=
    Subtype.val_injective
  set S : Finset (Finset (Fin n)) := Gk.image Subtype.val with hS
  set T : Finset (Finset (Fin n)) := Gk1.image Subtype.val with hT
  have hT' : ∀ σ ∈ T, ∀ τ : Finset (Fin n), τ ⊆ σ → τ.card = (m + 1) + 1 → τ ∈ S := by
    intro σ hσ τ hτσ hτc
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_image.mpr ⟨⟨τ, hτc⟩, hdc σ' hσ' ⟨τ, hτc⟩ hτσ, rfl⟩
  have H' : ∀ y : Ext n, Hom (m + 1) y → ∑ τ ∈ S, (cobd y τ) ^ 2 ≤ μ * nsq y := by
    intro y hy
    have h1 := H (fun s : Face n m => y s.1)
    have e1 : upQuad n m Gk (fun s : Face n m => y s.1) = ∑ τ ∈ S, (cobd y τ) ^ 2 := by
      rw [upQuad_eq, Chain.ext_eq_of_hom hy, hS, Finset.sum_image (fun a _ b _ h => hinj h)]
    have e2 : normSq (fun s : Face n m => y s.1) = nsq y := by
      rw [normSq_eq_nsq, Chain.ext_eq_of_hom hy]
    rw [e1, e2] at h1; exact h1
  have := raw_main (e := m + 1) S T hT' μ H' x.ext x.hom
  rw [upQuad_eq, normSq_eq_nsq, hT, Finset.sum_image (fun a _ b _ h => hinj' h)] at *
  exact this

/-- The `k ≥ 1` form of `upQuad_le_of_pred`, with `k - 1` written literally (types are
`Face n (k-1+1)`, which agrees with `Face n k` only after `k = m + 1`). -/
theorem upQuad_le_of_pred_of_one_le (n k : ℕ) (hk : 1 ≤ k)
    (Gk : Finset (Face n (k - 1 + 1))) (Gk1 : Finset (Face n (k + 1)))
    (hdc : DownClosed Gk Gk1) (μ : ℝ)
    (H : ∀ y : Chain n (k - 1), upQuad n (k - 1) Gk y ≤ μ * normSq y) :
    ∀ x : Chain n k, upQuad n k Gk1 x ≤ μ * normSq x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact upQuad_le_of_pred n m Gk Gk1 hdc μ H

/-! ### Signed contraction `h^w` -/

/-- Signed contraction `h^w ∈ C_{k-1}` of `x ∈ C_k`:
`h^w_g = ε(w, g) x_{g ∪ {w}}` if `w ∉ g`, and `0` if `w ∈ g`. -/
def contraction {m : ℕ} (w : Fin n) (x : Chain n (m + 1)) : Chain n m :=
  fun g => if w ∈ g.1 then 0 else insertSign w g.1 * x.ext (insert w g.1)

lemma contraction_ext {m : ℕ} (w : Fin n) (x : Chain n (m + 1)) :
    (contraction w x).ext = contr w x.ext := by
  funext s
  by_cases h : s.card = m + 1
  · simp [Chain.ext, h, contraction, contr_apply]
  · rw [(contraction w x).hom s h, (x.hom.contr w) s h]

lemma nsq_eq_zero_iff (f : Ext n) : nsq f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [nsq_eq] at h
    funext s
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp h s
      (Finset.mem_univ _)
    simpa using this
  · intro h; subst h; simp [nsq_eq]

/-- `∑_w ‖h^w‖² = (k + 1) ‖x‖²` with `k = m + 1`. -/
theorem normSq_sum_contraction {m : ℕ} (x : Chain n (m + 1)) :
    ∑ w, normSq (contraction w x) = ((m : ℝ) + 2) * normSq x := by
  have : ∀ w, normSq (contraction w x) = nsq (contr w x.ext) := fun w => by
    rw [normSq_eq_nsq, contraction_ext]
  simp_rw [this]
  rw [sum_nsq_contr, x.hom.sum_card, normSq_eq_nsq]
  push_cast; ring

/-- `h^w` is a cycle whenever `x` is a cycle (`h^w ∈ Z_{k-1}` for `x ∈ Z_k`). -/
theorem contraction_mem_cycles {m : ℕ} (x : Chain n (m + 1)) (hx : downQuad n (m + 1) x = 0)
    (w : Fin n) : downQuad n m (contraction w x) = 0 := by
  rw [downQuad_eq, contraction_ext, bd_contr]
  rw [downQuad_eq, nsq_eq_zero_iff] at hx
  rw [nsq_neg, hx]
  have : contr w (0 : Ext n) = 0 := by funext s; simp [contr_apply]
  rw [this]; simp [nsq_eq]

/-- The correction term `D_{τ,w}(x) = ∑_{u ∈ τ} ε(u, τ∖u) ε(w, τ∖u) x_{(τ∖u) ∪ {w}}`. -/
def Dterm {j : ℕ} (x : Chain n j) (τ : Face n j) (w : Fin n) : ℝ :=
  ∑ u ∈ τ.1, insertSign u (τ.1.erase u) * insertSign w (τ.1.erase u) *
    x.ext (insert w (τ.1.erase u))

/-- `circ x τ = ∑_{w ∉ τ} (v_{τ ∪ w}ᵀ x)²`. -/
def circ {j : ℕ} (x : Chain n j) (τ : Face n j) : ℝ :=
  ∑ w ∈ τ.1ᶜ, (cobd x.ext (insert w τ.1)) ^ 2

lemma cobd_contr_of_mem {m : ℕ} (x : Chain n (m + 1)) (τ : Face n (m + 1)) {w : Fin n}
    (hw : w ∈ τ.1) : cobd (contr w x.ext) τ.1 = x τ := by
  have h := contr_cobd w x.ext τ.1
  rw [contr_apply, if_pos hw, Chain.ext_face] at h
  linarith

lemma cobd_contr_of_not_mem {m : ℕ} (x : Chain n (m + 1)) (τ : Face n (m + 1)) {w : Fin n}
    (hw : w ∉ τ.1) : cobd (contr w x.ext) τ.1 = Dterm x τ w := by
  rw [cobd_eq_sum]
  unfold Dterm
  refine Finset.sum_congr rfl fun u hu => ?_
  have hwu : w ∉ τ.1.erase u := fun h => hw (Finset.mem_of_mem_erase h)
  rw [contr_apply, if_neg hwu]
  ring

/-- **Signed contraction, quadratic-form identity.**
`∑_w ⟨h^w, L_{k-1}^up(F) h^w⟩ = ∑_{τ ∈ F} [(k+1) x_τ² + ∑_{w ∉ τ} D_{τ,w}(x)²]`, `k = m + 1`. -/
theorem sum_upQuad_contraction {m : ℕ} (F : Finset (Face n (m + 1))) (x : Chain n (m + 1)) :
    ∑ w, upQuad n m F (contraction w x)
      = ∑ τ ∈ F, (((m : ℝ) + 2) * x τ ^ 2 + ∑ w ∈ τ.1ᶜ, (Dterm x τ w) ^ 2) := by
  have h1 : ∀ w, upQuad n m F (contraction w x)
      = ∑ τ ∈ F, (cobd (contr w x.ext) τ.1) ^ 2 := fun w => by
    rw [upQuad_eq]; simp_rw [contraction_ext]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_sum_compl τ.1 (fun w => (cobd (contr w x.ext) τ.1) ^ 2)]
  have hA : ∑ w ∈ τ.1, (cobd (contr w x.ext) τ.1) ^ 2 = ((m : ℝ) + 2) * x τ ^ 2 := by
    rw [Finset.sum_congr rfl (fun w hw => by rw [cobd_contr_of_mem x τ hw])]
    rw [Finset.sum_const, nsmul_eq_mul, τ.2]; push_cast; ring
  have hB : ∑ w ∈ τ.1ᶜ, (cobd (contr w x.ext) τ.1) ^ 2 = ∑ w ∈ τ.1ᶜ, (Dterm x τ w) ^ 2 :=
    Finset.sum_congr rfl fun w hw => by rw [cobd_contr_of_not_mem x τ (Finset.mem_compl.mp hw)]
  rw [hA, hB]

/-- **Circulation identity (Lemma 4.1).**  For `x ∈ Z_k` (`k = m + 1`) and a `k`-face `τ`:
`∑_{w ∉ τ} (v_{τ∪w}ᵀ x)² = (n + k + 1) x_τ² + ∑_{w ∉ τ} D_{τ,w}(x)²`. -/
theorem circulation_identity {m : ℕ} (x : Chain n (m + 1)) (hx : downQuad n (m + 1) x = 0)
    (τ : Face n (m + 1)) :
    circ x τ = ((n : ℝ) + m + 2) * x τ ^ 2 + ∑ w ∈ τ.1ᶜ, (Dterm x τ w) ^ 2 := by
  have hbd : bd x.ext = 0 := by
    rw [downQuad_eq, nsq_eq_zero_iff] at hx; exact hx
  -- (v_{τ∪w}ᵀ x)² = (x_τ - D_{τ,w})² for w ∉ τ
  have h1 : ∀ w ∈ τ.1ᶜ, (cobd x.ext (insert w τ.1)) ^ 2 = (x τ - Dterm x τ w) ^ 2 := by
    intro w hw
    have hw' := Finset.mem_compl.mp hw
    have h := contr_cobd w x.ext τ.1
    rw [contr_apply, if_neg hw', cobd_contr_of_not_mem x τ hw', Chain.ext_face] at h
    have hs := insertSign_sq w τ.1
    calc (cobd x.ext (insert w τ.1)) ^ 2
        = (insertSign w τ.1 * cobd x.ext (insert w τ.1)) ^ 2 := by
          rw [mul_pow, hs, one_mul]
      _ = (x τ - Dterm x τ w) ^ 2 := by rw [h]
  -- ∑_{w ∉ τ} D = -(k+1) x_τ for cycles
  have hsum : ∑ w, cobd (contr w x.ext) τ.1 = 0 := by
    have h2 := hodge_op x.ext τ.1
    rw [hbd] at h2
    have h3 : cobd (0 : Ext n) τ.1 = 0 := by
      unfold cobd; simp [wedge_apply]
    rw [h3] at h2
    have h4 : bd (cobd x.ext) τ.1 = ∑ w, contr w (cobd x.ext) τ.1 := rfl
    have h5 : ∀ w, cobd (contr w x.ext) τ.1 = x.ext τ.1 - contr w (cobd x.ext) τ.1 := fun w => by
      have := contr_cobd w x.ext τ.1; linarith
    simp_rw [h5]
    rw [Finset.sum_sub_distrib, ← h4]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hD : ∑ w ∈ τ.1ᶜ, Dterm x τ w = -(((m : ℝ) + 2) * x τ) := by
    rw [← Finset.sum_add_sum_compl τ.1] at hsum
    have hA : ∑ w ∈ τ.1, cobd (contr w x.ext) τ.1 = ((m : ℝ) + 2) * x τ := by
      rw [Finset.sum_congr rfl (fun w hw => by rw [cobd_contr_of_mem x τ hw])]
      rw [Finset.sum_const, nsmul_eq_mul, τ.2]; push_cast; ring
    have hB : ∑ w ∈ τ.1ᶜ, cobd (contr w x.ext) τ.1 = ∑ w ∈ τ.1ᶜ, Dterm x τ w :=
      Finset.sum_congr rfl fun w hw => by rw [cobd_contr_of_not_mem x τ (Finset.mem_compl.mp hw)]
    linarith
  have hcard : ((τ.1ᶜ.card : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + 2) := by
    have := Finset.card_add_card_compl τ.1
    rw [Fintype.card_fin, τ.2] at this
    have h' : (m : ℝ) + 2 + (τ.1ᶜ.card : ℝ) = n := by exact_mod_cast this
    linarith
  unfold circ
  rw [Finset.sum_congr rfl h1]
  have : ∀ w, (x τ - Dterm x τ w) ^ 2 = x τ ^ 2 - 2 * x τ * Dterm x τ w + (Dterm x τ w) ^ 2 :=
    fun w => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-! ### Translation between typed and raw families -/

lemma upQuad_eq_image {j : ℕ} (F : Finset (Face n (j + 1))) (x : Chain n j) :
    upQuad n j F x = ∑ s ∈ F.image Subtype.val, (cobd x.ext s) ^ 2 := by
  rw [upQuad_eq, Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]

lemma downClosed_raw {m : ℕ} {Gk : Finset (Face n (m + 1))} {Gk1 : Finset (Face n (m + 1 + 1))}
    (hdc : DownClosed Gk Gk1) :
    ∀ σ ∈ Gk1.image (Subtype.val : Face n (m + 1 + 1) → Finset (Fin n)), ∀ τ : Finset (Fin n),
      τ ⊆ σ → τ.card = (m + 1) + 1 →
        τ ∈ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)) := by
  intro σ hσ τ hτσ hτc
  obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hσ
  exact Finset.mem_image.mpr ⟨⟨τ, hτc⟩, hdc σ' hσ' ⟨τ, hτc⟩ hτσ, rfl⟩

lemma mem_image_val_iff {a : ℕ} (G : Finset (Face n a)) (f : Face n a) :
    f.1 ∈ G.image (Subtype.val : Face n a → Finset (Fin n)) ↔ f ∈ G := by
  constructor
  · intro h
    obtain ⟨g, hg, hgf⟩ := Finset.mem_image.mp h
    have : g = f := Subtype.ext hgf
    rwa [← this]
  · intro h; exact Finset.mem_image.mpr ⟨f, h, rfl⟩


lemma rawHyp {m : ℕ} (Gk : Finset (Face n (m + 1))) {μ : ℝ}
    (H : ∀ y : Chain n m, upQuad n m Gk y ≤ μ * normSq y) :
    ∀ y : Ext n, Hom (m + 1) y →
      ∑ τ ∈ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)), (cobd y τ) ^ 2
        ≤ μ * nsq y := by
  intro y hy
  have h1 := H (fun s : Face n m => y s.1)
  rwa [upQuad_eq_image, normSq_eq_nsq, Chain.ext_eq_of_hom hy] at h1

lemma nsq_sub (u v : Ext n) : nsq (fun s => u s - v s) = nsq u - 2 * ip u v + nsq v := by
  unfold nsq ip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma maskVec_ext {m : ℕ} (Gk : Finset (Face n (m + 1))) (x : Chain n (m + 1)) (s : Finset (Fin n)) :
    Chain.ext (j := m + 1) (maskVec (· ∈ Gk) x) s
      = if s ∈ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)) then x.ext s else 0 := by
  by_cases h : s.card = m + 1 + 1
  · have e : s ∈ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)) ↔
        (⟨s, h⟩ : Face n (m + 1)) ∈ Gk := mem_image_val_iff Gk ⟨s, h⟩
    simp only [Chain.ext, h, dif_pos, maskVec, e]
  · have : s ∉ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)) := by
      intro hs
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hs
      exact h g.2
    simp [Chain.ext, h, this]

/-- **Explicit surplus identity** (typed).  With `a = n - μ`, `M_{k+1} = (G_{k+1})ᶜ`, `k = m + 1`:
`(k+1)(⟨x, L^up_k(M_{k+1}) x⟩ + ‖∂x‖² - a‖x‖²) = ‖∂ x_{G_k}‖² + (surplus over faces) + (surplus over
contractions)`, where all summands on the right are nonnegative (see `cycle_space_inequality`). -/
theorem surplus_identity (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (μ : ℝ) (x : Chain n (m + 1)) :
    ((m : ℝ) + 2) * (upQuad n (m + 1) Gk1ᶜ x + downQuad n (m + 1) x - ((n : ℝ) - μ) * normSq x)
      = downQuad n (m + 1) (maskVec (· ∈ Gk) x)
        + ∑ σ, sigmaSurplus (m + 1) (Gk.image Subtype.val) (Gk1.image Subtype.val) x.ext σ
        + ∑ w, contrSlack (Gk.image Subtype.val) μ (contr w x.ext) := by
  have h := raw_surplus (e := m + 1) (Gk.image Subtype.val) (Gk1.image Subtype.val) μ x.ext x.hom
  have hP : ∑ σ, wt (Gk1.image (Subtype.val : Face n (m + 1 + 1) → Finset (Fin n))) σ
        * (cobd x.ext σ) ^ 2 = upQuad n (m + 1) Gk1ᶜ x := by
    rw [sum_face (j := m + 1 + 1)
      (fun s => wt (Gk1.image (Subtype.val : Face n (m + 1 + 1) → Finset (Fin n))) s
        * (cobd x.ext s) ^ 2) (fun s hs => by simp [x.hom.cobd s hs]), upQuad_eq]
    have : ∀ σ : Face n (m + 1 + 1),
        wt (Gk1.image (Subtype.val : Face n (m + 1 + 1) → Finset (Fin n))) σ.1
          * (cobd x.ext σ.1) ^ 2 = if σ ∈ Gk1ᶜ then (cobd x.ext σ.1) ^ 2 else 0 := by
      intro σ
      unfold wt
      by_cases hs : σ ∈ Gk1
      · simp [(mem_image_val_iff Gk1 σ).mpr hs, hs]
      · simp [hs, fun h => hs ((mem_image_val_iff Gk1 σ).mp h)]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hD : downQuad n (m + 1) (maskVec (· ∈ Gk) x)
      = nsq (bd x.ext) - 2 * ip (bd x.ext) (bd (restr (Gk.image Subtype.val) x.ext))
        + nsq (bd (restr (Gk.image Subtype.val) x.ext)) := by
    rw [downQuad_eq, ← nsq_sub, ← bd_sub]
    congr 2
    funext s
    rw [maskVec_ext]
    unfold restr wt
    split_ifs <;> simp
  rw [hP] at h
  rw [hD, downQuad_eq, normSq_eq_nsq]
  push_cast at h
  linarith [h]

/-- **Cycle-space spectral inequality with explicit nonnegative surplus.**
If `L_{k-1}^up(G_k) ≼ μ`, then for every `x` (in particular every cycle `x ∈ Z_k`, `k = m + 1`),
`(n - μ)‖x‖² ≤ ⟨x, L_k^up(M_{k+1}) x⟩ + ‖∂x‖²`, and the defect is exactly
`(1/(k+1)) · (‖∂ x_{G_k}‖² + surplus)`. -/
theorem upQuad_compl_ge (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) {μ : ℝ}
    (H : ∀ y : Chain n m, upQuad n m Gk y ≤ μ * normSq y) (x : Chain n (m + 1)) :
    ((n : ℝ) - μ) * normSq x ≤ upQuad n (m + 1) Gk1ᶜ x + downQuad n (m + 1) x := by
  have h := surplus_identity n m Gk Gk1 μ x
  have h1 : 0 ≤ downQuad n (m + 1) (maskVec (· ∈ Gk) x) := by
    rw [downQuad_eq]; exact nsq_nonneg _
  have h2 : 0 ≤ ∑ σ, sigmaSurplus (m + 1) (Gk.image Subtype.val) (Gk1.image Subtype.val) x.ext σ :=
    Finset.sum_nonneg fun σ _ => sigmaSurplus_nonneg _ _ (downClosed_raw hdc) x.ext x.hom σ
  have h3 : 0 ≤ ∑ w, contrSlack (Gk.image Subtype.val) μ (contr w x.ext) :=
    Finset.sum_nonneg fun w _ => contrSlack_nonneg _ μ (rawHyp Gk H) _ (x.hom.contr w)
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have : 0 ≤ ((m : ℝ) + 2) * (upQuad n (m + 1) Gk1ᶜ x + downQuad n (m + 1) x
      - ((n : ℝ) - μ) * normSq x) := by rw [h]; linarith
  have := (mul_nonneg_iff_of_pos_left hpos).mp this
  linarith

/-- **Cycle-space inequality** on `Z_k`: for `x ∈ Z_k = ker ∂_k` (`k = m + 1`),
`⟨x, L_k^up(M_{k+1}) x⟩ ≥ (n - ν_{k-1}) ‖x‖²` whenever `L_{k-1}^up(G_k) ≼ ν_{k-1}`. -/
theorem cycle_space_inequality (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) {μ : ℝ}
    (H : ∀ y : Chain n m, upQuad n m Gk y ≤ μ * normSq y) (x : Chain n (m + 1))
    (hx : downQuad n (m + 1) x = 0) :
    ((n : ℝ) - μ) * normSq x ≤ upQuad n (m + 1) Gk1ᶜ x := by
  have := upQuad_compl_ge n m Gk Gk1 hdc H x
  rwa [hx, add_zero] at this

end HodgeMonotonicity
