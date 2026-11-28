import HodgeAllK.Classification

/-!
# Independent anti-vacuity instantiations (Cross-Provider Audit)

Concrete, kernel-checked instantiations of `HodgeAllK.main_theorem` and
`HodgeAllK.support_form`, written independently of `HodgeAllK.Examples`
(which only treats complete graphs). No incomplete proofs and no native-code evaluation;
finite combinatorial facts use kernel `decide` only.

* (A) `triIso = K_3 ⊔ K_1` on `Fin 4` (non-complete): `λ_0 = λ_1 = 3`,
  explicit witness `triWitness = v_σ`, `main_theorem` both directions,
  `support_form` with `U(τ) = {0,1,2}`.
* (B) `path3 = P_3` on `Fin 3` (strict): `λ_1 = 0 < λ_0`, hence no
  size-`λ_0` join, via `main_theorem`.
* (C) Quantifier closure: the `0 < λ_{k-1}` hypothesis of `main_theorem`
  is removable in the exact `= m > 0` form of PROOF.md §0.
* (D) `paw` on `Fin 4` (PROOF.md C2 example): a 3-join of size 3 exists,
  but `λ_0 = 4`, `λ_1 = 3`, so no equality and no size-4 join:
  the fixed `m := λ_{k-1}` in `main_theorem` is essential.
* (E) Definition edge-case spot checks (`visible`, `misses`, `common`,
  `IsKJoin` on `∅`).
-/

open Finset Matrix SimpleGraph HodgeMonotonicity HodgeAllK

namespace HodgeAudit

/-! ## A. The non-complete equality graph `K_3 ⊔ K_1` -/

/-- Triangle on `{0,1,2}` plus isolated vertex `3`. -/
def triIso : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a ≠ 3 ∧ b ≠ 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel triIso.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a ≠ 3 ∧ b ≠ 3))

theorem triIso_not_adj : ¬ triIso.Adj 0 3 := by decide

theorem triIso_ne_top : triIso ≠ ⊤ := by
  intro h
  apply triIso_not_adj
  rw [h]
  exact (by decide : (0 : Fin 4) ≠ 3)

theorem triIso_lapQ (h : Fin 4 → ℝ) :
    lapQ triIso h = 2 * ((h 0 - h 1)^2 + (h 0 - h 2)^2 + (h 1 - h 2)^2) := by
  simp only [lapQ, Fin.sum_univ_four]
  norm_num [triIso]
  ring

theorem triIso_lambda0 : lambdaUp triIso 0 = 3 := by
  rw [lambda_zero]
  apply le_antisymm
  · apply maxEig_le_of_quad _ (by norm_num : (0:ℝ) ≤ 3)
    intro x
    have hq := lapQ_eq triIso x
    rw [triIso_lapQ] at hq
    rw [dot_self_eq, Fin.sum_univ_four]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 3)]
  · apply le_maxEig_of_quad _ (x := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -2 else 0)
    · intro hcon
      have := congrFun hcon 0
      simp at this
    · have hq := lapQ_eq triIso (fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -2 else (0:ℝ))
      rw [triIso_lapQ] at hq
      rw [dot_self_eq, Fin.sum_univ_four]
      norm_num at hq ⊢
      linarith

theorem triIso_lambda0_pos : 0 < lambdaUp triIso 0 := triIso_lambda0 ▸ by norm_num

theorem triIso_parts : Parts triIso {0,1,2} 3 := by
  refine ⟨fun u => u.val, by decide, ?_⟩
  intro u hu v hv huv
  fin_cases u <;> fin_cases v <;> simp_all [triIso]

theorem triIso_isKJoin : IsKJoin triIso 1 {0,1,2} :=
  (isKJoin_iff triIso).mpr ((parts_iff (by norm_num)).mp triIso_parts)

theorem triIso_equality : lambdaUp triIso 1 = lambdaUp triIso 0 :=
  (main_theorem (G := triIso) (k := 1) le_rfl triIso_lambda0_pos).mpr
    ⟨{0,1,2}, by rw [triIso_lambda0]; norm_num, triIso_isKJoin⟩

theorem triIso_lambda1 : lambdaUp triIso 1 = 3 := triIso_equality.trans triIso_lambda0

/-- The `⇒` direction of `main_theorem`, instantiated (not just `⇐` read backwards:
this calls `.mp` on the proved equality). -/
theorem triIso_join_of_equality :
    ∃ U : Finset (Fin 4), (U.card : ℝ) = lambdaUp triIso 0 ∧ IsKJoin triIso 1 U :=
  (main_theorem (G := triIso) (k := 1) le_rfl triIso_lambda0_pos).mp triIso_equality

/-- Value of a boundary vector at its own facet. -/
theorem vVec_facet {n j : ℕ} (σ : Face n (j+1)) {w : Fin n} (hw : w ∈ σ.1) :
    vVec σ ⟨σ.1.erase w, by rw [card_erase_of_mem hw, σ.2]; omega⟩ = insertSign w (σ.1.erase w) := by
  rw [vVec_eq, sum_eq_single w]
  · rw [ite_eq_left (insert_erase hw)]
  · intro v _ hvne
    rw [ite_eq_right]
    intro hins
    have hwmem : w ∈ insert v (σ.1.erase w) := by rw [hins]; exact hw
    rcases mem_insert.mp hwmem with h | h
    · exact hvne h.symm
    · exact (notMem_erase w σ.1) h
  · intro hcon
    exact False.elim (hcon (mem_compl.mpr (notMem_erase w σ.1)))

/-- The unique triangle of `triIso`, as a `2`-face. -/
def triFace : Face 4 2 := ⟨{0,1,2}, by decide⟩

theorem triIso_cliqueFaces2 : cliqueFaces triIso 2 = {triFace} := by decide

/-- Explicit equality witness: the oriented boundary of the unique triangle. -/
noncomputable def triWitness : Chain 4 1 := vVec triFace

theorem triWitness_coface : coface triWitness triFace = 3 := by
  unfold coface
  calc (∑ w ∈ triFace.1, insertSign w (triFace.1.erase w) * triWitness.ext (triFace.1.erase w))
      = ∑ _w ∈ triFace.1, (1 : ℝ) := by
        apply sum_congr rfl
        intro w hw
        have h1 : triWitness.ext (triFace.1.erase w) = insertSign w (triFace.1.erase w) := by
          have e := Chain.ext_face triWitness ⟨triFace.1.erase w, by
            have hwm : w ∈ triFace.1 := hw
            rw [card_erase_of_mem hwm]; rfl⟩
          rw [e]
          exact vVec_facet triFace hw
        rw [h1]
        exact insertSign_mul_self w _
    _ = 3 := by simp [triFace]

theorem triWitness_eigen : Eigen triIso 1 3 triWitness := by
  unfold Eigen
  funext t
  show (lap triIso 1 *ᵥ triWitness) t = (3 • triWitness) t
  rw [show (lap triIso 1 *ᵥ triWitness) t = ∑ σ ∈ cliqueFaces triIso 2, vVec σ t * coface triWitness σ from
    pointwise_gram (cliqueFaces triIso 2) triWitness t]
  rw [triIso_cliqueFaces2, sum_singleton, triWitness_coface, Pi.smul_apply, smul_eq_mul]
  unfold triWitness
  ring

/-- The edge `{0,1}`, as a `1`-face. -/
def edge01 : Face 4 1 := ⟨{0,1}, by decide⟩

theorem edge01_eq : edge01 = ⟨triFace.1.erase 2, by decide⟩ := by
  apply Subtype.ext
  decide

theorem triWitness_edge01 : triWitness edge01 ≠ 0 := by
  have key : triWitness edge01 = insertSign 2 (triFace.1.erase 2) := by
    rw [edge01_eq]
    exact vVec_facet triFace (by decide)
  rw [key]
  exact sign_ne 2 _

theorem triWitness_eigen_lambda : Eigen triIso 1 (lambdaUp triIso 0) triWitness := by
  rw [triIso_lambda0]
  exact triWitness_eigen

theorem triIso_U_edge01 : U_set triIso edge01 = {0,1,2} := by decide

theorem triIso_U_all : ∀ τ : Face 4 1, τ ∈ cliqueFaces triIso 1 → U_set triIso τ = {0,1,2} := by decide

/-- `support_form` on the explicit witness, with the support set pinned down. -/
theorem triIso_support :
    ((U_set triIso edge01).card : ℝ) = lambdaUp triIso 0 ∧ IsKJoin triIso 1 (U_set triIso edge01) :=
  support_form (G := triIso) (k := 1) le_rfl triIso_equality triIso_lambda0_pos
    (fun h => triWitness_edge01 (congrFun h edge01)) triWitness_eigen_lambda triWitness_edge01

theorem triIso_support_concrete :
    U_set triIso edge01 = {0,1,2} ∧ ((U_set triIso edge01).card : ℝ) = 3 ∧
    lambdaUp triIso 0 = 3 ∧ lambdaUp triIso 1 = 3 :=
  ⟨triIso_U_edge01, triIso_support.1.trans triIso_lambda0, triIso_lambda0, triIso_lambda1⟩

/-! ## B. The strict non-equality graph `P_3` -/

/-- Path `0-1-2` on `Fin 3`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

instance : DecidableRel path3.Adj :=
  fun a b => inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

theorem path3_lambda1 : lambdaUp path3 1 = 0 := by
  have hempty : cliqueFaces path3 2 = ∅ := by decide
  unfold lambdaUp
  apply le_antisymm
  · apply maxEig_le_of_quad _ le_rfl
    intro x
    rw [upLaplacianMat_quad, hempty, upQuad_eq]
    simp
  · exact maxEig_nonneg (posSemidef_upLaplacianMat ..) _

theorem path3_lambda0_pos : 0 < lambdaUp path3 0 := by
  rw [lambda_zero]
  have h2 : (2:ℝ) ≤ maxEig (path3.isHermitian_lapMatrix ℝ) := by
    apply le_maxEig_of_quad _ (x := fun i => if i = 0 then 1 else if i = 1 then -1 else (0:ℝ))
    · intro hcon
      have := congrFun hcon 0
      simp at this
    · have hq := lapQ_eq path3 (fun i => if i = 0 then 1 else if i = 1 then -1 else (0:ℝ))
      simp only [lapQ, Fin.sum_univ_three] at hq
      norm_num [path3] at hq
      rw [dot_self_eq, Fin.sum_univ_three]
      norm_num
      linarith
  linarith

theorem path3_strict : lambdaUp path3 1 < lambdaUp path3 0 :=
  path3_lambda1.symm ▸ path3_lambda0_pos

/-- Non-existence of a size-`λ_0` join for `P_3`, proved *through* `main_theorem`. -/
theorem path3_no_join :
    ¬ ∃ U : Finset (Fin 3), (U.card : ℝ) = lambdaUp path3 0 ∧ IsKJoin path3 1 U := by
  intro hU
  have heq := (main_theorem (G := path3) (k := 1) le_rfl path3_lambda0_pos).mpr hU
  rw [path3_lambda1] at heq
  exact (ne_of_gt path3_lambda0_pos) heq.symm

/-! ## C. Quantifier closure: the positivity hypothesis is removable -/

theorem card_ge_of_isKJoin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {k : ℕ} {U : Finset (Fin n)} (h : IsKJoin G k U) : k + 2 ≤ U.card := by
  obtain ⟨c, hcov, -⟩ := (parts_iff (by omega)).mpr ((isKJoin_iff G).mp h)
  have h1 : (U.image c).card ≤ U.card := card_image_le
  rw [hcov, card_range] at h1
  exact h1

theorem no_join_of_lambda_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hz : lambdaUp G (k-1) = 0) :
    ¬ ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k U := by
  rintro ⟨U, hcard, hjoin⟩
  rw [hz] at hcard
  have h0 : U.card = 0 := by exact_mod_cast hcard
  have hge := card_ge_of_isKJoin hjoin
  omega

/-- `main_theorem` in the exact `= m > 0` form of PROOF.md §0 (with `m := λ_{k-1}`
fixed in advance): the extra `hp` hypothesis of `HodgeAllK.main_theorem` is
therefore not a weakening. -/
theorem main_theorem_unconditional {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (lambdaUp G k = lambdaUp G (k-1) ∧ 0 < lambdaUp G (k-1)) ↔
      ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k U := by
  constructor
  · rintro ⟨heq, hp⟩
    exact (main_theorem hk hp).mp heq
  · rintro ⟨U, hcard, hjoin⟩
    have hge : k + 2 ≤ U.card := card_ge_of_isKJoin hjoin
    have hp : 0 < lambdaUp G (k-1) := by
      rw [← hcard]
      exact_mod_cast (by omega : 0 < U.card)
    exact ⟨(main_theorem hk hp).mpr ⟨U, hcard, hjoin⟩, hp⟩

/-! ## D. The paw graph: fixed-`m` sensitivity (PROOF.md C2 example) -/

/-- Paw: triangle `{0,1,2}` plus pendant edge `2-3`. -/
def paw : SimpleGraph (Fin 4) where
  Adj a b := (a ≠ b ∧ a ≠ 3 ∧ b ≠ 3) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1.symm, h3, h2⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, -, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 rfl
    · exact (by decide : (2 : Fin 4) ≠ 3) (h1.symm.trans h2)
    · exact (by decide : (3 : Fin 4) ≠ 2) (h1.symm.trans h2)⟩

instance : DecidableRel paw.Adj :=
  fun a b => inferInstanceAs (Decidable ((a ≠ b ∧ a ≠ 3 ∧ b ≠ 3) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))

/-- The paw *does* have a 3-join of size 3 — of the wrong size. -/
theorem paw_isKJoin_wrong_size : IsKJoin paw 1 {0,1,2} := by
  apply (isKJoin_iff paw).mpr
  apply (parts_iff (by norm_num)).mp
  refine ⟨fun u => u.val, by decide, ?_⟩
  intro u hu v hv huv
  fin_cases u <;> fin_cases v <;> simp_all [paw]

theorem paw_lapQ (h : Fin 4 → ℝ) :
    lapQ paw h = 2 * ((h 0 - h 1)^2 + (h 0 - h 2)^2 + (h 1 - h 2)^2 + (h 2 - h 3)^2) := by
  simp only [lapQ, Fin.sum_univ_four]
  norm_num [paw]
  ring

/-- `λ_0(paw) = 4`: lower bound from the test vector `(1,1,-3,1)`,
upper bound from `lambda_le_card` (`λ_j ≤ n`). -/
theorem paw_lambda0 : lambdaUp paw 0 = 4 := by
  apply le_antisymm (lambda_le_card paw 0)
  rw [lambda_zero]
  apply le_maxEig_of_quad _ (x := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -3 else 1)
  · intro hcon
    have := congrFun hcon 0
    simp at this
  · have hq := lapQ_eq paw (fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -3 else (1:ℝ))
    rw [paw_lapQ] at hq
    rw [dot_self_eq, Fin.sum_univ_four]
    norm_num at hq ⊢
    linarith

theorem paw_lambda0_pos : 0 < lambdaUp paw 0 := paw_lambda0 ▸ by norm_num

/-- `λ_1(paw) = λ_1(triIso) = 3`: both graphs have the same unique triangle,
hence the same level-1 up-Laplacian matrix. -/
theorem paw_lambda1 : lambdaUp paw 1 = 3 := by
  have hF : cliqueFaces paw 2 = cliqueFaces triIso 2 := by decide
  have : lambdaUp paw 1 = lambdaUp triIso 1 := by
    unfold lambdaUp
    simp only [hF]
  rw [this, triIso_lambda1]

theorem paw_strict : lambdaUp paw 1 < lambdaUp paw 0 := by
  rw [paw_lambda1, paw_lambda0]
  norm_num

/-- No size-`λ_0` (= size-4) join for the paw, despite the size-3 join above.
A free-`m` reading of sufficiency would falsely predict equality here;
`main_theorem` with fixed `m := λ_{k-1}` correctly does not. -/
theorem paw_no_join :
    ¬ ∃ U : Finset (Fin 4), (U.card : ℝ) = lambdaUp paw 0 ∧ IsKJoin paw 1 U := by
  intro hU
  have heq := (main_theorem (G := paw) (k := 1) le_rfl paw_lambda0_pos).mpr hU
  rw [paw_lambda1, paw_lambda0] at heq
  norm_num at heq

/-! ## E. Definition edge-case spot checks -/

/-- `N(∅) = V` (PROOF.md §0 convention). -/
theorem common_empty : common triIso ∅ = univ := by decide

/-- `visible` of `∅` is everything (every `u` misses `0 ≤ 1` vertices of `∅`). -/
theorem visible_empty : visible triIso ∅ = univ := by decide

/-- Self-count in `misses`: for `u ∈ τ` the vertex `u` itself is counted
(`¬ Adj u u` by looplessness), here `misses {0,1} 0 = {0}`. The `u ∈ s`
disjunct in `visible` is what makes `U_set` match `τ ∪ {u ∉ τ : …}`. -/
theorem misses_self : misses triIso {0,1} 0 = {0} := by decide

/-- Outside vertex missing exactly one vertex is visible; missing two is not. -/
theorem visible_cases : (2 : Fin 4) ∈ visible triIso {0,1} ∧ (3 : Fin 4) ∉ visible triIso {0,1} := by decide

/-- `IsKJoin` on `∅` is false (0 components). -/
theorem not_isKJoin_empty : ¬ IsKJoin triIso 1 ∅ := by
  intro h
  have := card_ge_of_isKJoin h
  simp at this

/-- `IsKJoin` needs at least `k+2` vertices: no 4-join (`k=2`) inside `{0,1,2}` for `triIso`. -/
theorem not_isKJoin_k2 : ¬ IsKJoin triIso 2 {0,1,2} := by
  intro h
  have := card_ge_of_isKJoin h
  norm_num at this

end HodgeAudit
