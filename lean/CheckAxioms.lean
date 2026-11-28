import HodgeAllK

/-! Axiom dependencies for each named declaration, grouped by source module. -/

-- HodgeAllK.Spectral
#print axioms HodgeAllK.lambdaUp
#print axioms HodgeAllK.lap
#print axioms HodgeAllK.misses
#print axioms HodgeAllK.visible
#print axioms HodgeAllK.U_set
#print axioms HodgeAllK.IsKJoin
#print axioms HodgeAllK.isKJoin_iff
#print axioms HodgeAllK.Eigen
#print axioms HodgeAllK.lambda_zero
#print axioms HodgeAllK.lambda_nonneg
#print axioms HodgeAllK.lambda_step
#print axioms HodgeAllK.lambda_le_card
#print axioms HodgeAllK.eigen_exists
#print axioms HodgeAllK.rayleigh_le
#print axioms HodgeAllK.eigen_quad
#print axioms HodgeAllK.eigen_of_quad
#print axioms HodgeAllK.eigen_support
#print axioms HodgeAllK.ambient_block
#print axioms HodgeAllK.contraction_slack
#print axioms HodgeAllK.witness_characterization

-- HodgeAllK.Coordinates
#print axioms HodgeAllK.Clique
#print axioms HodgeAllK.common
#print axioms HodgeAllK.mem_common
#print axioms HodgeAllK.notMem_of_common
#print axioms HodgeAllK.clique_insert
#print axioms HodgeAllK.selected
#print axioms HodgeAllK.project
#print axioms HodgeAllK.hom_project
#print axioms HodgeAllK.pointwise_gram
#print axioms HodgeAllK.lap_selected
#print axioms HodgeAllK.lap_selected.bd_ext_eq_raw
#print axioms HodgeAllK.ext_lap
#print axioms HodgeAllK.eq_ext_eigen
#print axioms HodgeAllK.clique_of_support
#print axioms HodgeAllK.sign_ne
#print axioms HodgeAllK.pair_facet_sum
#print axioms HodgeAllK.paired_signs

-- HodgeAllK.Local
#print axioms HodgeAllK.not_clique_pair
#print axioms HodgeAllK.single_nonedge
#print axioms HodgeAllK.partner
#print axioms HodgeAllK.vertexSupport
#print axioms HodgeAllK.mem_vertexSupport
#print axioms HodgeAllK.contr_support
#print axioms HodgeAllK.no_near_miss

-- HodgeAllK.Integrality
#print axioms HodgeAllK.common_of_no_miss
#print axioms HodgeAllK.mem_visible
#print axioms HodgeAllK.common_of_misses_subset
#print axioms HodgeAllK.nonclique_contribution
#print axioms HodgeAllK.support_card
#print axioms HodgeAllK.integrality

-- HodgeAllK.Restriction
#print axioms HodgeAllK.clique_visible
#print axioms HodgeAllK.restrictU
#print axioms HodgeAllK.restrictU_ext
#print axioms HodgeAllK.erase_visible
#print axioms HodgeAllK.restrict_coface
#print axioms HodgeAllK.mixed_gram
#print axioms HodgeAllK.u_restriction

-- HodgeAllK.Elementary
#print axioms HodgeAllK.support
#print axioms HodgeAllK.mem_support
#print axioms HodgeAllK.Elementary
#print axioms HodgeAllK.elementary_at
#print axioms HodgeAllK.elementary_exists
#print axioms HodgeAllK.u_constancy
#print axioms HodgeAllK.raw_u_constancy
#print axioms HodgeAllK.J
#print axioms HodgeAllK.apex_visible
#print axioms HodgeAllK.j_constancy

-- HodgeAllK.Necessity
#print axioms HodgeAllK.const_on_component
#print axioms HodgeAllK.coface_exists
#print axioms HodgeAllK.component_contractions
#print axioms HodgeAllK.elementary_join
#print axioms HodgeAllK.support_successor
#print axioms HodgeAllK.join_of_equality

-- HodgeAllK.Cone
#print axioms HodgeAllK.inside
#print axioms HodgeAllK.raise
#print axioms HodgeAllK.raise_hom
#print axioms HodgeAllK.raise_support
#print axioms HodgeAllK.bd_inside
#print axioms HodgeAllK.contr_outside
#print axioms HodgeAllK.raise_adjoint
#print axioms HodgeAllK.contr_raise
#print axioms HodgeAllK.raise_bd
#print axioms HodgeAllK.norm_raise
#print axioms HodgeAllK.raise_orthogonal
#print axioms HodgeAllK.norm_scale_sub
#print axioms HodgeAllK.norm_bd_raise

-- HodgeAllK.Induced
#print axioms HodgeAllK.inClique
#print axioms HodgeAllK.topOn
#print axioms HodgeAllK.selected_univ
#print axioms HodgeAllK.topOn_univ
#print axioms HodgeAllK.topOn_nonneg
#print axioms HodgeAllK.rayleigh_on
#print axioms HodgeAllK.topOn_mono
#print axioms HodgeAllK.induced_downClosed
#print axioms HodgeAllK.induced_block
#print axioms HodgeAllK.topOn_step
#print axioms HodgeAllK.dual_bound
#print axioms HodgeAllK.project_energy
#print axioms HodgeAllK.dual_attained
#print axioms HodgeAllK.cone_bound

-- HodgeAllK.Joins
#print axioms HodgeAllK.Parts
#print axioms HodgeAllK.parts_iff
#print axioms HodgeAllK.add_part
#print axioms HodgeAllK.join_bound
#print axioms HodgeAllK.join_sufficiency

-- HodgeAllK.GraphBase
#print axioms HodgeAllK.padded
#print axioms HodgeAllK.paddedDecidable
#print axioms HodgeAllK.padded_faces
#print axioms HodgeAllK.padded_lambda
#print axioms HodgeAllK.induced_graph_value
#print axioms HodgeAllK.augmented_step
#print axioms HodgeAllK.graph_base

-- HodgeAllK.Descent
#print axioms HodgeAllK.cobd_external
#print axioms HodgeAllK.induced_coordinate
#print axioms HodgeAllK.rayleigh_identity
#print axioms HodgeAllK.clique_parts
#print axioms HodgeAllK.topOn_pos_of_clique
#print axioms HodgeAllK.common_disjoint
#print axioms HodgeAllK.lemma_A
#print axioms HodgeAllK.lemma_A_augmented
#print axioms HodgeAllK.gll

-- HodgeAllK.Classification
#print axioms HodgeAllK.NecessaryAt
#print axioms HodgeAllK.unpad_parts
#print axioms HodgeAllK.induction_step
#print axioms HodgeAllK.nonzero_apex
#print axioms HodgeAllK.necessity_by_induction
#print axioms HodgeAllK.main_theorem
#print axioms HodgeAllK.topOn_ceiling
#print axioms HodgeAllK.induced_support_join
#print axioms HodgeAllK.support_form

-- HodgeAllK.Examples
#print axioms HodgeAllK.complete_value
#print axioms HodgeAllK.fullBoundary
#print axioms HodgeAllK.firstFacet
#print axioms HodgeAllK.fullBoundary_first
#print axioms HodgeAllK.fullBoundary_eigen
#print axioms HodgeAllK.SimplexConclusion
#print axioms HodgeAllK.simplex_instance
#print axioms HodgeAllK.triangle_k1
#print axioms HodgeAllK.tetrahedron_k2

-- HodgeMonotonicity.Exterior
#print axioms HodgeMonotonicity.Ext
#print axioms HodgeMonotonicity.insertSign
#print axioms HodgeMonotonicity.insertSign_mul_self
#print axioms HodgeMonotonicity.insertSign_sq
#print axioms HodgeMonotonicity.insertSign_insert
#print axioms HodgeMonotonicity.insertSign_anticomm
#print axioms HodgeMonotonicity.insertSign_cross
#print axioms HodgeMonotonicity.wedge
#print axioms HodgeMonotonicity.contr
#print axioms HodgeMonotonicity.cobd
#print axioms HodgeMonotonicity.bd
#print axioms HodgeMonotonicity.ip
#print axioms HodgeMonotonicity.nsq
#print axioms HodgeMonotonicity.ip_comm
#print axioms HodgeMonotonicity.nsq_nonneg
#print axioms HodgeMonotonicity.nsq_eq
#print axioms HodgeMonotonicity.sum_mem_eq
#print axioms HodgeMonotonicity.ip_wedge
#print axioms HodgeMonotonicity.ip_cobd
#print axioms HodgeMonotonicity.contr_contr_anticomm
#print axioms HodgeMonotonicity.contr_wedge_anticomm
#print axioms HodgeMonotonicity.contr_apply
#print axioms HodgeMonotonicity.wedge_apply
#print axioms HodgeMonotonicity.contr_bd_apply
#print axioms HodgeMonotonicity.contr_cobd_apply
#print axioms HodgeMonotonicity.wedge_bd_apply
#print axioms HodgeMonotonicity.bd_bd
#print axioms HodgeMonotonicity.hodge_op
#print axioms HodgeMonotonicity.nsq_cobd_add_nsq_bd
#print axioms HodgeMonotonicity.cobd_cobd
#print axioms HodgeMonotonicity.bd_contr
#print axioms HodgeMonotonicity.contr_cobd
#print axioms HodgeMonotonicity.sum_nsq_contr
#print axioms HodgeMonotonicity.Hom
#print axioms HodgeMonotonicity.Hom.wedge
#print axioms HodgeMonotonicity.Hom.cobd
#print axioms HodgeMonotonicity.Hom.contr
#print axioms HodgeMonotonicity.Hom.bd
#print axioms HodgeMonotonicity.Hom.sum_card

-- HodgeMonotonicity.Basic
#print axioms HodgeMonotonicity.Face
#print axioms HodgeMonotonicity.Chain
#print axioms HodgeMonotonicity.Chain.ext
#print axioms HodgeMonotonicity.Chain.ext_face
#print axioms HodgeMonotonicity.Chain.hom
#print axioms HodgeMonotonicity.Chain.ext_eq_of_hom
#print axioms HodgeMonotonicity.sum_face
#print axioms HodgeMonotonicity.maskVec
#print axioms HodgeMonotonicity.normSq
#print axioms HodgeMonotonicity.chainInner
#print axioms HodgeMonotonicity.normSq_eq_nsq
#print axioms HodgeMonotonicity.chainInner_eq_ip
#print axioms HodgeMonotonicity.normSq_nonneg
#print axioms HodgeMonotonicity.boundary
#print axioms HodgeMonotonicity.boundary0
#print axioms HodgeMonotonicity.coface
#print axioms HodgeMonotonicity.upQuad
#print axioms HodgeMonotonicity.fullFaces
#print axioms HodgeMonotonicity.downQuad
#print axioms HodgeMonotonicity.cobd_ext_eq_coface
#print axioms HodgeMonotonicity.bd_ext_eq
#print axioms HodgeMonotonicity.upQuad_eq
#print axioms HodgeMonotonicity.downQuad_eq
#print axioms HodgeMonotonicity.cobd_eq_sum
#print axioms HodgeMonotonicity.downQuad_succ
#print axioms HodgeMonotonicity.downQuad_zero

-- HodgeMonotonicity.HodgeIdentity
#print axioms HodgeMonotonicity.upQuad_full_eq_nsq
#print axioms HodgeMonotonicity.hodge_identity

-- HodgeMonotonicity.RawMain
#print axioms HodgeMonotonicity.wt
#print axioms HodgeMonotonicity.wt_mul_self
#print axioms HodgeMonotonicity.restr
#print axioms HodgeMonotonicity.Hom.restr
#print axioms HodgeMonotonicity.sum_split
#print axioms HodgeMonotonicity.nsq_restr
#print axioms HodgeMonotonicity.ip_restr
#print axioms HodgeMonotonicity.nsq_sub_nonneg
#print axioms HodgeMonotonicity.stepA
#print axioms HodgeMonotonicity.Qsum
#print axioms HodgeMonotonicity.stepB
#print axioms HodgeMonotonicity.omegaN
#print axioms HodgeMonotonicity.omega_eq
#print axioms HodgeMonotonicity.stepC
#print axioms HodgeMonotonicity.stepD
#print axioms HodgeMonotonicity.nsq_neg
#print axioms HodgeMonotonicity.raw_main
#print axioms HodgeMonotonicity.sigmaSurplus
#print axioms HodgeMonotonicity.contrSlack
#print axioms HodgeMonotonicity.sigmaSurplus_nonneg
#print axioms HodgeMonotonicity.contrSlack_nonneg
#print axioms HodgeMonotonicity.bd_sub
#print axioms HodgeMonotonicity.raw_surplus

-- HodgeMonotonicity.RawHodge
#print axioms HodgeMonotonicity.ip_sq_le
#print axioms HodgeMonotonicity.cobd_lin
#print axioms HodgeMonotonicity.maskS
#print axioms HodgeMonotonicity.Hom.mask_S
#print axioms HodgeMonotonicity.nsq_maskS
#print axioms HodgeMonotonicity.ip_maskS_left
#print axioms HodgeMonotonicity.raw_hodge_pos
#print axioms HodgeMonotonicity.raw_hodge
#print axioms HodgeMonotonicity.raw_hodge_converse

-- HodgeMonotonicity.MainTheorem
#print axioms HodgeMonotonicity.DownClosed
#print axioms HodgeMonotonicity.upQuad_le_of_pred
#print axioms HodgeMonotonicity.upQuad_le_of_pred_of_one_le
#print axioms HodgeMonotonicity.contraction
#print axioms HodgeMonotonicity.contraction_ext
#print axioms HodgeMonotonicity.nsq_eq_zero_iff
#print axioms HodgeMonotonicity.normSq_sum_contraction
#print axioms HodgeMonotonicity.contraction_mem_cycles
#print axioms HodgeMonotonicity.Dterm
#print axioms HodgeMonotonicity.circ
#print axioms HodgeMonotonicity.cobd_contr_of_mem
#print axioms HodgeMonotonicity.cobd_contr_of_not_mem
#print axioms HodgeMonotonicity.sum_upQuad_contraction
#print axioms HodgeMonotonicity.circulation_identity
#print axioms HodgeMonotonicity.upQuad_eq_image
#print axioms HodgeMonotonicity.downClosed_raw
#print axioms HodgeMonotonicity.mem_image_val_iff
#print axioms HodgeMonotonicity.rawHyp
#print axioms HodgeMonotonicity.nsq_sub
#print axioms HodgeMonotonicity.maskVec_ext
#print axioms HodgeMonotonicity.surplus_identity
#print axioms HodgeMonotonicity.upQuad_compl_ge
#print axioms HodgeMonotonicity.cycle_space_inequality

-- HodgeMonotonicity.MaxEig
#print axioms HodgeMonotonicity.maxEig
#print axioms HodgeMonotonicity.eigenvalue_le_maxEig
#print axioms HodgeMonotonicity.maxEig_le_of_forall
#print axioms HodgeMonotonicity.maxEig_nonneg
#print axioms HodgeMonotonicity.eigenvector_dot
#print axioms HodgeMonotonicity.eigenvalue_eq_quad
#print axioms HodgeMonotonicity.maxEig_le_of_quad
#print axioms HodgeMonotonicity.quad_le_of_maxEig_le
#print axioms HodgeMonotonicity.maxEig_le_iff
#print axioms HodgeMonotonicity.maxEig_eq_of_rayleigh
#print axioms HodgeMonotonicity.sum_sub_of_zero
#print axioms HodgeMonotonicity.quad_sub_eq
#print axioms HodgeMonotonicity.dot_sub_le
#print axioms HodgeMonotonicity.extendZero
#print axioms HodgeMonotonicity.extendZero_dot
#print axioms HodgeMonotonicity.maxEig_submatrix_eq

-- HodgeMonotonicity.Matrices
#print axioms HodgeMonotonicity.vVec
#print axioms HodgeMonotonicity.vVec_eq
#print axioms HodgeMonotonicity.ext_single_face
#print axioms HodgeMonotonicity.vVec_eq_boundary
#print axioms HodgeMonotonicity.ip_single
#print axioms HodgeMonotonicity.ip_single'
#print axioms HodgeMonotonicity.ip_bd_eq
#print axioms HodgeMonotonicity.vVec_dot
#print axioms HodgeMonotonicity.vVec_eq_cobd
#print axioms HodgeMonotonicity.vVec_dot_down
#print axioms HodgeMonotonicity.upLaplacianMat
#print axioms HodgeMonotonicity.downLaplacianMat
#print axioms HodgeMonotonicity.quad_gram
#print axioms HodgeMonotonicity.gram_isHermitian
#print axioms HodgeMonotonicity.gram_posSemidef
#print axioms HodgeMonotonicity.isHermitian_upLaplacianMat
#print axioms HodgeMonotonicity.posSemidef_upLaplacianMat
#print axioms HodgeMonotonicity.isHermitian_downLaplacianMat
#print axioms HodgeMonotonicity.posSemidef_downLaplacianMat
#print axioms HodgeMonotonicity.upLaplacianMat_quad
#print axioms HodgeMonotonicity.downLaplacianMat_quad
#print axioms HodgeMonotonicity.downLaplacianMat_quad'
#print axioms HodgeMonotonicity.maskMat
#print axioms HodgeMonotonicity.maskMat_quad
#print axioms HodgeMonotonicity.maskMat_isHermitian
#print axioms HodgeMonotonicity.maskMat_posSemidef
#print axioms HodgeMonotonicity.hodgeLaplacianMat
#print axioms HodgeMonotonicity.hodgeLaplacianSub
#print axioms HodgeMonotonicity.isHermitian_hodgeLaplacianMat
#print axioms HodgeMonotonicity.posSemidef_hodgeLaplacianMat
#print axioms HodgeMonotonicity.posSemidef_hodgeLaplacianSub
#print axioms HodgeMonotonicity.isHermitian_hodgeLaplacianSub
#print axioms HodgeMonotonicity.hodgeLaplacianMat_quad
#print axioms HodgeMonotonicity.dotProduct_self_eq_normSq

-- HodgeMonotonicity.Eigenvalues
#print axioms HodgeMonotonicity.typed_hodge_le
#print axioms HodgeMonotonicity.typed_hodge_converse
#print axioms HodgeMonotonicity.maxEig_upLaplacianMat_le
#print axioms HodgeMonotonicity.vVec_eq_zero_of_not_mem
#print axioms HodgeMonotonicity.upLaplacianMat_eq_zero_off
#print axioms HodgeMonotonicity.upLaplacianSub
#print axioms HodgeMonotonicity.posSemidef_upLaplacianSub
#print axioms HodgeMonotonicity.maxEig_subcomplex_upLaplacian_eq
#print axioms HodgeMonotonicity.maxEig_hodgeLaplacianMat_eq
#print axioms HodgeMonotonicity.hodgeLaplacianSub_eq
#print axioms HodgeMonotonicity.maxEig_hodgeLaplacianSub_eq
#print axioms HodgeMonotonicity.maxEig_upLaplacianMat_le_of_one_le
#print axioms HodgeMonotonicity.maxEig_hodgeLaplacianMat_eq_of_one_le

-- HodgeMonotonicity.Helmholtzian
#print axioms HodgeMonotonicity.cliqueFaces
#print axioms HodgeMonotonicity.graphEdges
#print axioms HodgeMonotonicity.cliqueTriangles
#print axioms HodgeMonotonicity.mem_cliqueFaces
#print axioms HodgeMonotonicity.downClosed_cliqueFaces
#print axioms HodgeMonotonicity.downClosed_graph
#print axioms HodgeMonotonicity.vertexFace
#print axioms HodgeMonotonicity.vertexFace_bijective
#print axioms HodgeMonotonicity.vertexVec
#print axioms HodgeMonotonicity.pair_inj
#print axioms HodgeMonotonicity.edgePairs
#print axioms HodgeMonotonicity.edges_image_val
#print axioms HodgeMonotonicity.cobd_pair
#print axioms HodgeMonotonicity.lap_quad_eq_pairs
#print axioms HodgeMonotonicity.upQuad_graphEdges
#print axioms HodgeMonotonicity.upQuad_graphEdges_eq_lapMatrix
#print axioms HodgeMonotonicity.maxEig_upLaplacianMat_graph_eq
#print axioms HodgeMonotonicity.helmholtzianMat
#print axioms HodgeMonotonicity.helmholtzianSub
#print axioms HodgeMonotonicity.isHermitian_helmholtzianMat
#print axioms HodgeMonotonicity.isHermitian_helmholtzianSub
#print axioms HodgeMonotonicity.maxEig_helmholtzianMat_eq_lap
#print axioms HodgeMonotonicity.maxEig_helmholtzianSub_eq_lap
#print axioms HodgeMonotonicity.matrix_eq_of_quad_eq
#print axioms HodgeMonotonicity.vertexVec_comp_symm
#print axioms HodgeMonotonicity.upLaplacianMat_graphEdges_eq_lapMatrix

-- HodgeMonotonicity.EqualityTools
#print axioms HodgeMonotonicity.lapQ
#print axioms HodgeMonotonicity.lapQ_eq
#print axioms HodgeMonotonicity.lapQ_nonneg
#print axioms HodgeMonotonicity.dot_self_eq
#print axioms HodgeMonotonicity.dot_self_nonneg
#print axioms HodgeMonotonicity.dot_self_pos
#print axioms HodgeMonotonicity.sum_sum_sq_sub
#print axioms HodgeMonotonicity.lapQ_add_compl
#print axioms HodgeMonotonicity.lap_quad_le_card
#print axioms HodgeMonotonicity.maxEig_lap_le_card
#print axioms HodgeMonotonicity.maxEig_lap_nonneg
#print axioms HodgeMonotonicity.lap_rayleigh
#print axioms HodgeMonotonicity.onesMat
#print axioms HodgeMonotonicity.onesMat_mulVec
#print axioms HodgeMonotonicity.lap_add_lap_compl
#print axioms HodgeMonotonicity.lap_compl_mulVec_of_eig
#print axioms HodgeMonotonicity.sum_set_subtype
#print axioms HodgeMonotonicity.lapQ_induce
#print axioms HodgeMonotonicity.lapQ_split
#print axioms HodgeMonotonicity.extSet
#print axioms HodgeMonotonicity.extSet_restrict
#print axioms HodgeMonotonicity.extSet_zero
#print axioms HodgeMonotonicity.dot_restrict
#print axioms HodgeMonotonicity.maxEig_induce_le
#print axioms HodgeMonotonicity.le_maxEig_of_quad
#print axioms HodgeMonotonicity.mulVec_eq_of_quad_eq
#print axioms HodgeMonotonicity.exists_mulVec_eq_maxEig
#print axioms HodgeMonotonicity.maxEig_of_isEmpty
#print axioms HodgeMonotonicity.edgeMat
#print axioms HodgeMonotonicity.edgeMat_eq
#print axioms HodgeMonotonicity.insertSign_single_of_lt
#print axioms HodgeMonotonicity.insertSign_single_of_gt
#print axioms HodgeMonotonicity.edgeMat_self
#print axioms HodgeMonotonicity.edgeMat_of_lt
#print axioms HodgeMonotonicity.edgeMat_of_gt
#print axioms HodgeMonotonicity.edgeMat_antisymm
#print axioms HodgeMonotonicity.ext_add
#print axioms HodgeMonotonicity.ext_smul
#print axioms HodgeMonotonicity.edgeMat_add
#print axioms HodgeMonotonicity.edgeMat_smul
#print axioms HodgeMonotonicity.face1_eq
#print axioms HodgeMonotonicity.chain_eq_edgeMat
#print axioms HodgeMonotonicity.chain_eq_of_edgeMat
#print axioms HodgeMonotonicity.matChain
#print axioms HodgeMonotonicity.matChain_pair
#print axioms HodgeMonotonicity.matChain_ext_pair
#print axioms HodgeMonotonicity.edgeMat_matChain
#print axioms HodgeMonotonicity.matChain_edgeMat
#print axioms HodgeMonotonicity.matChain_add
#print axioms HodgeMonotonicity.matChain_smul
#print axioms HodgeMonotonicity.edgeMat_eq_zero_iff
#print axioms HodgeMonotonicity.edgeMat_row
#print axioms HodgeMonotonicity.bd_ext_single
#print axioms HodgeMonotonicity.rowsum_eq_neg_bd
#print axioms HodgeMonotonicity.downQuad_one_eq_zero_iff
#print axioms HodgeMonotonicity.normSq_chain0
#print axioms HodgeMonotonicity.sign_cobd_eq_circ
#print axioms HodgeMonotonicity.cobd_sq_eq_circ_sq
#print axioms HodgeMonotonicity.card_three_eq
#print axioms HodgeMonotonicity.omegaN_three
