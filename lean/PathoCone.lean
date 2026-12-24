import Main
import BandLimitsSplit
import ComplexShellsSplit
import FixedLinesSplit
import KernelReductionSplit
import LiftCharactersSplit
import NormalizationPullbackSplit
import TestEnvelopeSplit
import TestCoverSplit
import CrystallineCongruenceSplit
import GaloisRepSplit
import CrystallineFrobRelSplit
import GRHBridge
import GRHPort
import ConeExport

/-! The cone of the declarations expounder stopped at its limits (timeouts of the mod8 run), for
reproducing them from scratch: base (by statements) and target (with proofs).
Run: see docs/design.md (lake env lean in grh-compact with cic-tools3 and reproofs_olean). -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#port_cone "CODE/mlcheck_states/patho/cone/base.sexp" "CODE/mlcheck_states/patho/cone/target.sexp" "AuxPair.realPairWeil_harmonicPoly" "Data.lineMultiplier_integral_and_small" "exists_dual_pairing_of_isHCParam" "TwistingData.root_lemma" "TwistingData.finrank_excessCond_le_volume" "Data.chain₂_pairTranslates_eq_smul_chain" "Data.IsGoodDatum.gaugeLe_markOperator_pow" "Lift.Chart.eventually_exists_coeff_eq_of_fixed" "isCrystalline_of_trace_limit" "sum_countTerm_marked_eq_definite" "HodgeTatePair.pairAlg._proof_24" "aicSubrings.exists_split_mayer_vietoris" "hodgeTateMap_galois_twist" "exists_crysPeriodAlgebra" "symbolClass_succ" "exists_analyticFamily_positiveBall" "exists_model" "exists_int_vector_harmonicPoly_eq" "Data.mul_fNatural_mem_rapidOfLevel_and_hol" "DividedSplitting.stdClassSum_inner_productForm_eq_zero" "Data.exists_test_form_inner_kernelForm" "CategoryTheory.Limits.colimitLimitToLimitColimit_surjective" "Data.gridParam_interlace._proof_1_9" "Data.hasGap_gridParam._proof_1_6" "Data.paramsCorrespond_grid._proof_1_28" "Data.exists_isSteep._proof_1_14" "Grading.exists_besselGroup_proj"
