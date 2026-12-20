import AllSeedsNumbers
import SeedConsequences
import FaceReduction
import FaceLeading
import OnlyFaces
import PointOrder
import AllDiagonal
import PathOrder
import OrdinaryMerge
import PolarOrder
import IdentifyPair
import WeightedCubic
import FoldBound
import Remaining
import CubicSpace
import GraphLift
import CommonChecked
import Filtration
import Refutation
import Precision
import Faces
import Seven

open Br4
#check kernel_eq_span
#check full_word_expansion
#check weighted
#check weighted_change
#check change_prefix
#check Laws.engel
#check Laws.short_laws
#check face_count
#check small_full
#check through_six
#check first_six_index
#check sum_row
#check sum_predicted
#check exponent_closed
#check order_le_six
#check numerical_orders
#print LargeSupport
#check factors_from_large
#check order_from_large
#print Seven.Bounds
#check Seven.factors
#check Seven.seven
#print axioms Br4.kernel_eq_span
#print axioms Br4.full_word_expansion
#print axioms Br4.weighted_change
#print axioms Br4.change_prefix
#print axioms Br4.Laws.engel
#print axioms Br4.Laws.short_laws
#print axioms Br4.face_count
#print axioms Br4.small_full
#print axioms Br4.through_six
#print axioms Br4.numerical_orders
#print axioms Br4.sum_row
#print axioms Br4.sum_predicted
#print axioms Br4.exponent_closed
#print axioms Br4.order_le_six
#print axioms Br4.factors_from_large
#print axioms Br4.order_from_large
#print axioms Br4.Seven.seven
#check Br4.whole_six_thirteen
#check Br4.full_six_thirteen
#check Br4.proper_six_thirteen
#check Br4.full_six_thirteen_ne
#check Br4.full_six_fourteen
#check Br4.proper_seven_thirteen
#print axioms Br4.full_six_thirteen_ne
#check Br4.D_recursion
#check Br4.adjoint_square
#check Br4.square_congr
#check Br4.own_square
#check Br4.weighted_D
#print axioms Br4.weighted_D
#check Br4.Star.verified
#print axioms Br4.Star.verified
#check Br4.Star.insertion
#print axioms Br4.Star.insertion
#check Br4.Star.insertion_with_tail
#print axioms Br4.Star.insertion_with_tail
#check Br4.Star.correction_shape
#print axioms Br4.Star.correction_shape
#check Br4.Star.edge_equality
#print axioms Br4.Star.edge_equality
#check Br4.Star.coincident_edges
#print axioms Br4.Star.coincident_edges
#check Br4.Star.glued_cancel
#print axioms Br4.Star.glued_cancel
#check Br4.Star.all_stars
#print axioms Br4.Star.all_stars

#check Lists.seventh_exact
#check through_seven
#check seven_seven
#check quotient_seven
#check group_support
#check reduction_by_support
#check cut_index
#check Marks.injective
#check Marks.cubic_relation
#check Marks.presentation
#check Marks.span_marked
#check Cubic.equivalence
#check Cubic.rank_identity
#check Eight.exact_eight
#check eighth_formula
#check eighth_lower
#check eighth_iff
#check seven_support_lower
#check certified_order_lower
#check B7_lower
#check B7_class_lower
#check B8_lower
#check missing_bits
#print Remaining
#check general_factors
#check general_order
#check order_only
#print axioms Br4.Lists.seventh_exact
#print axioms Br4.quotient_seven
#print axioms Br4.group_support
#print axioms Br4.reduction_by_support
#print axioms Br4.Marks.presentation
#print axioms Br4.Cubic.equivalence
#print axioms Br4.Cubic.rank_identity
#print axioms Br4.Eight.exact_eight
#print axioms Br4.eighth_formula
#print axioms Br4.eighth_iff
#print axioms Br4.eighth_lower
#print axioms Br4.certified_order_lower
#print axioms Br4.B7_lower
#print axioms Br4.B7_class_lower
#print axioms Br4.B8_lower
#print axioms Br4.general_factors
#print axioms Br4.general_order
#print axioms Br4.order_only

#check Marks.weighted_cubic
#check Marks.six_terms
#check Cubic.lift_test
#check Cubic.first_lower
#check joint_general_lower
#check class_lower
#check diagonal_iff
#check diagonal_through_eight
#check joint_cubic
#check order_by_tails
#check Eight.repeat_upper
#check Eight.rank7_interval
#print axioms Br4.Marks.weighted_cubic
#print axioms Br4.Marks.six_terms
#print axioms Br4.Cubic.first_lower
#print axioms Br4.diagonal_iff
#print axioms Br4.joint_cubic
#print axioms Br4.order_by_tails
#print axioms Br4.Eight.repeat_upper
#print axioms Br4.Eight.rank7_interval

#check Link.exchange
#check Eight.tail_zero
#check Eight.end_zero
#check Eight.upper601
#check Odd.correction
#check Odd.elementary
#check Odd.total_zero
#check Odd.short_zero
#check Odd.lifted_mem
#check Odd.last_mem
#check Odd.upper600
#check Odd.exact600
#check Odd.rank7_eight
#check full_through_eight
#check through_eight
#check factor_eight
#print bits8
#check quotient_eight
#check values8
#check order_seven
#print axioms Br4.Link.exchange
#print axioms Br4.Eight.tail_zero
#print axioms Br4.Eight.upper601
#print axioms Br4.Odd.correction
#print axioms Br4.Odd.elementary
#print axioms Br4.Odd.total_zero
#print axioms Br4.Odd.last_mem
#print axioms Br4.Odd.exact600
#print axioms Br4.full_through_eight
#print axioms Br4.through_eight
#print axioms Br4.factor_eight
#print axioms Br4.quotient_eight
#print axioms Br4.values8
#print axioms Br4.order_seven

#print Br4.Engel.In
#print Br4.QuotientBounds
#check Br4.Graded.jacobi
#check Br4.Graded.weighted_cubic_D
#check Br4.Graded.sigma_zero
#check Br4.Engel.deep_general
#check Br4.Engel.operator
#check Br4.Engel.central_degree_two
#check Br4.Engel.central
#check Br4.Engel.all_cubes
#check Br4.Engel.variation
#check Br4.Engel.derivative
#check Br4.Engel.triple_in
#check Br4.Engel.move_first
#check Br4.Engel.move_last
#check Br4.Engel.span
#check Br4.Engel.central_endpoint
#check Br4.Engel.reduce_item
#check Br4.Engel.portion_le
#check Br4.Engel.upper
#check Br4.Engel.outside
#check Br4.Scalar.compress
#check Br4.Scalar.local_formula
#check Br4.Scalar.sum_block
#check Br4.Scalar.scalar
#check Br4.Scalar.norm
#check Br4.Witness.operator_cube
#check Br4.Witness.Pair.exponent
#check Br4.Witness.filtered
#check Br4.Witness.stop
#check Br4.Witness.Setup.eval_item
#check Br4.Witness.vertex_read
#check Br4.Witness.edge_read
#check Br4.Witness.vertices
#check Br4.Witness.edges
#check Br4.Engel.exact_count
#check Br4.Engel.decomposition
#check Br4.Engel.lambda_class
#check Br4.Engel.class_bound
#check Br4.Engel.joint_factorization
#check Br4.Engel.pell_reduction
#check Br4.Engel.order_from_residual
#check Br4.Probes.unseen_vertex
#check Br4.Probes.kernel9
#check Br4.support_seven_nine
#check Br4.large_joint_floor
#check Br4.joint_eight_floor
#check Br4.Polar.choices_nodup
#check Br4.Polar.choices_iff
#check Br4.Polar.formula
#check Br4.Polar.other
#check Br4.Polar.mapped_R
#check Br4.Polar.annihilate
#check Br4.Polar.cardinal
#check Br4.Polar.onQuotient
#check Br4.Polar.profiles_span
#check Br4.Polar.cross_zero
#check Br4.Polar.kernel
#check Br4.Polar.ranks
#check Br4.Polar.reduced_product
#check Br4.Slide.slide
#check Br4.Slide.ordinary
#check Br4.Slide.final_pair
#check Br4.Slide.followed_pair
#check Br4.profile_formula
#check Br4.from_quotient
#check Br4.quotient_order
#check Br4.quotient_factors
#check Br4.rank_seven_total
#print axioms Br4.Graded.jacobi
#print axioms Br4.Graded.weighted_cubic_D
#print axioms Br4.Graded.sigma_zero
#print axioms Br4.Engel.deep_general
#print axioms Br4.Engel.operator
#print axioms Br4.Engel.central_degree_two
#print axioms Br4.Engel.central
#print axioms Br4.Engel.all_cubes
#print axioms Br4.Engel.variation
#print axioms Br4.Engel.derivative
#print axioms Br4.Engel.triple_in
#print axioms Br4.Engel.move_first
#print axioms Br4.Engel.move_last
#print axioms Br4.Engel.span
#print axioms Br4.Engel.central_endpoint
#print axioms Br4.Engel.reduce_item
#print axioms Br4.Engel.portion_le
#print axioms Br4.Engel.upper
#print axioms Br4.Engel.outside
#print axioms Br4.Scalar.compress
#print axioms Br4.Scalar.local_formula
#print axioms Br4.Scalar.sum_block
#print axioms Br4.Scalar.scalar
#print axioms Br4.Scalar.norm
#print axioms Br4.Witness.operator_cube
#print axioms Br4.Witness.Pair.exponent
#print axioms Br4.Witness.filtered
#print axioms Br4.Witness.stop
#print axioms Br4.Witness.Setup.eval_item
#print axioms Br4.Witness.vertex_read
#print axioms Br4.Witness.edge_read
#print axioms Br4.Witness.vertices
#print axioms Br4.Witness.edges
#print axioms Br4.Engel.exact_count
#print axioms Br4.Engel.decomposition
#print axioms Br4.Engel.lambda_class
#print axioms Br4.Engel.class_bound
#print axioms Br4.Engel.joint_factorization
#print axioms Br4.Engel.pell_reduction
#print axioms Br4.Engel.order_from_residual
#print axioms Br4.Probes.unseen_vertex
#print axioms Br4.Probes.kernel9
#print axioms Br4.support_seven_nine
#print axioms Br4.large_joint_floor
#print axioms Br4.joint_eight_floor
#print axioms Br4.Polar.choices_nodup
#print axioms Br4.Polar.choices_iff
#print axioms Br4.Polar.formula
#print axioms Br4.Polar.other
#print axioms Br4.Polar.mapped_R
#print axioms Br4.Polar.annihilate
#print axioms Br4.Polar.cardinal
#print axioms Br4.Polar.onQuotient
#print axioms Br4.Polar.profiles_span
#print axioms Br4.Polar.cross_zero
#print axioms Br4.Polar.kernel
#print axioms Br4.Polar.ranks
#print axioms Br4.Polar.reduced_product
#print axioms Br4.Slide.slide
#print axioms Br4.Slide.ordinary
#print axioms Br4.Slide.final_pair
#print axioms Br4.Slide.followed_pair
#print axioms Br4.profile_formula
#print axioms Br4.from_quotient
#print axioms Br4.quotient_order
#print axioms Br4.quotient_factors
#print axioms Br4.rank_seven_total

#print Br4.Polar.PathRanks
#print Br4.Polar.PathUpper
#print Br4.NextMark.Paired
#check Br4.Forms.four_slots
#check Br4.Forms.four_comb
#check Br4.Polar.four_word
#check Br4.Polar.four_profile
#check Br4.Polar.four_in_group
#check Br4.Polar.bad_zero
#check Br4.Polar.full_high
#check Br4.Polar.class_upper
#check Br4.Block.checked_zero
#check Br4.PairSpaces.kernel_eq
#check Br4.PairSpaces.endEquiv
#check Br4.PairSpaces.end_index
#check Br4.PairSpaces.merge
#check Br4.Plane.context_zero
#check Br4.Plane.allowed
#check Br4.Plane.read_layer
#check Br4.Plane.size
#check Br4.Plane.split_any
#check Br4.Plane.Fresh.retrieve_col
#check Br4.Plane.Fresh.trace_U
#check Br4.Plane.Fresh.base_bound
#check Br4.Plane.Fresh.cuts
#check Br4.Plane.Fresh.factor
#check Br4.Plane.Fresh.two_more
#check Br4.Plane.span_lower
#check Br4.Plane.visible_lower
#check Br4.Plane.multilinear_lower
#check Br4.Plane.diagonal_nine_floor
#check Br4.pell_order_lower
#check Br4.Polar.least_root
#check Br4.Polar.reindex
#check Br4.Polar.grouped
#check Br4.Polar.row_split
#check Br4.Polar.path_formula
#check Br4.Polar.order_of_paths
#check Br4.Plane.Double.lower
#check Br4.Plane.Three.recover_six
#check Br4.Plane.Three.lower
#check Br4.Plane.bundles_lower
#check Br4.Polar.read_expansion
#check Br4.Polar.double_in
#check Br4.Polar.profile_lower
#check Br4.Plane.Fresh.closed_sum
#check Br4.Plane.Fresh.outside_span
#check Br4.Plane.Three.bonus
#check Br4.Plane.Double.bonus
#check Br4.Plane.bundles_extra
#check Br4.Polar.detected_lower
#check Br4.Polar.visible_lower
#check Br4.Polar.remaining_bits
#check Br4.Polar.total_hidden
#check Br4.Polar.visible_total
#check Br4.Polar.guaranteed_joint
#check Br4.Polar.seven_deficits
#check Br4.Polar.order_lower
#check Br4.Polar.order_deficit
#check Br4.Polar.rank7_lower
#check Br4.Polar.rank8_lower
#check Br4.Polar.rank9_lower
#check Br4.Polar.top_lower
#check Br4.Polar.class_interval
#check Br4.Polar.seven_class
#check Br4.NextMark.extract_mul
#check Br4.NextMark.criterion
#check Br4.NextMark.evaluate
#check Br4.NextMark.any_word
#check Br4.NextMark.Paired.zero
#check Br4.NextMark.by_color
#check Br4.NextMark.Paired.kills_next
#check Br4.NextMark.Paired.on_element
#check Br4.NextMark.Paired.detect
#check Br4.Polar.factor_bound
#check Br4.Polar.joint_with_kernel
#check Br4.Polar.support_iff
#check Br4.Polar.order_iff
#check Br4.Polar.order
#print axioms Br4.Forms.four_slots
#print axioms Br4.Forms.four_comb
#print axioms Br4.Polar.four_word
#print axioms Br4.Polar.four_profile
#print axioms Br4.Polar.four_in_group
#print axioms Br4.Polar.bad_zero
#print axioms Br4.Polar.full_high
#print axioms Br4.Polar.class_upper
#print axioms Br4.Block.checked_zero
#print axioms Br4.PairSpaces.kernel_eq
#print axioms Br4.PairSpaces.endEquiv
#print axioms Br4.PairSpaces.end_index
#print axioms Br4.PairSpaces.merge
#print axioms Br4.Plane.context_zero
#print axioms Br4.Plane.allowed
#print axioms Br4.Plane.read_layer
#print axioms Br4.Plane.size
#print axioms Br4.Plane.split_any
#print axioms Br4.Plane.Fresh.retrieve_col
#print axioms Br4.Plane.Fresh.trace_U
#print axioms Br4.Plane.Fresh.base_bound
#print axioms Br4.Plane.Fresh.cuts
#print axioms Br4.Plane.Fresh.factor
#print axioms Br4.Plane.Fresh.two_more
#print axioms Br4.Plane.span_lower
#print axioms Br4.Plane.visible_lower
#print axioms Br4.Plane.multilinear_lower
#print axioms Br4.Plane.diagonal_nine_floor
#print axioms Br4.pell_order_lower
#print axioms Br4.Polar.least_root
#print axioms Br4.Polar.reindex
#print axioms Br4.Polar.grouped
#print axioms Br4.Polar.row_split
#print axioms Br4.Polar.path_formula
#print axioms Br4.Polar.order_of_paths
#print axioms Br4.Plane.Double.lower
#print axioms Br4.Plane.Three.recover_six
#print axioms Br4.Plane.Three.lower
#print axioms Br4.Plane.bundles_lower
#print axioms Br4.Polar.read_expansion
#print axioms Br4.Polar.double_in
#print axioms Br4.Polar.profile_lower
#print axioms Br4.Plane.Fresh.closed_sum
#print axioms Br4.Plane.Fresh.outside_span
#print axioms Br4.Plane.Three.bonus
#print axioms Br4.Plane.Double.bonus
#print axioms Br4.Plane.bundles_extra
#print axioms Br4.Polar.detected_lower
#print axioms Br4.Polar.visible_lower
#print axioms Br4.Polar.remaining_bits
#print axioms Br4.Polar.total_hidden
#print axioms Br4.Polar.visible_total
#print axioms Br4.Polar.guaranteed_joint
#print axioms Br4.Polar.seven_deficits
#print axioms Br4.Polar.order_lower
#print axioms Br4.Polar.order_deficit
#print axioms Br4.Polar.rank7_lower
#print axioms Br4.Polar.rank8_lower
#print axioms Br4.Polar.rank9_lower
#print axioms Br4.Polar.top_lower
#print axioms Br4.Polar.class_interval
#print axioms Br4.Polar.seven_class
#print axioms Br4.NextMark.extract_mul
#print axioms Br4.NextMark.criterion
#print axioms Br4.NextMark.evaluate
#print axioms Br4.NextMark.any_word
#print axioms Br4.NextMark.Paired.zero
#print axioms Br4.NextMark.by_color
#print axioms Br4.NextMark.Paired.kills_next
#print axioms Br4.NextMark.Paired.on_element
#print axioms Br4.NextMark.Paired.detect
#print axioms Br4.Polar.factor_bound
#print axioms Br4.Polar.joint_with_kernel
#print axioms Br4.Polar.support_iff
#print axioms Br4.Polar.order_iff
#print axioms Br4.Polar.order

#print Br4.RepeatedBounds
#check Br4.LV.Insertion.join_plus
#check Br4.LV.Insertion.split_rel
#check Br4.LV.Pair.delta
#check Br4.LV.Pair.end_decomp
#check Br4.Patch.cycle_ok
#check Br4.Patch.sep_ok
#check Br4.Patch.mod_ok
#check Br4.Patch.Policy.insert_norm
#check Br4.LV.TwoNew.descends
#check Br4.LV.TwoNew.cyclic
#check Br4.LV.Pair.odd_diff
#check Br4.LV.Insertion.iff_Q
#check Br4.LV.rot_rel
#check Br4.LV.rot_Q
#check Br4.LV.Pair.at_ends
#check Br4.LV.InJ.cyclic
#check Br4.LV.InJ.action
#check Br4.LV.alternating
#check Br4.LV.stable
#check Br4.LV.separated_kernel
#check Br4.LV.separated_image
#check Br4.LV.split_kernel
#check Br4.LV.split_trivial
#check Br4.LV.odd_injective
#check Br4.Compare.on_Q
#check Br4.Compare.insert_read
#check Br4.Compare.table
#check Br4.Compare.plus_zero
#check Br4.LV.split_plus
#check Br4.LV.split_disjoint
#check Br4.LV.Pair.odd_plus
#check Br4.LV.Pair.plus_fixed
#check Br4.Triples.empty_ok
#check Br4.Triples.block_ok
#check Br4.Triples.identity
#check Br4.LV.Quad.two_ends
#check Br4.LV.both_pairs
#check Br4.LV.TwoNew.contraction_kernel
#check Br4.LV.Quad.pull_J
#check Br4.LV.Quad.split_sum
#check Br4.LV.odd_scalar
#check Br4.LV.cube_zero_three
#check Br4.LV.separate_plus
#check Br4.LV.TwoNew.modified_zero
#check Br4.LV.TwoNew.mod_move
#check Br4.LV.TwoNew.obstruction
#check Br4.LV.witness_Q
#check Br4.LV.witness_special
#check Br4.LV.exists_special
#check Br4.LV.ordinary_cases
#check Br4.LV.TwoNew.join_Q
#check Br4.LV.TwoNew.mod_zero
#check Br4.LV.Pair.even_end
#check Br4.LV.kernel_dimension
#check Br4.LV.exact_image
#check Br4.LV.exact_dim
#check Br4.LV.exact_plus
#check Br4.LV.realize_kernel
#check Br4.LV.cubic_order
#check Br4.multilinear_order
#check Br4.diagonal_exact
#check Br4.diagonal_rank
#check Br4.Plane.visible_exact
#check Br4.Plane.invisible_exact
#check Br4.order_from_repetitions
#print axioms Br4.LV.Insertion.join_plus
#print axioms Br4.LV.Insertion.split_rel
#print axioms Br4.LV.Pair.delta
#print axioms Br4.LV.Pair.end_decomp
#print axioms Br4.Patch.cycle_ok
#print axioms Br4.Patch.sep_ok
#print axioms Br4.Patch.mod_ok
#print axioms Br4.Patch.Policy.insert_norm
#print axioms Br4.LV.TwoNew.descends
#print axioms Br4.LV.TwoNew.cyclic
#print axioms Br4.LV.Pair.odd_diff
#print axioms Br4.LV.Insertion.iff_Q
#print axioms Br4.LV.rot_rel
#print axioms Br4.LV.rot_Q
#print axioms Br4.LV.Pair.at_ends
#print axioms Br4.LV.InJ.cyclic
#print axioms Br4.LV.InJ.action
#print axioms Br4.LV.alternating
#print axioms Br4.LV.stable
#print axioms Br4.LV.separated_kernel
#print axioms Br4.LV.separated_image
#print axioms Br4.LV.split_kernel
#print axioms Br4.LV.split_trivial
#print axioms Br4.LV.odd_injective
#print axioms Br4.Compare.on_Q
#print axioms Br4.Compare.insert_read
#print axioms Br4.Compare.table
#print axioms Br4.Compare.plus_zero
#print axioms Br4.LV.split_plus
#print axioms Br4.LV.split_disjoint
#print axioms Br4.LV.Pair.odd_plus
#print axioms Br4.LV.Pair.plus_fixed
#print axioms Br4.Triples.empty_ok
#print axioms Br4.Triples.block_ok
#print axioms Br4.Triples.identity
#print axioms Br4.LV.Quad.two_ends
#print axioms Br4.LV.both_pairs
#print axioms Br4.LV.TwoNew.contraction_kernel
#print axioms Br4.LV.Quad.pull_J
#print axioms Br4.LV.Quad.split_sum
#print axioms Br4.LV.odd_scalar
#print axioms Br4.LV.cube_zero_three
#print axioms Br4.LV.separate_plus
#print axioms Br4.LV.TwoNew.modified_zero
#print axioms Br4.LV.TwoNew.mod_move
#print axioms Br4.LV.TwoNew.obstruction
#print axioms Br4.LV.witness_Q
#print axioms Br4.LV.witness_special
#print axioms Br4.LV.exists_special
#print axioms Br4.LV.ordinary_cases
#print axioms Br4.LV.TwoNew.join_Q
#print axioms Br4.LV.TwoNew.mod_zero
#print axioms Br4.LV.Pair.even_end
#print axioms Br4.LV.kernel_dimension
#print axioms Br4.LV.exact_image
#print axioms Br4.LV.exact_dim
#print axioms Br4.LV.exact_plus
#print axioms Br4.LV.realize_kernel
#print axioms Br4.LV.cubic_order
#print axioms Br4.multilinear_order
#print axioms Br4.diagonal_exact
#print axioms Br4.diagonal_rank
#print axioms Br4.Plane.visible_exact
#print axioms Br4.Plane.invisible_exact
#print axioms Br4.order_from_repetitions

-- Repeated profiles and reduction to relations and tests.
#check Br4.Fold.square_Q
#check Br4.Fold.root_Q
#check Br4.Fold.family_image
#check Br4.Fold.merge
#check Br4.Fold.merge_zero
#check Br4.Fold.last_choice
#check Br4.Fold.triples_merge
#check Br4.Fold.doubles_merge
#check Br4.Fold.last_pair
#check Br4.LV.Third.sym_Q
#check Br4.LV.Third.end_merge
#check Br4.LV.Third.special
#check Br4.Fold.triple_swap
#check Br4.LV.Cancels.bound
#check Br4.Fold.twins_bound
#check Br4.Fold.any_triples_bound
#check Br4.Polar.linear_family
#check Br4.Polar.profile_dimension
#check Br4.Polar.even_exact
#check Br4.Polar.line_bound
#check Br4.Fold.OneLine.unique
#check Br4.Fold.both_merge
#check Br4.Fold.many
#check Br4.Fold.exchange
#check Br4.Fold.point_order
#check Br4.LV.Third.complete_kill
#check Br4.LV.all_difference
#check Br4.LV.add_triple
#check Br4.LV.Third.sweep_color
#check Br4.LV.two_triples
#check Br4.LV.Vanishes.rank
#check Br4.Fold.read_all
#check Br4.Fold.vanishing
#check Br4.Fold.key_member
#check Br4.Fold.key_bound
#check Br4.Polar.map_profile_bound
#check Br4.Polar.compatible
#check Br4.NextMark.component_congr
#check Br4.NextMark.pure_Q
#check Br4.NextMark.doubled_zero
#check Br4.Polar.point_unseen
#check Br4.Polar.point_in_kernel
#check Br4.Polar.repeated_exact
#check Br4.Polar.point_generates
#check Br4.Polar.chosen_card
#check Br4.Polar.faces_span
#check Br4.Polar.basis_card
#check Br4.Polar.collective_eq
#check Br4.Polar.row_from_points
#check Br4.Polar.Points.bounds
#check Br4.Polar.Points.order
#print axioms Br4.Fold.square_Q
#print axioms Br4.Fold.root_Q
#print axioms Br4.Fold.family_image
#print axioms Br4.Fold.merge
#print axioms Br4.Fold.merge_zero
#print axioms Br4.Fold.last_choice
#print axioms Br4.Fold.triples_merge
#print axioms Br4.Fold.doubles_merge
#print axioms Br4.Fold.last_pair
#print axioms Br4.LV.Third.sym_Q
#print axioms Br4.LV.Third.end_merge
#print axioms Br4.LV.Third.special
#print axioms Br4.Fold.triple_swap
#print axioms Br4.LV.Cancels.bound
#print axioms Br4.Fold.twins_bound
#print axioms Br4.Fold.any_triples_bound
#print axioms Br4.Polar.linear_family
#print axioms Br4.Polar.profile_dimension
#print axioms Br4.Polar.even_exact
#print axioms Br4.Polar.line_bound
#print axioms Br4.Fold.OneLine.unique
#print axioms Br4.Fold.both_merge
#print axioms Br4.Fold.many
#print axioms Br4.Fold.exchange
#print axioms Br4.Fold.point_order
#print axioms Br4.LV.Third.complete_kill
#print axioms Br4.LV.all_difference
#print axioms Br4.LV.add_triple
#print axioms Br4.LV.Third.sweep_color
#print axioms Br4.LV.two_triples
#print axioms Br4.LV.Vanishes.rank
#print axioms Br4.Fold.read_all
#print axioms Br4.Fold.vanishing
#print axioms Br4.Fold.key_member
#print axioms Br4.Fold.key_bound
#print axioms Br4.Polar.map_profile_bound
#print axioms Br4.Polar.compatible
#print axioms Br4.NextMark.component_congr
#print axioms Br4.NextMark.pure_Q
#print axioms Br4.NextMark.doubled_zero
#print axioms Br4.Polar.point_unseen
#print axioms Br4.Polar.point_in_kernel
#print axioms Br4.Polar.repeated_exact
#print axioms Br4.Polar.point_generates
#print axioms Br4.Polar.chosen_card
#print axioms Br4.Polar.faces_span
#print axioms Br4.Polar.basis_card
#print axioms Br4.Polar.collective_eq
#print axioms Br4.Polar.row_from_points
#print axioms Br4.Polar.Points.bounds
#print axioms Br4.Polar.Points.order

-- Unconditional all-rank lower bounds and independence.
#check Br4.Polar.DoublePlan.nonzero
#check Br4.Polar.one_double_test
#check Br4.Polar.first_repeated
#check Br4.NextMark.usage_high
#check Br4.NextMark.Paired.short
#check Br4.Polar.mismatch
#check Br4.Polar.other_profiles
#check Br4.NextMark.feed_mul
#check Br4.NextMark.ordered_mark
#check Br4.NextMark.capture_at
#check Br4.NextMark.Local.three
#check Br4.NextMark.marked_tiles
#check Br4.NextMark.read_stages
#check Br4.NextMark.circuit_exists
#check Br4.NextMark.Layout.formula
#check Br4.NextMark.Layout.colored
#check Br4.NextMark.last_read
#check Br4.NextMark.FirstTwo.peel
#check Br4.NextMark.circuit_pass
#check Br4.NextMark.triple_detect
#check Br4.NextMark.top_detect
#check Br4.NextMark.double_signal
#check Br4.NextMark.triple_signal
#check Br4.NextMark.top_signal
#check Br4.NextMark.all_signals
#check Br4.Polar.collective_lower
#check Br4.Polar.repeated_lower
#check Br4.all_rows_lower
#check Br4.all_support_lower
#check Br4.all_factors_lower
#check Br4.all_order_lower
#check Br4.numerical_lower
#check Br4.Polar.FaceEquations.points
#check Br4.Polar.FaceEquations.order
#check Br4.Polar.FaceEquations.factors
#check Br4.Polar.FaceEquations.nilpotency
#print axioms Br4.Polar.DoublePlan.nonzero
#print axioms Br4.Polar.one_double_test
#print axioms Br4.Polar.first_repeated
#print axioms Br4.NextMark.usage_high
#print axioms Br4.NextMark.Paired.short
#print axioms Br4.Polar.mismatch
#print axioms Br4.Polar.other_profiles
#print axioms Br4.NextMark.feed_mul
#print axioms Br4.NextMark.ordered_mark
#print axioms Br4.NextMark.capture_at
#print axioms Br4.NextMark.Local.three
#print axioms Br4.NextMark.marked_tiles
#print axioms Br4.NextMark.read_stages
#print axioms Br4.NextMark.circuit_exists
#print axioms Br4.NextMark.Layout.formula
#print axioms Br4.NextMark.Layout.colored
#print axioms Br4.NextMark.last_read
#print axioms Br4.NextMark.FirstTwo.peel
#print axioms Br4.NextMark.circuit_pass
#print axioms Br4.NextMark.triple_detect
#print axioms Br4.NextMark.top_detect
#print axioms Br4.NextMark.double_signal
#print axioms Br4.NextMark.triple_signal
#print axioms Br4.NextMark.top_signal
#print axioms Br4.NextMark.all_signals
#print axioms Br4.Polar.collective_lower
#print axioms Br4.Polar.repeated_lower
#print axioms Br4.all_rows_lower
#print axioms Br4.all_support_lower
#print axioms Br4.all_factors_lower
#print axioms Br4.all_order_lower
#print axioms Br4.numerical_lower
#print axioms Br4.Polar.FaceEquations.points
#print axioms Br4.Polar.FaceEquations.order
#print axioms Br4.Polar.FaceEquations.factors
#print axioms Br4.Polar.FaceEquations.nilpotency

-- Weighted substitutions, folded faces and the one-mark correction
#print Br4.Face.Seed
#print Br4.Face.SeedsUpTo
#check Br4.Face.specialize
#check Br4.Face.enlarge
#check Br4.Face.collapse
#check Br4.Face.Root.correction
#check Br4.Face.Root.projected
#check Br4.Face.Root.odd_cuts
#check Br4.Face.Root.norm_rows
#check Br4.Face.Root.lift_relation
#check Br4.Face.Root.odd_lift
#check Br4.Face.seven
#check Br4.Face.of_seeds
#check Br4.Face.equivalence
#check Br4.full_through_ten
#check Br4.through_ten
#check Br4.first_ten_index
#check Br4.new_factors
#check Br4.quotient_values
#check Br4.numerical_of_seeds
#print axioms Br4.Face.specialize
#print axioms Br4.Face.enlarge
#print axioms Br4.Face.collapse
#print axioms Br4.Face.Root.correction
#print axioms Br4.Face.Root.projected
#print axioms Br4.Face.Root.odd_cuts
#print axioms Br4.Face.Root.norm_rows
#print axioms Br4.Face.Root.lift_relation
#print axioms Br4.Face.Root.odd_lift
#print axioms Br4.Face.seven
#print axioms Br4.Face.of_seeds
#print axioms Br4.Face.equivalence
#print axioms Br4.full_through_ten
#print axioms Br4.through_ten
#print axioms Br4.first_ten_index
#print axioms Br4.new_factors
#print axioms Br4.quotient_values
#print axioms Br4.numerical_of_seeds

-- The arities 3 modulo 4 and the three distinguished letters
#print Br4.Cyclic.mixed
#print Br4.Cyclic.admissible
#print Br4.Cyclic.matchesStar
#print Br4.Cyclic.ThreeReadings
#print Br4.Cyclic.UpTo
#check Br4.Face.Root.excess_end
#check Br4.Face.Root.resolved
#check Br4.Face.Root.eval_excess
#check Br4.Face.Root.fold_profile
#check Br4.Face.seed_three
#check Br4.Face.remaining_iff
#check Br4.full_first_repeated
#check Br4.full_second_repeated
#check Br4.Cyclic.valid
#check Br4.Cyclic.identity
#check Br4.Cyclic.mixed_full
#check Br4.Cyclic.cyclic_wall
#check Br4.Cyclic.intersect
#check Br4.Cyclic.seed_of_triples
#check Br4.Cyclic.seed_of_readings
#check Br4.Cyclic.from_readings
#check Br4.Cyclic.finish
#check Br4.Cyclic.numeric
#print axioms Br4.Face.Root.excess_end
#print axioms Br4.Face.Root.resolved
#print axioms Br4.Face.Root.eval_excess
#print axioms Br4.Face.Root.fold_profile
#print axioms Br4.Face.seed_three
#print axioms Br4.Face.remaining_iff
#print axioms Br4.full_first_repeated
#print axioms Br4.full_second_repeated
#print axioms Br4.Cyclic.valid
#print axioms Br4.Cyclic.identity
#print axioms Br4.Cyclic.mixed_full
#print axioms Br4.Cyclic.cyclic_wall
#print axioms Br4.Cyclic.intersect
#print axioms Br4.Cyclic.seed_of_triples
#print axioms Br4.Cyclic.seed_of_readings
#print axioms Br4.Cyclic.from_readings
#print axioms Br4.Cyclic.finish
#print axioms Br4.Cyclic.numeric

-- Final unconditional theorems. Indices on L start at zero.
#print Br4.Cyclic.ScalarRule
#print Br4.Polar.FaceEquations
#print Br4.exponent
#print Br4.closed
#print Br4.predicted
#print Br4.layerOrders
#check Br4.Cyclic.marked
#check Br4.Cyclic.mixed_op
#check Br4.Cyclic.poly_Q
#check Br4.Cyclic.edge_mixed
#check Br4.Cyclic.probe_component
#check Br4.Cyclic.relative
#check Br4.Cyclic.ordinary
#check Br4.Cyclic.transfer_read
#check Br4.Cyclic.readings
#check Br4.Cyclic.Scan.start
#check Br4.Cyclic.Scan.period
#check Br4.Cyclic.Scan.vanish
#check Br4.Cyclic.scalar_rule
#check Br4.Face.all_seeds
#check Br4.Polar.all_faces
#check Br4.all_order
#check Br4.all_factors
#check Br4.all_nilpotency
#check Br4.orders_789
#check Br4.classes_789
#check Br4.factors_7
#check Br4.factors_8
#check Br4.factors_9
#print axioms Br4.Cyclic.marked
#print axioms Br4.Cyclic.mixed_op
#print axioms Br4.Cyclic.poly_Q
#print axioms Br4.Cyclic.edge_mixed
#print axioms Br4.Cyclic.probe_component
#print axioms Br4.Cyclic.relative
#print axioms Br4.Cyclic.ordinary
#print axioms Br4.Cyclic.transfer_read
#print axioms Br4.Cyclic.readings
#print axioms Br4.Cyclic.Scan.start
#print axioms Br4.Cyclic.Scan.period
#print axioms Br4.Cyclic.Scan.vanish
#print axioms Br4.Cyclic.scalar_rule
#print axioms Br4.Face.all_seeds
#print axioms Br4.Polar.all_faces
#print axioms Br4.all_order
#print axioms Br4.all_factors
#print axioms Br4.all_nilpotency
#print axioms Br4.orders_789
#print axioms Br4.classes_789
#print axioms Br4.factors_7
#print axioms Br4.factors_8
#print axioms Br4.factors_9
