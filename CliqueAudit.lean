module

import UniversalClique

/-!
Audit the intermediate statements and the closed physical lower bounds.
The type checks below spell out the conclusions for both physical families.
-/

open UniversalClique

#print PhysicalToProfiles
#print CliqueObstruction
#print AverageGoal
#print MaximumGoal
#print Deal.Perfect
#print Deal.cost
#print Deal.total
#print family
#print Setup.Implements
#print Setup.Within
#print Setup.Profiles

#check card_participant
#check card_people
#check family_correct
#check activation_and_budget
#check Setup.clique_conditioned_bound
#check Setup.within_of_profiles

#print axioms family_correct
#print axioms private_iff_atoms
#print axioms recovers_iff_support
#print axioms nonneg_cmi
#print axioms activation_and_budget
#print axioms Setup.mix_implements
#print axioms Setup.mix_dependence
#print axioms Setup.mix_messageCost
#print axioms Stages.stage_price_bound
#print axioms Prefix.mean_pair
#print axioms Setup.clique_conditioned_bound
#print axioms RelativeEntropy.comparison_identity
#print axioms RelativeEntropy.clipping_bound
#print axioms RelativeEntropy.clipping_loss
#print axioms RelativeEntropy.pinsker
#print axioms Overlap.privacy_mean_merged
#print axioms ArmEnergy.bessel
#check ArmEnergy.centered_arm_energy
#print axioms ArmEnergy.centered_arm_energy
#print axioms Packing.exists_cubic_packing
#print axioms Jensen.measurable_of_relabelled_budget
#print axioms Anchor.integral_prod_eq_one
#print axioms ProductTests.measurable_of_product_tests

-- Estimates for random histories and the disjoint-history experiment.
#print axioms ReadTwo.product_le
#print axioms ReadTwo.productBound_of_edge_views
#print axioms RelativeEntropy.kl_packing
#print axioms RelativeEntropy.arm_budget
#print axioms RelativeEntropy.arm_budget_marginals
#print axioms HistoryChoice.column_KL_bound
#print axioms HistoryChoice.two_branch_bounds
#print axioms HistoryChain.kl_chain
#print axioms HistoryChain.pair_chain
#print axioms HistoryChain.Records.bounds
#print axioms RelativeEntropy.clipping_bound_projected
#print axioms Merge.Raw.branch_tilt_eq
#print axioms RelativeEntropy.projected_mean_test
#print axioms PairLaw.centered_identity
#print axioms PairLaw.pair_bound
#print axioms PairLaw.of_separate
#print axioms Pool.distinct_lower
#print axioms Merge.Raw.branch_valid
#print axioms Merge.Raw.branch_tilt_bound
#print axioms Merge.Experiment.retained_overlap_tv
#print axioms Merge.Experiment.pair_lower
#print axioms MergeUpper.Columns.undo
#print axioms MergeUpper.merged_upper
#print axioms Merge.Experiment.law_sum
#print axioms Merge.Experiment.tradeoff
#print axioms Merge.Experiment.finite_obstruction
#print axioms Merge.parameters
#print Merge.Feasible
#check Merge.eventual_exclusion
#print axioms Merge.eventual_exclusion

-- From the local vertex and edge laws to the common experiment.
#print axioms Disjoint.PoolKernels.core
#print axioms Disjoint.External.bank
#print axioms Disjoint.Plan.merged_site
#print axioms Disjoint.Plan.valid
#print axioms Disjoint.Plan.comparison₀
#print axioms Disjoint.Plan.comparison₁
#print axioms OrderedPacking.pair_kl
#print axioms Disjoint.External.columnLaw_of_product
#print axioms Disjoint.External.mean_pairCost_le
#print axioms Disjoint.External.cost_le
#print axioms PairLaw.Coupling.vertices
#print axioms PairLaw.Coupling.fillings
#print axioms ExtraLabels.screens
#print axioms Disjoint.BranchTest.Valid.increments
#print axioms Disjoint.BranchTest.Budget.error_le
#print axioms Disjoint.Plan.test₀_error
#print axioms Disjoint.Plan.test₁_error
#print axioms PartitionSampling.Template.sample_pair
#print axioms PartitionSampling.Template.sample_history
#print axioms PartitionSampling.Template.sample_increments
#print axioms PartitionSampling.mixed_sites
#print Disjoint.Possible
#check Disjoint.Sources.Bounds.feasible
#print axioms Disjoint.Sources.Bounds.feasible
#check Disjoint.eventual_exclusion
#print axioms Disjoint.eventual_exclusion

-- Global finite arrays. No local-model hypotheses remain here.
#print ArrayModel.Kernels
#print ArrayModel.Kernels.draw
#print ArrayModel.Kernels.law
#print ArrayModel.tests
#print HistoryChain.Records.Tests.privacy
#print HistoryChain.Records.Tests.error
#print axioms ArrayModel.Kernels.blocks
#print axioms ArrayModel.Kernels.arms
#print axioms ArrayModel.Kernels.vertices_given
#print axioms ArrayModel.Kernels.fillings
#print axioms ArrayModel.Kernels.model
#print axioms ArrayModel.Kernels.single_test
#print axioms ArrayModel.Kernels.productColumns
#print axioms ArrayModel.Kernels.screen
#print axioms TaggedPair.identify
#print axioms ArrayModel.Kernels.realizes
#print axioms HistoryChain.Records.estimates
#print axioms HistoryChain.Records.Realizes.feasible
#check ArrayModel.finite_obstruction
#check ArrayModel.exact_obstruction
#print axioms ArrayModel.finite_obstruction
#print axioms ArrayModel.exact_obstruction
#print axioms RelativeEntropy.change_reference
#check ArrayModel.nearby_obstruction
#print axioms ArrayModel.nearby_obstruction

-- Projected edges in the limiting array, conditional on the stated swaps.
#print axioms ProjectedEdge.freshCopy_of_swaps
#print axioms ProjectedEdge.projected_edge_zero

#check average_of_profiles_and_obstruction
#check maximum_of_average
#check maximum_of_profiles_and_obstruction
#print axioms average_of_profiles_and_obstruction
#print axioms maximum_of_average
#print axioms maximum_of_profiles_and_obstruction

-- The finite budget used to prove the physical reduction. The distribution
-- specified in MessageBudget must be common to all orders and targets.
#print MessageBudget
#check HelperPlan.experiment_implements
#check HelperPlan.experiment_tc
#check HelperPlan.messageCost_eq_price
#check Setup.reduce_to_profiles
#check profiles_of_message_budget
#check average_of_budget_and_obstruction
#check maximum_of_budget_and_obstruction
#print axioms Setup.key_TC_bound
#print axioms Setup.activated_information_bound
#print axioms HelperPlan.exists_stage
#print axioms HelperPlan.experiment_implements
#print axioms HelperPlan.experiment_tc
#print axioms HelperPlan.messageCost_eq_price
#print axioms Setup.reduce_to_profiles
#print axioms profiles_of_message_budget
#print axioms average_of_budget_and_obstruction
#print axioms maximum_of_budget_and_obstruction

-- The full physical reduction, followed by the one remaining assumption.
#check Walk.good_half
#check Walk.plan_exists
#check message_budget
#check physical_to_profiles
#check common_setup_from_physical
#print axioms Walk.good_half
#print axioms Walk.plan_exists
#print axioms message_budget
#print axioms physical_to_profiles
#print axioms common_setup_from_physical
#print CliqueObstruction
#check average_of_obstruction
#check maximum_of_obstruction
#print axioms average_of_obstruction
#print axioms maximum_of_obstruction

-- Finite approximation by rounded observations involving at most two ordinary roles.
#print FiniteScore.Experiment
#print FiniteScore.Visible
#print FiniteScore.view
#check FiniteScore.packed_gain
#print axioms FiniteScore.packed_gain
#check FiniteScore.approximate
#print axioms FiniteScore.approximate

-- Derive the score hypotheses from laws on raw observations.
#print FiniteScore.Native
#print FiniteScore.Symmetric
#print FiniteScore.IndependentProbes
#print FiniteScore.ratio
#check FiniteScore.Native.experiment
#print axioms FiniteScore.Native.experiment
#check FiniteScore.approximate_native
#print axioms FiniteScore.approximate_native

-- The remaining transfer problem and its consequences.
#print Approximation
#print FiniteTransfer
#check no_approximation
#print axioms no_approximation
#print axioms obstruction_of_transfer
#check average_of_transfer
#check maximum_of_transfer
#print axioms average_of_transfer
#print axioms maximum_of_transfer

-- Compress the original countable setup while keeping exact privacy.
#print FiniteSetup.Accurate
#check Compression.finite_setup
#print axioms Compression.finite_setup

-- Construct the native likelihood experiment on the compressed keys.
#print FiniteSetup.Marginals
#print FiniteSetup.Predictable
#check FiniteSetup.sampled_native
#print axioms FiniteSetup.sampled_native
#check setup_scores
#print axioms setup_scores

-- Compare the two actual secret branches with one conditionally independent law.
#print FiniteScore.splitLaw
#print FiniteSetup.OutsideComparison
#check FiniteSetup.outside_comparison
#print axioms FiniteSetup.outside_comparison
#check physical_scores
#print axioms physical_scores

-- The remaining extraction and its consequences for the original goals.
#check OutsideChannel.cost
#print axioms OutsideChannel.cost
#check PublicTable.select
#print axioms PublicTable.select
#print PublicTable.Fits
#print FiniteSetup.Extracts
#print ChannelExtraction
#check transfer_of_channels
#print axioms transfer_of_channels
#check average_of_channels
#print axioms average_of_channels
#check maximum_of_channels
#print axioms maximum_of_channels

-- Finite decoder factorization, with a joint law for both layers of (7).
#print Replica.read
#print Replica.product
#print Replica.base
#print Replica.site
#print Replica.siteInput
#print Replica.pairInput
#print Replica.DecoderLaw
#print FiniteScore.Sequential
#check Replica.product_decoder
#print axioms Replica.product_decoder
#check Replica.product_factor
#print axioms Replica.product_factor
#print Replica.VisibleInput
#print Replica.Separated
#check Replica.separate
#print axioms Replica.separate

-- Finite projected edges in (11), including extra roles in the full records.
#print Grid.Visible
#print Grid.view
#print Grid.records
#print Grid.rowPrefix
#print Grid.colPrefix
#print Grid.Projected
#print Grid.Exchangeable
#check Grid.projected_edge
#print axioms Grid.projected_edge
#check Grid.full_records
#print axioms Grid.full_records
#print Grid.sampleMarks
#print Grid.uniform
#check Grid.sampled_records
#print axioms Grid.sampled_records

-- Conditioning on public marks and constructing exact array kernels.
#print ArmRepair.err
#print ArmRepair.rest
#print ArmRepair.charge
#print ArmRepair.update
#check ArmRepair.err_average
#print axioms ArmRepair.err_average
#check ArmRepair.repair_edge
#print axioms ArmRepair.repair_edge
#check ArmRepair.resample_all
#print axioms ArmRepair.resample_all
#check Grid.Projected.after_reveal
#print axioms Grid.Projected.after_reveal
#check ArmRepair.disclose_vertices
#print axioms ArmRepair.disclose_vertices
#check ArmRepair.repair_array
#print axioms ArmRepair.repair_array

-- Fixed vertex features and a shared sample with growing vertex alphabets.
#print Grid.vertex
#print Grid.outside
#print Grid.subMarks
#check Grid.vertex_factor
#print axioms Grid.vertex_factor
#check Grid.full_span
#print axioms Grid.full_span
#check Grid.joint_window
#print axioms Grid.joint_window

-- The finite native experiment. All projections use the same two prefixes.
#print Native.Data
#print Native.block
#print Native.tile
#print Native.feature
#print Native.history
#print Native.edges
#print ArmRepair.Four
#print ArmRepair.announced
#print Native.Models
#print Native.Sampled
#check Native.projected_view
#print axioms Native.projected_view
#check Native.four_predictions
#print axioms Native.four_predictions
#check ArmRepair.disclose_array
#print axioms ArmRepair.disclose_array
#check Native.sampled_array
#print axioms Native.sampled_array

-- Actual keys with independent probes and finite likelihood observations.
#print FiniteSetup.probed
#print FiniteSetup.keyTable
#check FiniteSetup.keyTable_view
#print axioms FiniteSetup.keyTable_view
#check design_for_key_tables
#print axioms design_for_key_tables
#check Native.key_array
#print axioms Native.key_array
#check Native.key_private
#print axioms Native.key_private

-- The split reference still retains the original message. The model
-- estimate in split_array applies after forgetting that coordinate.
#print Native.selected
#print Native.outsiders
#print FiniteSetup.extend
#print Native.channel
#check Native.selected_disjoint
#print axioms Native.selected_disjoint
#check FiniteSetup.extend_project
#print axioms FiniteSetup.extend_project
#check Native.channel_ref
#print axioms Native.channel_ref
#check Native.channel_actual
#print axioms Native.channel_actual
#check Native.split_array
#print axioms Native.split_array
#check FiniteSetup.extend_private
#print axioms FiniteSetup.extend_private
#print Native.privateView
#check Native.channel_private
#print axioms Native.channel_private
#print Native.rawTest
#check Native.channel_decodes
#print axioms Native.channel_decodes

-- The exact split density and its two information costs.
#print FiniteSetup.tripleProduct
#print FiniteSetup.splitLikelihood
#print FiniteSetup.messageProduct
#print FiniteSetup.msgRatio
#check FiniteSetup.comparison_factor
#print axioms FiniteSetup.comparison_factor
#check FiniteSetup.comparison_product_cost
#print axioms FiniteSetup.comparison_product_cost
#check FiniteSetup.repSplit_extend
#print axioms FiniteSetup.repSplit_extend
#check FiniteSetup.repProduct_chosen
#print axioms FiniteSetup.repProduct_chosen
#print FiniteSetup.mixSplit
#check FiniteSetup.mixSplit_test
#print axioms FiniteSetup.mixSplit_test
#check FiniteSetup.mixNative_cost
#print axioms FiniteSetup.mixNative_cost
#check FiniteSetup.mixSplit_cost
#print axioms FiniteSetup.mixSplit_cost
#check FiniteSetup.mixRatio_visible
#print axioms FiniteSetup.mixRatio_visible
#print FiniteSetup.mixMark
#check FiniteSetup.mixPredictor_block
#print axioms FiniteSetup.mixPredictor_block
#check FiniteSetup.mixPredictor_error
#print axioms FiniteSetup.mixPredictor_error
#check FiniteScore.double_clip
#print axioms FiniteScore.double_clip
#check FiniteSetup.split_truncation
#print axioms FiniteSetup.split_truncation

-- Both comparisons of (7). The number of outside roles is fixed first.
#print FiniteScore.posteriorGap
#check FiniteScore.posteriorGap_split
#print axioms FiniteScore.posteriorGap_split
#check Replica.hidden_tilt
#print axioms Replica.hidden_tilt
#check Replica.hidden_posterior
#print axioms Replica.hidden_posterior
#check FiniteScore.nested_atoms_jump
#print axioms FiniteScore.nested_atoms_jump
#check Replica.hidden_decoder
#print axioms Replica.hidden_decoder
#print Replica.TargetBits.localSite
#print Replica.TargetBits.localPair
#print Replica.TargetBits.LocalLaw
#print Replica.TargetBits.JointOn
#print Replica.TargetBits.Joint
#check Replica.TargetBits.joint_decoder
#print axioms Replica.TargetBits.joint_decoder
#check Replica.TargetBits.JointOn.combined
#print axioms Replica.TargetBits.JointOn.combined
#check FiniteSetup.split_decoder
#print axioms FiniteSetup.split_decoder
#print FiniteSetup.assignedTest
#check FiniteSetup.physical_split_decoder
#print axioms FiniteSetup.physical_split_decoder

-- The public and singleton views for the array channel.
#check Native.channel_pair_bits
#print axioms Native.channel_pair_bits
#check Native.channel_probed_public
#print axioms Native.channel_probed_public
#check Native.channel_probed_site
#print axioms Native.channel_probed_site
#check Native.channel_actual_joint
#print axioms Native.channel_actual_joint
#check Native.channel_ref_replica
#print axioms Native.channel_ref_replica
#check Native.replica_public_bits
#print axioms Native.replica_public_bits
#check Native.replica_site_bits
#print axioms Native.replica_site_bits
#check Native.replica_pair_bit
#print axioms Native.replica_pair_bit
#check FiniteScore.posterior_depth
#print axioms FiniteScore.posterior_depth
#check Native.Models.with_probes
#print axioms Native.Models.with_probes

-- Target-only changes of measure and stability in the two actual branches.
#check FiniteSetup.actual_target_cost
#print axioms FiniteSetup.actual_target_cost
#check Native.channel_target_cost
#print axioms Native.channel_target_cost
#print FiniteScore.Version
#check FiniteScore.version_exists
#print axioms FiniteScore.version_exists
#check FiniteScore.drift_reads
#print axioms FiniteScore.drift_reads
#check FiniteScore.driftTest_mean
#print axioms FiniteScore.driftTest_mean
#print Native.DriftBound
#check Native.channel_decoder_window
#print axioms Native.channel_decoder_window
#check Native.targetPairBit_eq
#print axioms Native.targetPairBit_eq
#check Native.targetSiteBits_eq
#print axioms Native.targetSiteBits_eq
#print Native.replacePairs
#print Native.StableDecoding
#check Native.physical_decoder_window
#print axioms Native.physical_decoder_window

-- Selective resampling can forget the extra histories of the fine decoder.
#print Selective.redraw
#print Selective.repair
#check Selective.layer_tv
#print axioms Selective.layer_tv
#check Selective.repair_law
#print axioms Selective.repair_law
#check Selective.repair_tv
#print axioms Selective.repair_tv
#check Selective.repair_keeps
#print axioms Selective.repair_keeps
#check Selective.repair_site_test
#print axioms Selective.repair_site_test
#check FiniteScore.Version.map
#print axioms FiniteScore.Version.map

-- Product predictions through the split, followed by selective repair.
#print FiniteScore.Predicted
#print FiniteScore.Calibrated
#print Replica.TargetBits.JointVersionsOn
#check FiniteScore.predicted_of_layers
#print axioms FiniteScore.predicted_of_layers
#check FiniteScore.predicted_tilt
#print axioms FiniteScore.predicted_tilt
#check FiniteScore.predicted_recode
#print axioms FiniteScore.predicted_recode
#check Replica.predicted_window_of_energy
#print axioms Replica.predicted_window_of_energy
#check Replica.predicted_hidden_decoder
#print axioms Replica.predicted_hidden_decoder
#check Replica.TargetBits.local_versions_of_window
#print axioms Replica.TargetBits.local_versions_of_window
#check Replica.TargetBits.joint_decoder_versions
#print axioms Replica.TargetBits.joint_decoder_versions
#check FiniteSetup.split_decoder_versions
#print axioms FiniteSetup.split_decoder_versions
#check FiniteSetup.physical_split_decoder_versions
#print axioms FiniteSetup.physical_split_decoder_versions
#check Selective.retain_law
#print axioms Selective.retain_law
#check Selective.repair_calibrated
#print axioms Selective.repair_calibrated
#check Replica.TargetBits.JointVersionsOn.repair_bound
#print axioms Replica.TargetBits.JointVersionsOn.repair_bound

-- The same site and pair predictors in the native product experiment.
#print Native.embedTarget
#print Native.prefixSite
#check Native.selection_restriction
#print axioms Native.selection_restriction
#check Native.layout_exists
#print axioms Native.layout_exists
#check FiniteScore.Version.transfer
#print axioms FiniteScore.Version.transfer
#check Native.targetProduct_mixed_test
#print axioms Native.targetProduct_mixed_test
#check Native.targetProduct_mixed_version
#print axioms Native.targetProduct_mixed_version
#check Native.localSite_visible
#print axioms Native.localSite_visible
#check Native.localPair_visible
#print axioms Native.localPair_visible
#check Native.embed_site
#print axioms Native.embed_site
#check Native.embed_pair
#print axioms Native.embed_pair
#check Native.physical_site_version
#print axioms Native.physical_site_version
#check Native.physical_pair_version
#print axioms Native.physical_pair_version

-- Joint choice of depths and both orientations in the actual repair.
#print Native.twoWay
#print Native.prefixBoth
#print Native.localPanel
#check FiniteSetup.split_refined_intervals
#print axioms FiniteSetup.split_refined_intervals
#check FiniteSetup.split_decoder_intervals
#print axioms FiniteSetup.split_decoder_intervals
#check Native.two_way_version
#print axioms Native.two_way_version
#check Native.stable_split
#print axioms Native.stable_split
#check Native.site_eq_iff
#print axioms Native.site_eq_iff
#check Native.pair_eq_iff
#print axioms Native.pair_eq_iff
#check Native.actual_repair_error
#print axioms Native.actual_repair_error

-- Real outside keys and the retained native panel of the split channel.
#print Native.embedChannel
#print Native.channelObservations
#print Native.splitObservations
#check Native.outsiders_card
#print axioms Native.outsiders_card
#check Native.outside_layout
#print axioms Native.outside_layout
#check Native.channel_ref_mixed
#print axioms Native.channel_ref_mixed
#check Native.channel_target_agrees
#print axioms Native.channel_target_agrees
#check Native.split_observations_visible
#print axioms Native.split_observations_visible
#check Native.channel_ref_decoder
#print axioms Native.channel_ref_decoder
#check Native.retained_site
#print axioms Native.retained_site
#check Native.retained_pair
#print axioms Native.retained_pair
#check Replica.TargetBits.JointVersionsOn.repair_restricted
#print axioms Replica.TargetBits.JointVersionsOn.repair_restricted
#check Native.channel_ref_repair
#print axioms Native.channel_ref_repair
#check Native.channel_public_original
#print axioms Native.channel_public_original
#check Native.channel_public_overlap
#print axioms Native.channel_public_overlap
#check FiniteScore.prediction_limit
#print axioms FiniteScore.prediction_limit
#check Native.Disclosure.probes_overlap
#print axioms Native.Disclosure.probes_overlap
#check Native.public_prediction_limit
#print axioms Native.public_prediction_limit
#check Native.channel_prediction_limit
#print axioms Native.channel_prediction_limit
#check Native.actual_repair_views
#print axioms Native.actual_repair_views
#check Native.probeDraw_synthetic
#print axioms Native.probeDraw_synthetic
#check Native.probeDraw_positive
#print axioms Native.probeDraw_positive
#check Native.multiTable_local
#print axioms Native.multiTable_local
#check Native.multiTable_split
#print axioms Native.multiTable_split
#check Native.multiTable_project
#print axioms Native.multiTable_project
#check Native.multi_split_array
#print axioms Native.multi_split_array
#check Native.multi_public
#print axioms Native.multi_public
#check Native.multi_private
#print axioms Native.multi_private
#check Native.sampled_array_bounded
#print axioms Native.sampled_array_bounded
#check Native.ordered_outside_layout
#print axioms Native.ordered_outside_layout
#check Native.embed_public
#print axioms Native.embed_public
#check Native.Table.support_visible
#print axioms Native.Table.support_visible
#check Native.Table.support_columns
#print axioms Native.Table.support_columns
#check Native.Table.addr_old
#print axioms Native.Table.addr_old
#check Native.Table.addr_zeros
#print axioms Native.Table.addr_zeros
#check Native.Table.read_entry
#print axioms Native.Table.read_entry
#check Native.Table.agree
#print axioms Native.Table.agree
#check Native.Table.positions_exist
#print axioms Native.Table.positions_exist
#check Native.Table.announcement_reads
#print axioms Native.Table.announcement_reads
#check Native.Table.site_reads
#print axioms Native.Table.site_reads
#check Native.Table.records_reads
#print axioms Native.Table.records_reads
#check Native.Table.probe_reads
#print axioms Native.Table.probe_reads
#check Native.Table.panel_gap
#print axioms Native.Table.panel_gap
#check Native.Table.records_gap
#print axioms Native.Table.records_gap
#check Native.Table.panel_public
#print axioms Native.Table.panel_public
#check Native.Table.fine_comparison
#print axioms Native.Table.fine_comparison
#check Native.place_roles
#print axioms Native.place_roles
#check Native.Table.missing
#print axioms Native.Table.missing
#check Native.Table.represent
#print axioms Native.Table.represent
#check Native.Table.recover
#print axioms Native.Table.recover
#check Native.Table.public_mark
#print axioms Native.Table.public_mark
#check Native.Table.prefix_reads
#print axioms Native.Table.prefix_reads
#check Native.Table.short_layout
#print axioms Native.Table.short_layout
#check Native.Table.short_public
#print axioms Native.Table.short_public
#check Native.Table.placement_mass
#print axioms Native.Table.placement_mass
#check Native.Table.public_pair_mass
#print axioms Native.Table.public_pair_mass
#check Native.Table.pair_reads
#print axioms Native.Table.pair_reads
#check Native.Table.transport_short
#print axioms Native.Table.transport_short
#check Native.Table.Candidate.initial
#print axioms Native.Table.Candidate.initial
#check Native.Table.Candidate.encode
#print axioms Native.Table.Candidate.encode
#check Native.Table.Candidate.score_move
#print axioms Native.Table.Candidate.score_move
#check Native.Table.public_search
#print axioms Native.Table.public_search
#check Native.Table.announcement_gap
#print axioms Native.Table.announcement_gap
#check Native.Table.sampled_probes
#print axioms Native.Table.sampled_probes
#check Native.symmetric_channel_pair_bits
#print axioms Native.symmetric_channel_pair_bits
#check Native.Table.private_panel
#print axioms Native.Table.private_panel
#check Native.Table.ordered_public
#print axioms Native.Table.ordered_public
#check Native.Table.ordered_site
#print axioms Native.Table.ordered_site
#check Native.Table.short_private
#print axioms Native.Table.short_private
#check Native.Table.twoWay_eq
#print axioms Native.Table.twoWay_eq
#check Native.Table.pair_energy
#print axioms Native.Table.pair_energy
#check Native.Table.site_energy
#print axioms Native.Table.site_energy
#check Native.Table.pair_search
#print axioms Native.Table.pair_search
#check Native.Table.site_search
#print axioms Native.Table.site_search
#check Native.Table.local_eq
#print axioms Native.Table.local_eq
#check Native.Table.target_surjective
#print axioms Native.Table.target_surjective
#check Native.Table.native_refinement
#print axioms Native.Table.native_refinement
#check Native.Table.local_refinement
#print axioms Native.Table.local_refinement
#check Native.Table.repair_reads
#print axioms Native.Table.repair_reads
#check Native.Table.fine_input
#print axioms Native.Table.fine_input
#check Native.Table.matched_counts
#print axioms Native.Table.matched_counts
#check Native.Table.common_array
#print axioms Native.Table.common_array
#check Native.Table.uniform_common
#print axioms Native.Table.uniform_common
#check Native.Table.finite_common
#print axioms Native.Table.finite_common
#check Native.Table.replacement_actual
#print axioms Native.Table.replacement_actual
#check Native.Table.replacement_eq
#print axioms Native.Table.replacement_eq
#check Native.Table.Candidate.implement
#print axioms Native.Table.Candidate.implement
#check Native.Table.actual_error
#print axioms Native.Table.actual_error
#check Native.Table.site_privacy
#print axioms Native.Table.site_privacy
#print Native.Table.Common
#print Native.Table.Matched

-- Private tables and the common postprocessing channel
#print LocalDraw
#check PrivateTable.write_preserves
#print axioms PrivateTable.write_preserves
#check PrivateTable.encode_reference
#print axioms PrivateTable.encode_reference
#check PrivateTable.decode
#print axioms PrivateTable.decode
#check ArrayModel.Kernels.seeded_law
#print axioms ArrayModel.Kernels.seeded_law
#check LocalDraw.reads
#print axioms LocalDraw.reads
#check LocalDraw.reference
#print axioms LocalDraw.reference
#check LocalDraw.privacy
#print axioms LocalDraw.privacy
#check LocalDraw.error
#print axioms LocalDraw.error
#check LocalDraw.distance
#print axioms LocalDraw.distance
#check Selective.repair_site
#print axioms Selective.repair_site
#check Selective.repair_private
#print axioms Selective.repair_private
#check Selective.project_repair
#print axioms Selective.project_repair
#check LocalDraw.emitPublic_law
#print axioms LocalDraw.emitPublic_law
#check LocalDraw.public_slice
#print axioms LocalDraw.public_slice
#check LocalDraw.public_reference
#print axioms LocalDraw.public_reference
#check OutsideChannel.post_law
#print axioms OutsideChannel.post_law
#check OutsideChannel.post_ref
#print axioms OutsideChannel.post_ref
#check LocalDraw.release_actual
#print axioms LocalDraw.release_actual
#check LocalDraw.channel_distance
#print axioms LocalDraw.channel_distance

#check OutsideChannel.laws
#print axioms OutsideChannel.laws
#check PublicNormalize.restrict_push
#print axioms PublicNormalize.restrict_push
#check PublicNormalize.weighted_tv
#print axioms PublicNormalize.weighted_tv
#check PublicNormalize.extracts
#print axioms PublicNormalize.extracts
#check LocalDraw.send_sum
#print axioms LocalDraw.send_sum
#check LocalDraw.send_private
#print axioms LocalDraw.send_private
#check LocalDraw.send_error
#print axioms LocalDraw.send_error
#check LocalDraw.extracts
#print axioms LocalDraw.extracts
#check Native.Table.endgame
#print axioms Native.Table.endgame
#check Native.Table.sampled
#print axioms Native.Table.sampled
#check Native.Table.Common.extracts
#print axioms Native.Table.Common.extracts
#check channelExtraction
#print axioms channelExtraction
#check finiteTransfer
#print axioms finiteTransfer
#check cliqueObstruction
#print axioms cliqueObstruction
#check averageLowerBound
#print axioms averageLowerBound
#check maximumLowerBound
#print axioms maximumLowerBound

example : ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (People n),
    d.Perfect (family n) → ∃ i : People n, ↑(c * n) < d.cost i := maximumLowerBound
example : ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (People n),
    d.Perfect (family n) → ↑(c * n ^ 2) < d.total := averageLowerBound

-- Lifting total marginal entropy to joint entropy and dealer randomness.
#print jointFamily
#print Deal.joint
#print Deal.Generates
#check JointLift.exact_copy
#print axioms JointLift.exact_copy
#check JointLift.given_entropy
#print axioms JointLift.given_entropy
#check JointLift.copy_perfect
#print axioms JointLift.copy_perfect
#check JointLift.charge_sum
#print axioms JointLift.charge_sum
#check JointLift.choose_next
#print axioms JointLift.choose_next
#check JointLift.joint_of_total
#print axioms JointLift.joint_of_total
#check card_jointPeople
#print axioms card_jointPeople
#check jointFamily_correct
#print axioms jointFamily_correct
#check Deal.joint_le_coins
#print axioms Deal.joint_le_coins
#check jointLowerBound
#print axioms jointLowerBound
#check dealerLowerBound
#print axioms dealerLowerBound

open BoundedArity in
example : ∀ c : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : Deal (JointPeople N),
    d.Perfect (jointFamily N) →
      ↑(c * N ^ 2) < pmfEntropy (d.μ.map (d.view Finset.univ)) := jointLowerBound

open BoundedArity in
example : ∀ c : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : Deal (JointPeople N),
    d.Perfect (jointFamily N) → ∀ {R : Type} (coins : d.Ω → R),
    (∃ enc : Bool → R → ∀ i, d.Alphabet i,
      ∀ w ∈ d.μ.support, ∀ i, enc (d.secret w) (coins w) i = d.share i w) →
    ↑(c * N ^ 2) < pmfEntropy (d.μ.map coins) := dealerLowerBound
