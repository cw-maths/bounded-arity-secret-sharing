module

import UniversalClique

/-!
Print the intermediate statements and inspect the checked implications.
The last theorem needs a proof of CliqueObstruction. A clean axiom report
does not supply this argument.
-/

open UniversalClique

#print PhysicalToProfiles
#print CliqueObstruction
#print AverageGoal
#print MaximumGoal
#print Deal.Perfect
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
