module

import UniversalClique

/-!
Print the two unproved propositions before inspecting the checked implications.
The two arguments of the last theorem are essential. A clean axiom report
does not supply either argument.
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
