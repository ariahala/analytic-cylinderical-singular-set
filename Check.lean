import Schauder

/-!
Run `lake env lean Check.lean` after `lake build`.
The first two definitions expose the quantifiers and hypotheses of Theorem A.
The axiom reports below concern the proof terms.
-/

#print Schauder.Analyticity.theoremA
#print Schauder.Analyticity.theoremAFromSimon
#print axioms Schauder.Analyticity.theoremA_proved

-- The analytic link family, the fixed-domain estimate and localization
#print axioms Schauder.Analyticity.exists_analytic_minimalLinkFamily
#print axioms Schauder.proposition_2_10_proved
#print axioms Schauder.Analyticity.proposition_2_11_proved

-- Translation, degree-one, superlinear and exceptional modes
#print axioms Schauder.proposition_4_2_proved
#print axioms Schauder.proposition_4_3_proved
#print axioms Schauder.proposition_4_4_proved
#print axioms Schauder.proposition_4_7_proved

-- The harmonic-map estimate and the dimension-one Neumann estimate
#print axioms Schauder.proposition_6_9_proved
#print axioms Schauder.remark_8_2_proved
