import TaxLaw.MedicalPremiumCoordination

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

theorem unsubsidized_at_most_paid (p : List Nat) (a : List Bool) :
    AnnualTaxLaw.unsubsidized (p.zip a) ≤ p.sum := by
  induction p generalizing a with
  | nil => simp [AnnualTaxLaw.unsubsidized]
  | cons d ps ih =>
    cases a with
    | nil => simp [AnnualTaxLaw.unsubsidized]
    | cons b bs =>
      have h := ih bs
      cases b <;> simp [AnnualTaxLaw.unsubsidized] <;> omega

theorem trade_premium_at_most_paid (l : PolicyLedger) (p : InsuredMember) :
    eligibleSEHI l p ≤ totalMedicalPremium l.year p := by
  have m := unsubsidized_at_most_paid p.medicalByMonth l.monthsSubsidizedMedical
  have c := unsubsidized_at_most_paid p.longTermByMonth l.monthsSubsidizedLongTerm
  simp only [eligibleSEHI,tradePremiums,totalMedicalPremium]
  split <;> omega

theorem no_duplicate_health_expense (l : PolicyLedger) (people : List InsuredMember) (left : Nat) :
    (assignPremiums l left people).1+(assignPremiums l left people).2 ≤
      (people.map (totalMedicalPremium l.year)).sum := by
  induction people generalizing left with
  | nil => simp [assignPremiums]
  | cons p ps ih =>
    have u := trade_premium_at_most_paid l p
    have h := ih (left-min left (eligibleSEHI l p))
    simp only [List.map_cons,List.sum_cons,assignPremiums]
    split <;> omega

end TaxLaw.IncomeDeductionsLaw
