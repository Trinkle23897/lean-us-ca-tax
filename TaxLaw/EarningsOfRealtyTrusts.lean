import TaxLaw.TrustStatusConformity
namespace TaxLaw.EntityIncomeLaw
open Lean
theorem recordkeeping_levy (p : Funds.Failure) (n : Nat) :
    some (Funds.recordsLevy p)=some n ↔
    let each := if p.intentionalDisregard then 50000 else 25000
    n=(if p.failedToAscertain ∧ ¬p.acceptedCauseBase then each else 0)+
       (if p.failedToAscertain ∧ p.failedAdditionalRequirement ∧ ¬p.acceptedCauseAdditional then each else 0) := by
    simp [Funds.recordsLevy]; grind

structure FederalPenalties where
   yearStart : California.Date
   imposedForOwnershipFailure : Nat
   imposedForFailureToAct : Nat
   acceptedCauseOwnership : Bool
   acceptedCauseAction : Bool
   deriving Repr,ToJson,FromJson

/-- Applies the amended language. For a year in the 1997 transition
    return to the pre-amendment text. Pay on notice and demand. -/
def matchingPenalty (x : FederalPenalties) :=
    if !x.yearStart.valid then none
    else if x.yearStart.stamp≤19970805 then some 0
    else if x.yearStart.stamp<19980101 then none
    else some ((if x.acceptedCauseOwnership then 0 else x.imposedForOwnershipFailure)+
               (if x.acceptedCauseAction then 0 else x.imposedForFailureToAct))

theorem matches_each_federal_assessment (s : FederalPenalties) (n : Nat) :
    matchingPenalty s=some n ↔ s.yearStart.valid ∧
       ((s.yearStart.stamp≤19970805 ∧ n=0) ∨
       (s.yearStart.stamp≥19980101 ∧ n=(if s.acceptedCauseAction then 0 else s.imposedForFailureToAct)+
                      (if s.acceptedCauseOwnership then 0 else s.imposedForOwnershipFailure))) := by
    simp [matchingPenalty]; grind

def protectedFromTax (x : Funds.Disposal) := !Funds.prohibited x
theorem realty_sale_harbor (x : Funds.Disposal) (b : Bool) :
    some (protectedFromTax x)=some b ↔
     (b ↔ ¬x.dealerRealtyNotForeclosure ∨
       (x.heldMonths≥24 ∧ x.rentalHoldingRequirementMetOrExcepted ∧
        10*x.basisExpendituresTwoYears≤3*x.sellingPrice ∧
        (x.nonexceptedSales≤7 ∨
        (x.independentOrTaxableSubMarketingDevelopment ∧
         (Funds.turnover x.adjustedBasis ∨ Funds.turnover x.fmv))))) := by
    simp [protectedFromTax,Funds.prohibited,Funds.protectedSale]; grind

def taxOnRealty (ca : Bool) (s : Funds.LeaseReturn) :=
    if Funds.saleReturnValid s && Funds.meetsTrust s then some (Funds.reitBill ca s) else none

theorem taxes_on_inventory (ca : Bool) (x : Funds.LeaseReturn) (v : Funds.PropertyTax) :
    taxOnRealty ca x=some v ↔ Funds.saleReturnValid x ∧
      Funds.qualified (Funds.testsAfter x) ∧ Funds.minimumPaid x≤Funds.paidTrust x ∧
      v.regularBase=Funds.trustTaxable ca x ∧
      v.regularTax=(if ca then Funds.taxWithMinimum x.minimumApplies v.regularBase else Funds.regular false v.regularBase) ∧
      v.taxOnProhibited=(if ¬ca ∧ Funds.prohibited x.realPropertyInventorySale then x.realPropertyInventorySale.gain else 0) ∧
      v.foreclosureTax=(if ca then 0 else Funds.regular false x.eligibleForeclosureNet) ∧
      v.cureAndRedetermination=(if ca then 0 else Funds.otherLevies x) ∧
      v.recordsPenalty=Funds.recordsLevy x.records ∧
      v.total=v.regularTax+v.taxOnProhibited+v.foreclosureTax+v.cureAndRedetermination+v.recordsPenalty := by
     cases ca <;> cases v <;> simp [taxOnRealty,Funds.meetsTrust,Funds.reitBill] <;> grind

theorem state_tax_base_includes_both (x : Funds.LeaseReturn) (r : Funds.PropertyTax)
   (ok : taxOnRealty true x=some r) :
   r.regularBase=x.incomeBeforeSaleForeclosureAndOtherTaxesCA+x.eligibleForeclosureNet+
                      x.realPropertyInventorySale.gain-Funds.paidTrust x ∧
   r.taxOnProhibited+r.foreclosureTax+r.cureAndRedetermination=0 := by
   have h := (taxes_on_inventory true x r).mp ok
   simp [Funds.trustTaxable] at h
   grind
end TaxLaw.EntityIncomeLaw
