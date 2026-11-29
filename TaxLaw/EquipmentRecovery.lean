import TaxLaw.ExciseDisclosures
namespace TaxLaw.StateTrade
open SourceReading Procedure Merchants Lean
/-- RTC §§31201–3 incorporate Civil Code §1656.5. Only a rebuttable
    presumption follows from the numerical test. -/
structure Rental where
 principalHeavyEquipmentRental : Bool
 naics2012 : Nat
 coveredRentalProperty : Bool
 priceIncludingSeparateNonRentalCents : Nat
 separateNonRentalCents : Nat
 reimbursementCents : Nat
 expressTerm : Bool
 separatelyStatedAndCharged : Bool
 presumptionRebutted : Bool
 adjudicatedAgreement : Option Bool
 deriving Repr,ToJson,FromJson
def qualified (q : Rental) :=
 q.principalHeavyEquipmentRental && [532412,532310].contains q.naics2012
def rentals (q : Rental) := q.priceIncludingSeparateNonRentalCents-q.separateNonRentalCents
def presumed (q : Rental) :=
 qualified q && q.coveredRentalProperty && q.expressTerm && q.separatelyStatedAndCharged &&
 400*q.reimbursementCents≤3*rentals q && !q.presumptionRebutted
def agreed (q : Rental) :=
 q.adjudicatedAgreement.orElse (fun _ => if presumed q then some true else none)
theorem leave_to_agreement (x : Rental) (h : x.adjudicatedAgreement=none)
 (over : 3*rentals x < 400*x.reimbursementCents) : agreed x = none := by
 simp [agreed,presumed,show ¬400*x.reimbursementCents≤3*rentals x by omega,h]
theorem adjudication_controls (x : Rental) (b : Bool) (h : x.adjudicatedAgreement=some b) :
 agreed x=some b := by simp [agreed,h]
structure Estimate where
 basisCents : Nat
 ceilingForPresumptionCents : Nat
 unrebuttedPresumption : Bool
 agreementEstablished : Option Bool
 deriving Repr,DecidableEq,ToJson
def readContract (q : Rental) : Except String Estimate := do
 if !qualified q || !q.coveredRentalProperty || q.separateNonRentalCents>q.priceIncludingSeparateNonRentalCents then
   throw "Outside this property, renter or price rule."
 return ⟨rentals q,3*rentals q/400,presumed q,agreed q⟩
def machine (n : Nat) : Rental := ⟨true,532412,true,105000,5000,n,true,true,false,none⟩
def television (subscriberOnly tangibleTransmission closedCircuit antennaOrEducational : Bool) :=
 subscriberOnly && tangibleTransmission && closedCircuit && !antennaOrEducational
def televisionBasis (compensation directSubscriberTaxAnd35003PassThrough : Nat) :=
 compensation-directSubscriberTaxAnd35003PassThrough
def quarterAmounts (total : Nat) (perSitus : List Nat) :=
 if perSitus.sum>total then none else some (total,perSitus,100)
theorem receipts_bound (n : Nat) (xs : List Nat) (h : n<xs.sum) :
 quarterAmounts n xs=none := by simp [quarterAmounts,h]
def name_31201 : Article "CA:31201" :=
  ⟨CivicProperty.institution "Property Tax Reimbursement Law."⟩
def eligible_31202 : Article "CA:31202" :=
  ⟨onFacts qualified⟩
def agreement_31203 : Article "CA:31203" :=
  ⟨onFacts readContract⟩
def subscription_35001 : Article "CA:35001" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Nat × Nat =>
    let (subscribersOnly,conduits,closed,exceptionType,county,unincorporated,allCompensation,exclusions) := q
    (television subscribersOnly conduits closed exceptionType,!county || unincorporated,televisionBasis allCompensation exclusions))⟩
def connections_35002 : Article "CA:35002" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (regulatedBusiness,necessaryFacility,noPublicInterference,noNavigationInterruption) := q
    regulatedBusiness && necessaryFacility && noPublicInterference && noNavigationInterruption)⟩
def quarter_35003 : Article "CA:35003" :=
  ⟨onFacts (fun q : Bool × Nat × List Nat =>
    let (covered,quarterlyTotal,perSubscriberOrSponsorSitusWhenReceived) := q
    if covered then quarterAmounts quarterlyTotal perSubscriberOrSponsorSitusWhenReceived else none)⟩
end TaxLaw.StateTrade
