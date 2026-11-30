import TaxLaw.MonthlyCoverageConditions
import TaxLaw.EarlierHomePurchase

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (permits resolve prescribed_effect)

def oldHomeRows (x : BuyerReview) : CreditRows :=
  let y := x.buyer
  let purchase := y.purchaseOrInitialOccupancy
  let ok := housePurchaseKnown y
  let known := buyerKnown x
  let allowed := newPurchaseGrant y
  let later := laterPurchase y
  let eligible := ok && housePurchased y
  let event := claimEvent x
  let action := (event.map Prod.snd).getD .other
  let duty := match action with | .orders branch => branch | _ => y.officialDuty121OfEitherSpouse
  let orders := match action with | .orders branch => stoppedHome x && branch != .other | _ => false
  let transfer := match action with | .transfer1041 _ => true | _ => false
  let exchange := event.any fun (d,e) => !transfer && transferException d e
  let sold := match action with | .unrelatedSale .. => true | _ => false
  let early := known && purchase.year == 2008
  let regular := early && Marketplace.installmentYear x.assessedYear && !acceleratedHome x && !stoppedHome x
  let fast := known && acceleratedHome x
  let newer := eligible && purchase.year > 2008
  let extended := extendedPurchase y
  let say := fun (b : Bool) (s : String) => [note b s]
  let amount := fun (b : Bool) (n : Nat) => [money b n]
  let denial := fun (b : Bool) => [money (ok && b) 0]
  [[money ok allowed,note ok "Credit for the original purchase year.",
    requireReview (!ok) "Verify pre-2010 law, prior-return elections and the original purchase documentation."],
   amount eligible (houseLimit y),
   amount (eligible && y.filing == .separate) (houseLimit y),
   amount (eligible && y.allocatedCeilingForUnmarriedCoOwners.isSome) (basePurchaseGrant y),
   amount (eligible && longResident y) (houseLimit y),
   amount eligible allowed,amount eligible (buyerMagi y-phaseBegins y),
   amount eligible (buyerMagi y),amount eligible (phaseBegins y),amount eligible 20000,
   amount eligible y.exclusions911or931or933,
   denial (later && y.priceBasis > 800000),
   denial (later && y.olderSpouseOrSingleAge < 18),
   say eligible "Apply actual eligibility at purchase.",
   amount (eligible && y.noPrincipalInterestInThreeYearsEitherSpouse) allowed,
   say y.principalInUnitedStates "United States principal residence under §121.",
   [clause eligible False (.date purchase)],
   denial (y.relatedBuyer || (later && y.relatedSpouse)),
   denial (y.carryoverBasis || y.inheritedBasis),denial y.carryoverBasis,denial y.inheritedBasis,
   [clause (ok && y.builtByBuyer) False (.date purchase),note y.builtByBuyer "Use first occupancy."],
   amount ok y.priceBasis,
   say ok "Check §267 and §707(b) relationships. The family test uses spouse, ancestors and lineal descendants.",
   amount (eligible && longResident y) allowed,
   say eligible "Check disqualifications.",
   denial y.nonresidentAlien,denial y.ceasedByClaimYearWithoutDutyException,
   denial (later && y.dependentExemptionAllowable),denial (!y.requiredClosingEvidenceProvided),
   say eligible "Supply homebuyer information under §6045 when requested.",
   [money regular (repaymentFor x),money (known && x.assessedYear ≥ 2025) 0,
    requireReview (!known) "Reconcile original credit, owner split, prior installments and earlier changes of use."],
   amount fast (outstandingGrant x), amount fast (repaymentFor x),amount fast 0,
   amount (fast && sold) (repaymentFor x),
   amount (known && action == .death) 0,
   say exchange "Qualifying replacement within two years keeps the original recapture schedule.",
   say transfer "Spousal §1041(a) transfer.",
   amount transfer 0,say transfer "Responsibility passes to the spouse receiving the residence.",
   say newer "Post-2008 purchases have a limited disposition window.",
   amount newer 0,[countWhen newer 36],
   say orders "Relocation in connection with government orders.",
   amount orders 0,amount (orders && early) 0,
   say (duty != .other) "Qualified official extended duty.",
   say (duty == .uniformed) "Uniformed services.",
   say (duty == .foreignService) "Foreign Service.",
   say (duty == .intelligence) "Intelligence community.",
   say (duty != .other) "Apply the definitions in §121(d)(9).",
   [fractional (eligible && y.filing == .joint) allowed 2],
   say (known && repaymentFor x > 0) "File a return for this assessment year even below the ordinary filing threshold.",
   [countWhen early 2010,countWhen early 2024,note early "First and last regular installment years."],
   [countWhen (newer && y.priorYearElection) (purchase.year-1),
    note (newer && y.priorYearElection) "Actual acquisition controls age, eligibility, recapture and purchase deadline."],
   [clause eligible False (.date purchase),money (ok && !housePurchased y) 0],
   say (eligible && meetsContract y) "Timely binding contract with required target closing date.",
   [countWhen extended y.qualifyingOverseasDaysInWindow],
   [clause extended False (.date ⟨2011,4,30⟩)],
   [clause (extended && meetsContract y) False (.date ⟨2011,6,30⟩)]]

inductive PriorHousehold where
  | coverageMonthSet (facts : CoverageYear)
  | firstHomeAcquisition (facts : BuyerReview)
  deriving Repr, ToJson, FromJson
def oldHomePlan : PriorHousehold → Plan CreditEffect
  | .coverageMonthSet x => ⟨"US:35",coveragePeopleRows x ++ policyRows x ++ hctcAdjustmentRows x⟩
  | .firstHomeAcquisition x => ⟨"US:36",oldHomeRows x⟩
abbrev pastHouseholdRule := readPlan oldHomePlan
theorem pastHousehold_cases (k : String) (x : PriorHousehold) (v : Judgments CreditEffect) :
    resolve (pastHouseholdRule k) x = some v ↔ permits (pastHouseholdRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.BusinessCreditsLaw
