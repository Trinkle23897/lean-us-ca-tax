import TaxLaw.ReviewFederalBasics
import TaxLaw.IslandRevenueAccounts
import TaxLaw.TaxReturnGifts

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (RumEntry rumReceipts rumEntrySample IslandBalance treasuryIncome)
open California.Statute (plusDays)

structure PuertoRicoShipment where
  item : RumEntry
  intendedEntryForSaleOrConsumption : Bool
  taxPaidInPuertoRicoCents : Nat
  deriving Repr, ToJson, FromJson

def prPrepay (x : PuertoRicoShipment) :=
  x.item.origin == some .puertoRico && x.item.producedHere && !x.item.exception5314 &&
  x.intendedEntryForSaleOrConsumption

def paymentModeTerms (x : PuertoRicoShipment) : Findings :=
  let pr := x.item.origin == some .puertoRico
  [give (.duty "Prescribe collection and payment methods and times, including payment before shipment"),
   whenTrue (prPrepay x) (.right "Pay Puerto Rican merchandise tax before shipment"),
   whenTrue (prPrepay x)
     (.duty "Apply US administration, collection and enforcement laws including penalties in Puerto Rico as in a State"),
   give (.reference "US:6302/b"), give (.reference "US:6302/c")] ++
  match (rumReceipts x.item).assessedLikeDomesticCents with
  | some due => [whenTrue pr (.cents (due - x.taxPaidInPuertoRicoCents : Nat))]
  | none => []

def prShipment : PuertoRicoShipment := ⟨rumEntrySample,true,130000⟩
def islandPrepayment : Rule := follow "Origin, manufacture, §5314 exception, entry and prepayment"
  paymentModeTerms prShipment

theorem before_arrival_and_exception :
    prPrepay {prShipment with item := {rumEntrySample with enteredUS := false}} ∧
    prPrepay {prShipment with item := {rumEntrySample with exception5314 := true}} = false :=
  by decide +kernel

structure IslandRebate where
  balance : IslandBalance
  proposedRebateOnUSSourceDollars : Nat
  proposedRebateOnOtherSourceDollars : Nat
  coveredTaxAllocatedToUSSourceDollars : Nat
  deriving Repr, ToJson, FromJson

def rebateTerms (x : IslandRebate) : Findings :=
  let covered := (treasuryIncome x.balance).toNat
  let us := x.coveredTaxAllocatedToUSSourceDollars
  let outside := covered-us
  [give (.duty "Secretary prescribes §931 and §932 individual reporting and prohibits rebates of covered US-source tax")] ++
  if us > covered || x.proposedRebateOnUSSourceDollars > us || x.proposedRebateOnOtherSourceDollars > outside then
    [give (.missing "Reconcile allocation and proposed rebate to tax actually covered over")]
  else
    [whenTrue (x.proposedRebateOnUSSourceDollars > 0) (.barred "Rebate the part allocable to United States source income"),
     give (.units "US-source part of requested rebate barred, dollars" x.proposedRebateOnUSSourceDollars),
     give (.units "Other-source part outside this prohibition, dollars" x.proposedRebateOnOtherSourceDollars)]

def rebateExample : IslandRebate := ⟨⟨.samoa,true,10800,1300,900,0,0⟩,100,500,8000⟩
def noUSRebate : Rule := follow "Tax covered over under §7654 and source allocation of proposed rebate"
  rebateTerms rebateExample

theorem other_rebates_cannot_exceed_other_tax :
    (rebateTerms rebateExample).length = 4 ∧
    (rebateTerms {rebateExample with proposedRebateOnOtherSourceDollars := 601}).length = 2 :=
  by decide +kernel

structure Designation where
  designated : Date
  chapterOneDollars : Nat
  partIVCreditsExceptSubpartC : Nat
  joint : Bool
  eligibleFilersDesignating : Nat
  deriving Repr, ToJson, FromJson

def checkoffAmount (d : Designation) :=
  Checkoff.campaign (d.chapterOneDollars-d.partIVCreditsExceptSubpartC) d.eligibleFilersDesignating d.joint

structure CampaignTransfer where
  priorElection : Date
  asOf : Date
  fiscalStart : Date
  designations : List Designation
  alreadyTransferredSinceElectionDollars : Nat
  deriving Repr, ToJson, FromJson

def campaignBalances (x : CampaignTransfer) : Option (Nat × Nat) := do
  guard (x.priorElection.valid && x.asOf.valid && x.fiscalStart.valid &&
    x.designations.all (fun d => d.designated.valid) && x.priorElection.stamp ≤ x.asOf.stamp &&
    x.fiscalStart.stamp ≤ x.asOf.stamp && x.asOf.stamp < (Procedure.months x.fiscalStart 12).stamp)
  let received := x.designations.filter (fun d => d.designated.stamp ≤ x.asOf.stamp)
  let amount (ds : List Designation) := (ds.map checkoffAmount).sum
  let since := amount (received.filter (fun d => x.priorElection.stamp < d.designated.stamp))
  let fiscal := amount (received.filter (fun d => x.fiscalStart.stamp ≤ d.designated.stamp))
  return (since-x.alreadyTransferredSinceElectionDollars,fiscal)

def campaignExample : CampaignTransfer :=
  ⟨⟨2024,11,5⟩,⟨2025,9,30⟩,⟨2024,10,1⟩,
    [⟨⟨2024,10,15⟩,3,0,false,1⟩,⟨⟨2025,4,15⟩,10,4,true,2⟩],3⟩

def campaignFund : Rule := follow "§6096 designations, tax net of credits, fiscal year and prior election"
  (fun x => withFact "Valid election and designation dates within the fiscal period" (campaignBalances x)
    fun (remaining,fiscal) =>
    [give (.duty "Treasury transfers to the Presidential Election Campaign Fund from time to time"),
     give (.units "Further transfer ceiling since election, dollars" remaining),
     give (.units "Fiscal-year appropriation to date available without fiscal-year limit, dollars" fiscal)])
  campaignExample

theorem election_and_fiscal_windows_differ :
    campaignBalances campaignExample = some (3,9) ∧
    checkoffAmount ⟨⟨2025,4,15⟩,10,5,true,2⟩ = 3 := by decide +kernel

structure PrimaryReserve where
  campaignFundAvailableCents : Nat
  generalElectionAmounts9006c : Nat
  pediatricResearchTransfers9008i2 : Nat
  treasuryDeterminedReservesAvailable : Bool
  deriving Repr, ToJson, FromJson

def matchingAvailable (x : PrimaryReserve) :=
  if x.treasuryDeterminedReservesAvailable then
    x.campaignFundAvailableCents - x.generalElectionAmounts9006c - x.pediatricResearchTransfers9008i2
  else 0

def primaryAccount : Rule := follow "Fund balance, Treasury availability finding and two priority amounts"
  (fun x => [give (.duty "Maintain a separate Presidential Primary Matching Payment Account"),
    whenTrue x.treasuryDeterminedReservesAvailable (.duty "Deposit remainder for §9033 eligible candidates"),
    give (.cents (matchingAvailable x))]) ⟨1000000,720000,30000,true⟩

theorem matching_respects_both_priorities (x : PrimaryReserve) :
    matchingAvailable x ≤
      x.campaignFundAvailableCents - (x.generalElectionAmounts9006c + x.pediatricResearchTransfers9008i2) := by
  unfold matchingAvailable
  split <;> omega

inductive AgencyAction where
  | rule | order | license | sanction | relief | equivalent | denial | failureToAct | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure CommissionPetition where
  commissionActionUnderChapter96 : Bool
  form : AgencyAction
  dateOfAction : Date
  petitionFiled : Date
  dcCircuit : Bool
  federalCourtHolidays : List Date
  adverselyAffectedOrLegallyWronged : Bool
  reviewProhibitedOrCommittedToDiscretion : Bool
  deriving Repr, ToJson, FromJson

def commissionPeriod (x : CommissionPetition) : Option Date := do
  guard (x.dateOfAction.valid && x.petitionFiled.valid && x.federalCourtHolidays.all Date.valid)
  Returns.following (plusDays 30 x.dateOfAction) x.federalCourtHolidays

def canPetition (x : CommissionPetition) (last : Date) :=
  x.commissionActionUnderChapter96 && x.form != .other && x.dcCircuit &&
  x.dateOfAction.stamp ≤ x.petitionFiled.stamp && x.petitionFiled.stamp ≤ last.stamp &&
  x.adverselyAffectedOrLegallyWronged && !x.reviewProhibitedOrCommittedToDiscretion

def commissionExample : CommissionPetition :=
  ⟨true,.order,⟨2025,8,1⟩,⟨2025,9,2⟩,true,[⟨2025,9,1⟩],true,false⟩

def reviewCommission : Rule := follow "FEC chapter 96 action, standing, forum and petition dates"
  (fun x => withFact "Action, petition dates and closing days" (commissionPeriod x) fun d =>
    [give (.date d),test "§9041 DC Circuit petition" (canPetition x d),
     whenTrue (canPetition x d) (.duty "Apply APA judicial review under 5 USC chapter 7"),
     give (.reference "5 USC 706")]) commissionExample

theorem commission_deadline_and_forum :
    commissionPeriod commissionExample = some ⟨2025,9,2⟩ ∧
    canPetition commissionExample ⟨2025,9,2⟩ ∧
    canPetition {commissionExample with dcCircuit := false} ⟨2025,9,2⟩ = false :=
  by decide +kernel

end TaxLaw.ReviewFederal
