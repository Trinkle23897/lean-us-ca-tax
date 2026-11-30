import TaxLaw.CompanyBusinessTests
import TaxLaw.BondsAndPrepayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts EntityIncomeLaw

structure StateDiscountBook where
  redeemable : DiscountBond
  shortNote : ShortBond
  usIssuer : Bool
  deriving Repr, ToJson, FromJson

def stateDiscountRows (p : StateDiscountBook) : List Finding :=
  let bond := bondChoice true p.redeemable
  let n := p.shortNote
  let publicDebt := n.qualifyingPublicIssuer
  [optionalAmount bond ++ instructionIf bond.isSome "Election binds all such beginning and later obligations until FTB authorizes a change.",
   instructionIf publicDebt "Apply the separate public obligation test.",
   instructionIf (publicDebt && p.usIssuer) "United States issuer.",
   instructionIf (publicDebt && !p.usIssuer) "Qualifying state, territory, possession, subdivision or District of Columbia.",
   amountIf (shortDiscountRule n) (withheldDiscount n) ++
     instructionIf (shortDiscountRule n) "Discount deferred until payment at maturity, sale or disposition."]

def discountAccounts : StateDiscountBook :=
  ⟨oldDiscount,⟨true,true,true,false,730⟩,true⟩

def subscriptionTreatment (ca : Bool) (p : DeferredSubscription × Bool) : List Finding :=
  let q := p.1
  let x := subscriptionTerms ca false q
  let a := advanceIncome ca false q
  let active := a.isSome
  [optionalAmount a,
   amountIf active (x.previouslyUnreported - a.getD 0),
   amountIf (active && x.liabilityEnds) x.previouslyUnreported,
   amountIf (active && (if ca then x.lastYearInStateTax else x.diesOrDissolves)) x.previouslyUnreported,
   instructionIf active "Separate trade election in force." ++ instructionIf (!x.accrual) "Cash-method trade excluded.",
   instructionIf (active && x.months ≤ 12 && x.permittedImmediateIfWithin12) "Immediate inclusion on receipt permitted." ++
     instructionIf (q.receivedForTaxYear < q.electionYear) "Pre-election receipts excluded.",
   instructionIf q.properlyElectedWithConsent (if ca then "Election by FTB consent." else "Election with Treasury consent."),
   instructionIf (q.firstReceiptYearAndElectedByExtendedDeadline && (!ca || q.electionYear > 1960))
     "Timely election for the first qualifying receipt year without consent.",
   instructionIf active (if ca then "Apply as the accounting method until FTB permits revocation." else "Continue accounting method until authorized revocation."),
   instructionIf x.eligibleLiabilitySpansYears "A subscription receipt tied to a continuing liability.",
   instructionIf x.eligibleLiabilitySpansYears "Newspaper, magazine or other periodical prepaid across the year end.",
   countIf x.eligibleLiabilitySpansYears x.months,
   countIf true q.receivedForTaxYear,
   instructionIf p.2 "May retain an established and consistent pre-enactment method."]

def prepaidSubscriptions := subscriptionTreatment true

/-- One category of an accrual trade, with a reconstructed three-year history
    in reverse chronological order for the first paperback or record election. -/
structure PeriodicalAccounts where
  trade : Accounts.Publisher
  firstPrior : Nat
  secondPrior : Nat
  thirdPrior : Nat
  evidenceInsteadOfReturn : Bool
  evidenceAccepted : Bool
  repurchase : Bool
  changedReturnPeriod : Bool
  otherCategories : Bool
  chapterEightTransfer : Bool
  ftbTransferTreatmentSatisfied : Bool
  magazineDecreaseForCurrentYear : Nat
  yearsFromElection : Nat
  deriving Repr, ToJson, FromJson

def priorPublicationPeak (x : PeriodicalAccounts) :=
  max x.firstPrior (max x.secondPrior x.thirdPrior)

def preparedPublications (x : PeriodicalAccounts) : Accounts.Publisher :=
  let q := x.trade
  let peak := priorPublicationPeak x
  let history := if x.yearsFromElection == 0 && q.sale.kind != .periodical then
    some (History.mk peak peak x.firstPrior true) else q.history
  let adjust := if x.evidenceInsteadOfReturn && !x.evidenceAccepted then 0 else q.sale.adjustedForFailure
  {q with history, sale := {q.sale with adjustedForFailure := adjust}}

def publishedSales (x : PeriodicalAccounts) : Option Accounts.Current := do
  guard (!x.chapterEightTransfer || x.ftbTransferTreatmentSatisfied)
  guard (x.yearsFromElection == 0 || !x.trade.history.any (·.first))
  let a ← (saleYear (preparedPublications x)).toOption
  let decrease := if x.trade.sale.kind == .periodical && x.yearsFromElection < 5
      then x.magazineDecreaseForCurrentYear else 0
  return {a with afterSuspense := a.afterSuspense - decrease}

def salesReturnRules (ca : Bool) (x : PeriodicalAccounts) : List Finding :=
  let p := preparedPublications x
  let c := p.sale
  let r := publishedSales x
  let yes := r.isSome
  let isMagazine := c.kind == .periodical
  let deadline := returnEnd c
  let proofByClose := c.returnedOrSatisfactoryEvidence.stamp ≤ deadline
  let discountOK := !x.evidenceInsteadOfReturn || x.evidenceAccepted
  let qualifiedSale := yes && qualified c && discountOK
  let account := yes && p.history.isSome
  let opening := (p.history.map (·.opening)).getD 0
  let closing := (r.bind (·.suspenseClose)).getD 0
  let deducted := (r.map (·.deductible)).getD 0
  let down := opening-closing
  let up := closing-opening
  let first := account && x.yearsFromElection == 0
  [balanceIf yes ((r.map (·.afterSuspense)).getD 0) ++ reviewIf (!yes)
     (if ca then "Verify category election, calendar-year timing, history and FTB rules." else "Verify category election, calendar year, history and transfer treatment."),
   instructionIf yes "Use the class-specific sales adjustment.",
   instructionIf isMagazine "Magazine or other periodical.",
   instructionIf (c.kind == .paperback) "Nonmagazine book with pages attached directly to a flexible cover.",
   instructionIf (c.kind == .recording) "Sounds recorded on a disc, tape or similar object.",
   instructionIf x.otherCategories "Treat each category as a separate trade.",
   instructionIf qualifiedSale "Qualified sale.",
   instructionIf c.obligationAtSaleForUnsold "Legal price-adjustment obligation existed at sale.",
   instructionIf (qualifiedSale && proofByClose) "Unsold merchandise returned or substantiated and price adjustment agreed on time.",
   amountIf yes deducted,
   amountIf qualifiedSale c.contractual,
   amountIf qualifiedSale c.adjustedForFailure,
   countIf yes deadline,
   dateIf (yes && isMagazine) ⟨2026,3,15⟩,
   dateIf (yes && !isMagazine) ⟨2026,5,15⟩,
   optionalDate c.shorterCutoff,
   instructionIf x.changedReturnPeriod "A change of return period changes the accounting method.",
   instructionIf (x.evidenceInsteadOfReturn && proofByClose && discountOK) "Substitute satisfactory evidence.",
   instructionIf (x.evidenceInsteadOfReturn && proofByClose) "Evidence on hand at period close.",
   instructionIf (x.evidenceInsteadOfReturn && x.evidenceAccepted)
     (if ca then "Meets FTB requirements." else "Satisfactory to Treasury."),
   instructionIf x.repurchase "Repurchase adjusts the selling price.",
   instructionIf c.accrualAndEffectiveClassElection "Trade election timely by the extended deadline without prior consent.",
   instructionIf yes "Apply to every qualified sale of this class in the trade.",
   instructionIf yes (if ca then "Continue unless FTB consents to revocation." else "Continue unless Secretary consents to revocation."),
   instructionIf yes "Treat as a method of accounting.",
   amountIf (yes && isMagazine && x.yearsFromElection < 5) x.magazineDecreaseForCurrentYear ++ instructionIf (yes && isMagazine && x.yearsFromElection < 5)
     (if ca then "Use five years for a §24721 decrease." else "Apply §481(a)(2) decrease over five years."),
   instructionIf account (if ca then "Special suspense account in place of §§24721–24725." else "Use suspense in place of §481."),
   amountIf first (priorPublicationPeak x),
   amountIf account closing,
   amountIf account down,
   amountIf (account && down > 0) opening,
   amountIf (account && down > 0) deducted,
   amountIf account up,
   amountIf (account && up > 0) deducted,
   amountIf (account && up > 0) opening,
   balanceIf account (-(down : Int)),
   amountIf account up,
   amountIf first (priorPublicationPeak x - x.firstPrior),
   instructionIf x.chapterEightTransfer
     (if ca then "FTB prescribes treatment for Chapter 8 nonrecognition." else "Apply subchapter C nonrecognition transfer regulations.")] ++
  if ca then [instructionIf yes "The 1979 amendments apply to this 2025 year."] else []

def publisherRows := salesReturnRules true

def newPublisher (evidence : Bool) : PeriodicalAccounts :=
  ⟨booksCase true 12,15000,24000,22000,true,evidence,true,false,false,false,false,0,0⟩

theorem publisher_excess_added_in_election_year :
    (publishedSales (newPublisher true)).map (·.added) = some 5000 ∧
    (publishedSales (newPublisher true)).map (·.afterSuspense) = some 110000 ∧
    (publishedSales (newPublisher false)).map (·.deductible) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
