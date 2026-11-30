import TaxLaw.PublisherStateAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts EntityIncomeLaw

structure DiscountAndSeriesE where
  ledger : StateDiscountBook
  eligibleSeriesEMaturedAndRetainedOrExchanged : Bool := false
  corporationOrAccrual : Bool := false
  untaxedIncreaseOverCost : Nat := 0
  redeemedYear : Option Nat := none
  ultimateMaturityYear : Nat := 0
  deriving Repr, ToJson, FromJson

def annualDiscountAndMaturity (x : DiscountAndSeriesE) : List Finding :=
  let p := x.ledger
  let n := p.shortNote
  let bond := p.redeemable
  let a := bondChoice false bond
  let active := bond.facts.newElection || (bond.facts.previouslyElected && !bond.facts.permittedChange)
  let special := x.eligibleSeriesEMaturedAndRetainedOrExchanged && !x.corporationOrAccrual && !active
  let finalYear := min x.ultimateMaturityYear (x.redeemedYear.getD x.ultimateMaturityYear)
  let rule := instructionIf true
  [optionalAmount a ++ instructionIf a.isSome "Include annual increases across present and future bonds until permitted change. Catch up past increases for beginning holdings.",
   rule "Test public short discount debt.",
   instructionIf (n.qualifyingPublicIssuer && p.usIssuer) "U.S. issuer.",
   instructionIf (n.qualifyingPublicIssuer && !p.usIssuer) "State, possession, subdivision or DC.",
   amountIf (shortDiscountRule n) (withheldDiscount n) ++ instructionIf true "Deferred to maturity payment, sale or disposition for fixed noninterest term within one year.",
   instructionIf special "Eligible noncorporate nonaccrual holder without current election.",
   rule "Series E held at maturity.",
   rule "Retain investment outside current income debt or make nonrecognized §1037 nontransferable exchange.",
   countIf (special && finalYear > 0) finalYear ++ amountIf (special && finalYear == 2025) x.untaxedIncreaseOverCost]

def federalSubscription := subscriptionTreatment false

/-- Federal reading of the two transfer fields refers to subchapter C and
    Treasury transfer compliance. The common amount code needs those facts only. -/
def federalMerchandiseReturns := salesReturnRules false

structure MembershipYear where
  current : DeferredSubscription
  separatePriorInclusionCohorts : List PastDues
  deriving Repr, ToJson, FromJson

def priorDuesAnnual (q : MembershipYear) :=
  let parts := q.separatePriorInclusionCohorts.map duesAdjustment
  ((parts.map Prod.fst).sum, (parts.map Prod.snd).sum)

def membershipIncomeFifths (q : MembershipYear) : Option Int := do
  let current ← advanceIncome false true q.current
  let (extra,basis) := priorDuesAnnual q
  return (Int.ofNat (5*(current+extra))) - basis

def membershipIncomeRules (q : MembershipYear) : List Finding :=
  let p := q.current
  let x := subscriptionTerms false true p
  let n := membershipIncomeFifths q
  let yes := n.isSome
  let r := advanceIncome false true p
  let (extra,basis) := priorDuesAnnual q
  let rule := instructionIf true
  [optionalAmount r ++ shareIf yes (n.getD 0).natAbs 5 ++ instructionIf (yes && n.getD 0 < 0) "Net membership item is negative.",
   rule "Closeout accelerates remainder.",
   amountIf (yes && x.liabilityEnds) x.previouslyUnreported,
   amountIf (yes && x.diesOrDissolves) x.previouslyUnreported,
   instructionIf yes "Effective noncash-method trade election.",
   rule "Apply to entire trade excluding pre-election receipts except transition. Permit immediate inclusion of qualifying short liabilities within twelve months.",
   instructionIf p.properlyElectedWithConsent "Election with consent.",
   instructionIf p.firstReceiptYearAndElectedByExtendedDeadline "First eligible receipt year election by extended return date without consent.",
   rule "Continue as method until permitted revocation.",
   amountIf yes extra,
   shareIf yes basis 5,
   rule "Apply membership definitions.",
   rule "Dues spanning year-end with future liability.",
   countIf yes x.months ++ instructionIf true "Ratable services or membership rights within 36 months.",
   instructionIf x.organizedWithoutStockAndDistribution "Qualified membership organization.",
   rule "No capital stock.",
   rule "No net earnings distributable to members.",
   countIf true p.receivedForTaxYear]

def membershipRenewal (months : Nat) : MembershipYear :=
  ⟨{subscriptionExit months with
      firstReceiptYearAndElectedByExtendedDeadline := false, electionContinuesForTrade := true, electionYear := 2024},
    [⟨4000,3000,0⟩,⟨1800,1000,1⟩]⟩

def redeemOldDiscount : DiscountAndSeriesE := { ledger := discountAccounts }

theorem deferred_dues_recover_only_previously_taxed_fifths :
    membershipIncomeFifths (membershipRenewal 36) = some 21000 ∧
    membershipIncomeFifths (membershipRenewal 37) = none := by decide +kernel

theorem state_exit_accelerates_subscriptions_in_one_ledger :
    advanceIncome false false (subscriptionExit 10) = some 1000 ∧
    advanceIncome true false (subscriptionExit 10) = some 3000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
