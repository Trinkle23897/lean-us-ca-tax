import TaxLaw.AbstractEntries
namespace TaxLaw.UnsecuredBooks
open SourceReading Procedure Merchants Lean
structure Objection where
 seizure2953 : Bool
 applicantAssessee : Bool
 superiorCourtWritAllegingAllThree : Bool
 taxAmount : Nat
 incurredFeesAndCharges : Nat
 bondFiledWithCollector : Option Nat
 proofWithCourt : Bool
 prevailed : Bool
 recoverableIncludingAttorneyCosts : Nat
 remainsUnpaidAndRenewedEnforcementRequired : Bool
 countyOriginalAndSubsequentCosts : Nat
 deriving ToJson,FromJson,Repr
structure Security where
 bondRequired : Nat
 releaseOnFiling : Bool
 mayMaintainWrit : Bool
 costsAgainstCounty : Nat
 reimburseCountyLater : Nat
 deriving ToJson,DecidableEq,Repr
def protection (q : Objection) :=
 let bond := q.taxAmount+q.incurredFeesAndCharges
 let relief := q.seizure2953 && q.applicantAssessee && q.superiorCourtWritAllegingAllThree && q.bondFiledWithCollector.any (·≥bond)
 let usable := relief && q.proofWithCourt
 let wins := usable && q.prevailed
 Security.mk bond relief usable
  (if wins then q.recoverableIncludingAttorneyCosts else 0)
  (if wins && q.remainsUnpaidAndRenewedEnforcementRequired then q.countyOriginalAndSubsequentCosts else 0)
theorem separate_court_proof (x : Objection) (supplied : Bool) :
 (protection {x with proofWithCourt:=supplied}).releaseOnFiling=(protection x).releaseOnFiling := rfl
def request (bondAmount : Nat) : Objection :=
 ⟨true,true,true,150000,5000,some bondAmount,true,false,100000,false,5000⟩
def limitDate (delinquent : Date) (bankruptcyOrCourtProhibitionDays : Nat) :=
 California.Statute.plusDays bankruptcyOrCourtProhibitionDays (months delinquent 36)
def surplus (paid principal fees penalties : Nat) := paid-(principal+fees+penalties)
def limitedProperty : Article "CA:2951" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (unsecuredDue,belongsOrAssessed,personalOrImprovementOrPossessory) := q
    unsecuredDue && belongsOrAssessed && personalOrImprovementOrPossessory)⟩
def inventory : Article "CA:2952" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (itemsSeizedAndSold,recorded) := q
    itemsSeizedAndSold.all recorded.contains)⟩
def priorTaking : Article "CA:2953" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (afterDelinquency,highProbabilityAndNecessity,declarationBeforehand,exception29531) := q
    afterDelinquency || (highProbabilityAndNecessity && declarationBeforehand) || exception29531)⟩
def alternative : Article "CA:2953.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (assessedUnsecured,commercialPublicNotice,publicAuctionAdvertised,previousYearSeizure) := q
    assessedUnsecured && (commercialPublicNotice || publicAuctionAdvertised || previousYearSeizure))⟩
def writ : Article "CA:2954" :=
  ⟨onFacts protection⟩
def costs : Article "CA:2955" :=
  ⟨onFacts (fun x : Objection => ((protection x).costsAgainstCounty,(protection x).reimburseCountyLater))⟩
def priority : Article "CA:2956" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (writUnderArticle,partyRequests) := q
    writUnderArticle && partyRequests)⟩
def saleNotice : Article "CA:2957" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Nat =>
    let (newTimeAndPlace,days,published,publicLocations) := q
    newTimeAndPlace && days≥7 && (published || publicLocations≥3))⟩
def auction : Article "CA:2958" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (openAuction,amountSufficient) := q
    openAuction && amountSufficient)⟩
def priorRedemption : Article "CA:2959" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (owner,bidAccepted,obligationsSatisfied) := q
    owner && !bidAccepted && obligationsSatisfied)⟩
def title : Article "CA:2960" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (bidPaid,deliveredWithBill) := q
    bidPaid && deliveredWithBill)⟩
def excess : Article "CA:2961" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Bool =>
    let (bid,taxes,fees,penalties,unclaimedAfterThreeYears) := q
    (surplus bid taxes fees penalties,unclaimedAfterThreeYears))⟩
def leftover : Article "CA:2962" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (unsold,leftAtSaleSite) := q
    if unsold && leftAtSaleSite then some "owner bears risk" else none)⟩
def outerDeadline : Article "CA:2963" :=
  ⟨onFacts (fun q : Date × Nat =>
    let (d,tolledDays) := q
    limitDate d tolledDays)⟩
def moved : Article "CA:3002" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (newCounty,originalCollectorEmploysCounsel) := q
    if newCounty && originalCollectorEmploysCounsel then some "same officer remains responsible" else none)⟩
def civilCollection : Article "CA:3003" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (delinquent,insufficientRealLien,liableParty) := q
    delinquent && insufficientRealLien && liableParty)⟩
def suitEvidence : Article "CA:3004" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (rollOrCertified,taxpayerPropertyBalance,rebutted) := q
    rollOrCertified && taxpayerPropertyBalance && !rebutted)⟩
def serviceCosts : Article "CA:3005" :=
  ⟨onFacts (fun q : Nat × Nat × Bool =>
    let (judgment,properServiceCost,paidInFull) := q
    (judgment+properServiceCost,if paidInFull then properServiceCost else 0))⟩
def earlyAttachment : Article "CA:3006" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (necessary,swornGrounds,paymentBond,requestedRelease) := q
    (necessary && swornGrounds,paymentBond && requestedRelease))⟩
def suitPeriod : Article "CA:3007" :=
  ⟨onFacts (fun q : Date × Nat =>
    let (d,prohibitedDays) := q
    limitDate d prohibitedDays)⟩
end TaxLaw.UnsecuredBooks
