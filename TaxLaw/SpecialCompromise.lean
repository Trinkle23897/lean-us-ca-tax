import TaxLaw.SpecialSettlement
namespace TaxLaw.SharedRemedies
open SourceReading Procedure Merchants Lean
inductive Charge where
 | timber | program (tax : Tax)
 deriving Repr,DecidableEq,ToJson,FromJson
def sections : Charge → List Nat
 | .program .tobacco => [30201,30221,30261]
 | .program .alcohol => [32271,32291,32301]
 | .program .phone => [41070,41080,41085]
 | .program .oil => [46201,46251,46351]
 | .program .tank => [50113,50114]
 | .program .feeCollect => [55061,55081]
 | .program .diesel => [60301,60310,60350,60360]
 | .program .useFuel => [8776,8801,8851]
 | _ => []
def successorSection : Charge → Option Nat
 | .program .oil => some 46451
 | .program .diesel => some 60471
 | .program .useFuel => some 9021
 | _ => none
def buyerRoute : Charge → Bool
 | .program .tobacco | .program .phone | .program .oil | .program .diesel => true
 | _ => false
inductive Basis where
 | endedNoConnections | timberEndedNoResidence | ownOutOfStateSworn
 | noReimbursementEvidence | specifiedBuyer | successor
 deriving Repr,DecidableEq,FromJson,ToJson
def extended : Basis → Bool
 | .noReimbursementEvidence | .specifiedBuyer | .successor => true
 | _ => false
def available (k : Charge) (n : Nat) : Basis → Bool
 | .endedNoConnections => k != .timber
 | .timberEndedNoResidence => k==.timber
 | .ownOutOfStateSworn => k==.program .tobacco
 | .noReimbursementEvidence => (sections k).contains n
 | .specifiedBuyer => buyerRoute k && (sections k).contains n
 | .successor => successorSection k==some n
def enhanced (year : Nat) (k : Charge) := year≥2023 && year<2028 && !(sections k).isEmpty
def antiEvasion : Charge → Bool
 | .program .tank | .program .useFuel => false
 | _ => true
structure Offer where
 year : Nat
 charge : Charge
 basis : Basis
 qualifyingArticleStartsAt : Nat
 finalDebtAndBasisConfirmed : Bool
 similarPriorCompromise : Bool
 violatedOwnTobaccoOath : Bool
 felonyUnderPartDuringPeriod : Bool
 fraudTaxPlusPenalty : Option Nat
 partnershipWaiverGranted : Bool
 maximumAndNoImprovement : Bool
 servesState : Bool
 coveredDebt : Nat
 amountOffered : Nat
 principalReduction : Nat
 taxAndPenaltyReduction : Nat
 boardDelegated : Bool
 jointSubmissionElapsed : Option Nat
 timelyDecision : Option TraderRights.Vote
 rescissionGroundFound : Bool
 deriving Repr,FromJson,ToJson
def fraudBlock (e : Offer) :=
 antiEvasion e.charge && (e.felonyUnderPartDuringPeriod ||
   (!e.partnershipWaiverGranted && e.fraudTaxPlusPenalty.any (· > e.amountOffered)))
def qualifies (e : Offer) :=
 e.finalDebtAndBasisConfirmed && available e.charge e.qualifyingArticleStartsAt e.basis &&
 e.maximumAndNoImprovement && e.servesState && !fraudBlock e &&
 !(e.charge==.program .tobacco && e.violatedOwnTobaccoOath) &&
 (!extended e.basis || (enhanced e.year e.charge && !e.similarPriorCompromise))
inductive Official where
 | jointOrDelegates | joint | boardOnRecommendation | directorOrDelegates
 deriving Repr,DecidableEq,ToJson
def authority (e : Offer) : Official :=
 if e.charge==.program .alcohol then .jointOrDelegates
 else if !(sections e.charge).isEmpty then .directorOrDelegates
 else if e.principalReduction ≤ 750000 then .jointOrDelegates
 else if e.boardDelegated && e.principalReduction < 1000000 then .joint
 else .boardOnRecommendation
structure Relief where
 decision : TraderRights.Action
 official : Official
 publicMinimumMonths : Nat
 maximumInstallmentMonthsHere : Nat
 maximumFutureComplianceMonths : Nat
 otherDebtorsRemain : Nat
 mayRescindWithoutRefund : Bool
 deriving DecidableEq,Repr,ToJson
def offerResult (e : Offer) : Relief :=
 let office := authority e
 let needs := office==.boardOnRecommendation
 let vote := if needs && e.jointSubmissionElapsed.isNone then none else e.timelyDecision
 let d := TraderRights.action (qualifies e) (if needs then e.jointSubmissionElapsed else none) vote
 let yes := TraderRights.granted d
 ⟨d,office,if yes && e.taxAndPenaltyReduction>50000 then 12 else 0,
   if yes && enhanced e.year e.charge then 12 else 0,
   if yes && extended e.basis then 60 else 0,
   e.coveredDebt-(if yes then e.amountOffered else 0), yes && e.rescissionGroundFound⟩
def compromise (e : Offer) : Except String Relief :=
 if e.year<2023 || !e.finalDebtAndBasisConfirmed || e.amountOffered≥e.coveredDebt ||
    e.taxAndPenaltyReduction>e.coveredDebt-e.amountOffered ||
    e.principalReduction>e.taxAndPenaltyReduction ||
    e.fraudTaxPlusPenalty.any (· >e.coveredDebt) ||
    (!antiEvasion e.charge && (e.felonyUnderPartDuringPeriod || e.fraudTaxPlusPenalty.isSome)) then
    .error "Review final debt, version, covered parties, article, agency and any special fraud rules."
 else .ok (offerResult e)
theorem future_closed (e : Offer) (h : extended e.basis=true) (k : e.year≥2028) :
 qualifies e=false := by simp [qualifies,h,enhanced,Nat.not_lt.mpr k]
theorem no_repeat (e : Offer) (h : extended e.basis=true) (k : e.similarPriorCompromise=true) :
 qualifies e=false := by simp [qualifies,h,k]
theorem silence_only_board (e : Offer) (h : (offerResult e).decision=.deemed) :
 authority e=.boardOnRecommendation := by
 have hh := TraderRights.silence_requires_submission _ _ _ h
 grind
def offertobaccoNow : Article "CA:30459.15" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .tobacco) && e.year≥2023 && e.year<2028) compromise⟩
def offertobaccoLater : Article "CA:30459.15" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .tobacco) && e.year≥2028) compromise⟩
def offerphoneNow : Article "CA:41171.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .phone) && e.year≥2023 && e.year<2028) compromise⟩
def offerphoneLater : Article "CA:41171.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .phone) && e.year≥2028) compromise⟩
def offeroilNow : Article "CA:46628" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .oil) && e.year≥2023 && e.year<2028) compromise⟩
def offeroilLater : Article "CA:46628" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .oil) && e.year≥2028) compromise⟩
def offertankNow : Article "CA:50156.18" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .tank) && e.year≥2023 && e.year<2028) compromise⟩
def offertankLater : Article "CA:50156.18" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .tank) && e.year≥2028) compromise⟩
def offerfeeCollectNow : Article "CA:55332.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .feeCollect) && e.year≥2023 && e.year<2028) compromise⟩
def offerfeeCollectLater : Article "CA:55332.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .feeCollect) && e.year≥2028) compromise⟩
def offerdieselNow : Article "CA:60637" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .diesel) && e.year≥2023 && e.year<2028) compromise⟩
def offerdieselLater : Article "CA:60637" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .diesel) && e.year≥2028) compromise⟩
def offeruseFuelNow : Article "CA:9278" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .useFuel) && e.year≥2023 && e.year<2028) compromise⟩
def offeruseFuelLater : Article "CA:9278" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .useFuel) && e.year≥2028) compromise⟩
def offeralcoholNow : Article "CA:32471.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .alcohol) && e.year≥2023 && e.year<2028) compromise⟩
def offeralcoholLater : Article "CA:32471.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .alcohol) && e.year≥2028) compromise⟩
def offertimber : Article "CA:38800" :=
  ⟨direct (fun e : Offer => e.charge==Charge.timber && e.year≥2012) compromise⟩
def offerenergy : Article "CA:40211.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .energy) && e.year≥2012) compromise⟩
def offerhazard : Article "CA:43522.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .hazard) && e.year≥2012) compromise⟩
def offerwaste : Article "CA:45867.5" :=
  ⟨direct (fun e : Offer => e.charge==(Charge.program .waste) && e.year≥2012) compromise⟩
def dieselOffer (year : Nat) (repeatClaim : Bool) : Offer :=
 ⟨year,.program .diesel,.successor,60471,true,repeatClaim,false,false,none,false,true,true,
   2400000,900000,1100000,1300000,false,none,some .approve,false⟩
def forestry (days : Nat) : Offer :=
 {dieselOffer 2025 false with charge:=.timber,basis:=.timberEndedNoResidence,
                              qualifyingArticleStartsAt:=0,jointSubmissionElapsed:=some days,
                              timelyDecision:=none}
end TaxLaw.SharedRemedies
