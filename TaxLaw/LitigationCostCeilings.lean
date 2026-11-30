import TaxLaw.MarketEntries
import TaxLaw.CourtCompensation

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive LegalService where
  | counsel | expert | study | clerk
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ApplicantWealth where
  | simple | estate | trust | marriedJoint
  deriving Repr, DecidableEq, ToJson, FromJson

structure FeeLine where
  kind : LegalService
  administrative : Bool
  charge : TraderRights.Session
  admissiblePaidLimit : Nat
  nominalFeeToAdvocateOrEmployer : Bool
  deriving Repr, ToJson, FromJson
structure FeeLitigation where
  -- The sessions in party are court charges with all allowance tests established.
  party : TraderRights.Party
  extra : List FeeLine
  inCourt : Bool
  expertCeiling : Nat
  finalIRSMailed : Option Nat := none
  adminFiled : Option Nat := none
  appealsNoticeReceived : Option Nat := none
  deficiencyNotice : Option Nat := none
  firstProposedWithReview : Option Nat := none
  costDecisionMailed : Option Nat := none
  reviewFiled : Option Nat := none
  wealthGroup : ApplicantWealth := .simple
  IRSIgnoredGeneralGuidance : Bool := false
  IRSIgnoredGuidanceToTaxpayer : Bool := false
  priorLossesInOtherCircuits : Bool := false
  consolidateUnderD : Bool := false
  judgeDeclinesConsolidation : Bool := false
  deriving Repr, ToJson, FromJson
def earlierAdministrativeDay (x : FeeLitigation) (includeLetter : Bool) : Option Nat :=
  (x.appealsNoticeReceived.toList ++ x.deficiencyNotice.toList ++
    (if includeLetter then x.firstProposedWithReview.toList else [])).min?
def timelyFeeRequest (mailed submitted : Option Nat) :=
  submitted.any (fun d => mailed.all (fun s => d ≤ s+90))
def allowedFeeLine (x : FeeLitigation) (rate : Nat) (start : Option Nat) (i : FeeLine) : Nat :=
  let limit := match i.kind with
    | .expert => x.expertCeiling
    | .counsel => rate
    | _ => i.charge.hourlyCentsReasonableAndAdmissible
  let raw := (start.map (fun d => TraderRights.permittedItem d limit i.charge)).getD 0
  if i.kind == .counsel && i.nominalFeeToAdvocateOrEmployer && x.inCourt then raw
  else min raw i.admissiblePaidLimit
structure CostCeilings where
  conventional : Bool
  positionBegins : Option Nat
  offerDay : Option Nat
  administrativeFrom : Option Nat
  litigation : TraderRights.Costs
  administrativeMaxCents : Nat
  litigationMaxCents : Nat
  reviewWithinMailLimit : Bool
  joined : Bool
  rebuttablePresumption : Bool
  deriving Repr, DecidableEq, ToJson
def feeCeilings (x : FeeLitigation) : Option CostCeilings := do
  let q := x.party
  guard (q.jurisdiction == .irs)
  let c ← (TraderRights.litigation q).toOption
  let ok := q.federal2412Requirements && q.statutoryProceedingAndVenue && !q.sovereignOrCreditor
  let normal := ok && TraderRights.conventional q
  let offer := if ok && x.inCourt && !normal then TraderRights.byOffer q.timing else none
  let admin := if (normal || offer.isSome) && (x.inCourt || timelyFeeRequest x.finalIRSMailed x.adminFiled)
    then (earlierAdministrativeDay x true).map (max (offer.getD 0)) else none
  let fees (isAdmin : Bool) :=
    ((x.extra.filter (fun i => i.administrative == isAdmin)).map
       (allowedFeeLine x c.ceilingPerHourCents (if isAdmin then admin else c.fromDay))).sum
  let inCourt := if x.inCourt then c else {c with fromDay := none,discretionaryMaximumCents := 0}
  return ⟨normal,earlierAdministrativeDay x false,offer,admin,inCourt,fees true,
    if x.inCourt then c.discretionaryMaximumCents + fees false else 0,
    timelyFeeRequest x.costDecisionMailed x.reviewFiled,x.consolidateUnderD && !x.judgeDeclinesConsolidation,
    x.IRSIgnoredGeneralGuidance || x.IRSIgnoredGuidanceToTaxpayer⟩
def feesFromLastOffer : FeeLitigation :=
  {party := TraderRights.negotiation 1400000,inCourt := true,expertCeiling := 7500,firstProposedWithReview := some 1,
   extra := [⟨.expert,true,⟨134,12000,1,true,0⟩,12000,false⟩,
             ⟨.expert,true,⟨135,12000,2,true,0⟩,24000,false⟩]}
theorem offer_limits_admin_and_court :
    ((feeCeilings feesFromLastOffer).map (·.administrativeMaxCents)) = some 15000 ∧
    ((feeCeilings feesFromLastOffer).map (·.litigationMaxCents)) = some 250000 :=
  by decide +kernel

def federalTaxCostsRows (x : FeeLitigation) : TradeRows :=
  let q := x.party
  let s := q.timing
  let last := TraderRights.lastOffer s
  let v := feeCeilings x
  let normal := v.any (·.conventional)
  let used := v.bind (·.offerDay)
  let ok (b : Bool) := traceIf b "Applies"
  let day (n : Option Nat) := countIf n.isSome (n.getD 0)
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let item (k : LegalService) := countIf true (x.extra.filter (fun i => i.kind == k)).length

  List.flatten
    [[[ok q.statutoryProceedingAndVenue],
      [pay true ((v.map (·.administrativeMaxCents)).getD 0)],
      [pay x.inCourt ((v.map (·.litigationMaxCents)).getD 0)],
      [ok q.courtFindsRemediesExhausted],
      [countIf true (x.extra.filter (·.charge.governmentAllocatedAndNotUnreasonablyProtracted)).length],
      [countIf true (x.extra.filter (·.charge.governmentAllocatedAndNotUnreasonablyProtracted)).length],
      [ok (timelyFeeRequest x.finalIRSMailed x.adminFiled)],
      [ok x.inCourt],
      [ok x.inCourt],
      [item .clerk],
      [checkIf true "Market rates"],
      [item .expert, pay true x.expertCeiling],
      [item .study],
      [item .counsel, pay true ((v.map (·.litigation.ceilingPerHourCents)).getD 0)],
      [pay q.costsDuring2025OnlyProofOfRatesAndAmounts (TraderRights.standardRate .irs)]],
     List.replicate 3 [pay true ((v.map (·.administrativeMaxCents)).getD 0)],
     [[day (earlierAdministrativeDay x true)],
      [item .counsel],
      [ok (x.inCourt && x.extra.any (·.nominalFeeToAdvocateOrEmployer))],
      [ok normal],
      [ok normal],
      [ok q.prevailedOnAmountOrSignificantIssues],
      [ok q.prevailedOnAmountOrSignificantIssues],
      [ok q.federal2412Requirements],
      [ok q.governmentEstablishedSubstantialJustification],
      [ok (v.any (·.rebuttablePresumption))],
      [ok x.priorLossesInOtherCircuits],
      [ok (v.any (·.rebuttablePresumption))],
      [ok x.IRSIgnoredGeneralGuidance],
      [ok x.IRSIgnoredGuidanceToTaxpayer],
      [ok normal],
      [traceIf (!x.inCourt) "Determination by IRS"],
      [traceIf x.inCourt "Court determines"],
      [checkIf true "28 USC §2412(d)(2)(B)"],
      [ok (x.wealthGroup == .estate || x.wealthGroup == .trust)],
      [checkIf (x.wealthGroup == .estate) "Decedent death date"],
      [checkIf (x.wealthGroup == .trust) "Last relevant taxable year end"],
      [checkIf (x.wealthGroup == .marriedJoint) "Separate spouses"],
      [day used],
      [ok (s.concludedBySettlement || !s.liabilityAmountAtIssue)],
      [ok s.concludedBySettlement],
      [ok (!s.liabilityAmountAtIssue)]],
     List.replicate 3 [day used],
     [[ok normal],
      [ok (!x.inCourt)]],
     List.replicate 3 [ok x.inCourt],
     [[day (earlierAdministrativeDay x false)],
      [day x.appealsNoticeReceived],
      [day x.deficiencyNotice],
      [checkIf (v.any (fun z => z.administrativeMaxCents > 0)) "31 USC §1304"],
      [checkIf x.inCourt "Payment as judgment of court"]],
     List.replicate 3 [ok x.consolidateUnderD],
     [[ok (v.any (·.joined))],
      [traceIf x.inCourt "Appealable as judgment"],
      [ok (v.any (·.reviewWithinMailLimit))],
      [checkIf x.reviewFiled.isSome "Tax Court order review"]],
     List.replicate 3 [day (last.map (·.whenMade))],
     [[pay last.isSome ((last.map (·.centsExInterest)).getD 0)],
      [ok (last.any (·.inWritingToUnitedStatesByPartyDesignatedAndSpecifiesLiability))],
      [day (last.map (TraderRights.sufficientDays s))],
      [countIf true s.firstProposedAllowingAppeals],
      [countIf true s.firstProposedAllowingAppeals],
      [countIf (s.dateFirstSetForTrial ≥ 30) (s.dateFirstSetForTrial-30)]]]

def legalCostCapsCalcRule (k : String) (x : FeeLitigation) : Option (Resolution CostCeilings) := do
  guard (["US:7430"].contains k)
  let r ← feeCeilings x
  return .onlyWhen true r r

theorem legalCostCapsCalc_exact (k : String) (x : FeeLitigation) (r : CostCeilings) :
    resolve (legalCostCapsCalcRule k) x = some r ↔ permits (legalCostCapsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive LegalCostCapsQuestion where
  | federalTaxCosts (facts : FeeLitigation)
  deriving Repr, ToJson, FromJson

def legalCostCapsPlan : LegalCostCapsQuestion → Plan TradeEffect
  | .federalTaxCosts x => ⟨"US:7430",federalTaxCostsRows x⟩

abbrev legalCostCapsRule := readPlan legalCostCapsPlan
theorem legalCostCaps_cases (k : String) (x : LegalCostCapsQuestion) (v : Judgments TradeEffect) :
    resolve (legalCostCapsRule k) x = some v ↔ permits (legalCostCapsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
