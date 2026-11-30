import TaxLaw.MarketEntries
import TaxLaw.AppealStay

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive MandateStage where
  | pending | timeExpired | denied | supremeAffirm | supremeChange | appellateChange | rehearing
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CertiorariCondition where
  | pending | expired | denied | affirmed
  deriving Repr, DecidableEq, ToJson, FromJson

inductive VenueMatter where
  | individual | entity | plan | exemptOrg | partnership | spouse | collectionIndividual | collectionEntity | issuer | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure DecisionReview where
  appeal : Proceedings.Appeal
  kind : VenueMatter
  stage : MandateStage := .pending
  certiorari : CertiorariCondition := .pending
  operativeDate : Option California.Date := none
  correctionStarted : Option California.Date := none
  corrected : Option California.Date := none
  interestMotion : Option California.Date := none
  assessedInterest6215 : Bool := false
  fullyPaidWithInterest : Bool := false
  courtFoundOverpayment : Bool := false
  estate6166Motion : Bool := false
  deductibleFederalInterest : Nat := 0
  deductibleStateInterest : Nat := 0
  -- Circuit 0 is DC. Locations are as of filing of the relevant petition.
  residenceOrBusiness : Option Nat := none
  returnsOffice : Option Nat := none
  stipulated : Option Nat := none
  permittedInterlocutory : Option Nat := none
  interlocutoryCertified : Bool := false
  interlocutoryDays : Option Nat := none
  restraintOrder : Bool := false
  qualifyingPartnershipBond : Option Nat := none
  paymentAfterWaiverAndReductionRequested : Nat := 0
  deriving Repr, ToJson, FromJson
def dispositionDate (x : DecisionReview) : Option California.Date := do
  if let some d := Proceedings.finalAfter x.appeal then return d
  let d ← x.operativeDate
  let plus := California.Statute.plusDays 30 d
  match x.stage with
  | .pending | .rehearing => none
  | .timeExpired | .denied => some d
  | .supremeAffirm => some plus
  | .supremeChange | .appellateChange =>
    if x.stage == MandateStage.appellateChange && x.certiorari == CertiorariCondition.pending then none
    else if x.correctionStarted.any (fun g => d.stamp ≤ g.stamp && g.stamp ≤ plus.stamp)
      then x.corrected else some plus
def judicialCircuit (x : DecisionReview) : Nat :=
  if x.kind == .issuer then 0 else
  let loc := if x.kind == .other then 0 else
    x.residenceOrBusiness.getD (if x.kind == .entity then x.returnsOffice.getD 0 else 0)
  x.stipulated.getD (x.permittedInterlocutory.getD loc)
/-- IRS CCDM 35.1.1, interest jurisdiction. Payment and court-found
    overpayment are alternative paths under §7481(c)(2). -/
def reopenInterest (x : DecisionReview) :=
  !x.appeal.underSmallProcedure &&
    ((x.assessedInterest6215 && x.fullyPaidWithInterest) || x.courtFoundOverpayment) &&
    (dispositionDate x).any (fun d => x.interestMotion.any (fun t =>
      d.stamp ≤ t.stamp && t.stamp ≤ (Procedure.months d 12).stamp))
def appealStay7485 (x : DecisionReview) :=
  if x.kind == .partnership then Proceedings.canReview x.appeal && x.qualifyingPartnershipBond.isSome
  else Proceedings.byAppealStayed x.appeal
def security7485 (x : DecisionReview) :=
  let a := x.appeal
  if !appealStay7485 x then none else if x.kind == .partnership then x.qualifyingPartnershipBond
  else a.courtFixedAndApprovedConditionedBondByNotice.map (fun n =>
    if a.contestedPortion == 0 then 0 else
    n*(a.contestedPortion-x.paymentAfterWaiverAndReductionRequested)/a.contestedPortion)
structure ReviewMandate where
  appealLast : Option California.Date
  finalAtOrAfter : Option California.Date
  rerunForRehearing : Bool
  interestMayReopen : Bool
  deductibleOnEstateMotion : Nat
  eligibleInterlocutory : Bool
  circuit : Option Nat
  stay : Bool
  bondAfterWaiver : Option Nat
  deriving Repr, DecidableEq, ToJson
def judicialMandate (x : DecisionReview) : Option ReviewMandate := do
  let a := x.appeal
  guard (a.caseTypeFactsSecurityOrdersAndUnextendedCalendarVerified && a.ruled.valid &&
    [x.operativeDate,x.correctionStarted,x.corrected,x.interestMotion].all (fun t => t.all California.Date.valid) &&
    [x.residenceOrBusiness,x.returnsOffice,x.stipulated,x.permittedInterlocutory].all (fun t => t.all (· ≤ 11)))
  let reviewable := !a.underSmallProcedure
  let estate := if x.estate6166Motion then x.deductibleFederalInterest+x.deductibleStateInterest else 0
  return ⟨if reviewable then some (California.Statute.plusDays (Proceedings.period a) a.ruled) else none,
    dispositionDate x,reviewable && x.stage == .rehearing,reopenInterest x,estate,
    reviewable && x.interlocutoryCertified && x.interlocutoryDays.any (· ≤ 10),
    if reviewable then some (judicialCircuit x) else none,appealStay7485 x,security7485 x⟩
def successfulAppeal : DecisionReview :=
  {appeal := Proceedings.applied 90 false (some 90000),kind := .individual,residenceOrBusiness := some 9,
   stage := .denied,operativeDate := some ⟨2026,3,10⟩,paymentAfterWaiverAndReductionRequested := 12000,
   courtFoundOverpayment := true, interestMotion := some ⟨2027,3,10⟩}
theorem bond_proportion_and_interest_motion :
    security7485 successfulAppeal = some 75000 ∧ reopenInterest successfulAppeal = true ∧
    reopenInterest {successfulAppeal with interestMotion := some ⟨2027,3,11⟩} = false :=
  by decide +kernel

def finalityOfAppealRows (x : DecisionReview) : TradeRows :=
  let a := x.appeal
  let v := judicialMandate x
  let s := x.stage
  let retry := s == .rehearing
  let finish := dispositionDate x
  let effect (b : Bool) := dateIf (b && finish.isSome) (finish.getD a.ruled)
  let pay (b : Bool) (n : Nat) := valueIf b n
  let ok (b : Bool) := traceIf b "Applies"

  List.flatten
    [[[effect true],
      [effect (!a.underSmallProcedure && (Proceedings.finalAfter a).isSome)],
      [effect (s == .timeExpired)],
      [effect (s == .denied)],
      [effect (s == .supremeAffirm)],
      [effect (s == .supremeChange)],
      [effect (s == .appellateChange)],
      [effect (s == .appellateChange && x.certiorari == .expired)],
      [effect (s == .appellateChange && x.certiorari == .denied)],
      [effect (s == .appellateChange && x.certiorari == .affirmed)],
      [ok retry],
      [ok (retry && x.certiorari == .expired)],
      [ok (retry && x.certiorari == .denied)],
      [ok (retry && x.certiorari == .affirmed)],
      [traceIf retry "Recompute on rehearing decision"],
      [checkIf x.operativeDate.isSome "Final mandate if recalled within 30 days"],
      [effect a.underSmallProcedure],
      [ok (reopenInterest x)],
      [ok (reopenInterest x)],
      [ok x.assessedInterest6215],
      [ok x.fullyPaidWithInterest],
      [ok x.courtFoundOverpayment],
      [traceIf (reopenInterest x) "Treat interest award as overpayment. Reviewable order."]],
     List.replicate 3 [ok x.estate6166Motion],
     [[pay x.estate6166Motion x.deductibleFederalInterest],
      [pay x.estate6166Motion x.deductibleStateInterest],
      [pay x.estate6166Motion ((v.map (·.deductibleOnEstateMotion)).getD 0)]]]

def appealVenueRows (x : DecisionReview) : TradeRows :=
  let a := x.appeal
  let v := judicialMandate x
  let route (b : Bool) := countIf (b && !a.underSmallProcedure) (judicialCircuit x)
  let whereTo (k : VenueMatter) := route (x.kind == k)
  let ok (b : Bool) := traceIf b "Applies"

  [[traceIf (!a.underSmallProcedure) "Regional Courts of Appeals, then Supreme Court"],
   [ok (v.any (·.eligibleInterlocutory))],
   [ok x.interlocutoryCertified],
   [ok x.permittedInterlocutory.isSome],
   [ok x.restraintOrder],
   [route true],
   [whereTo .individual],
   [whereTo .entity],
   [whereTo .plan],
   [whereTo .exemptOrg],
   [whereTo .partnership],
   [whereTo .spouse],
   [route (x.kind == .collectionIndividual || x.kind == .collectionEntity)],
   [whereTo .collectionIndividual],
   [whereTo .collectionEntity],
   [route (judicialCircuit x == 0)],
   [route x.stipulated.isSome],
   [whereTo .issuer],
   [traceIf (!a.underSmallProcedure) "Affirm, modify or reverse, with or without remand"],
   [checkIf (!a.underSmallProcedure) "Appellate rules and bonds for costs"],
   [checkIf (!a.underSmallProcedure) "Appellate rules and bonds for costs"],
   [checkIf (!a.underSmallProcedure) "Additional security may be required"]]

def stayingSecurityRows (x : DecisionReview) : TradeRows :=
  let a := x.appeal
  let pay (b : Bool) (n : Nat) := valueIf b n
  let ok (b : Bool) := traceIf b "Applies"

  [[ok (appealStay7485 x)],
   [pay (x.kind != .partnership) (2*a.contestedPortion)],
   [ok a.incomeOrEstateJeopardyBond],
   [pay (security7485 x).isSome ((security7485 x).getD 0)],
   [pay (x.kind == .partnership && (appealStay7485 x)) (x.qualifyingPartnershipBond.getD 0)],
   [checkIf true "7482(c)(3)"],
   [checkIf true "9303 of title 31 , United States Code"]]

def securityLinksRows (x : DecisionReview) : TradeRows :=
  let a := x.appeal

  [[checkIf a.underSmallProcedure "§7463(b)"],
   [checkIf (!a.underSmallProcedure) "§7474"]]

def decisionAppealsCalcRule (k : String) (x : DecisionReview) : Option (Resolution ReviewMandate) := do
  guard (["US:7481","US:7482","US:7485","US:7487"].contains k)
  let r ← judicialMandate x
  return .onlyWhen true r r

theorem decisionAppealsCalc_exact (k : String) (x : DecisionReview) (r : ReviewMandate) :
    resolve (decisionAppealsCalcRule k) x = some r ↔ permits (decisionAppealsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DecisionAppealsQuestion where
  | finalityOfAppeal (facts : DecisionReview)
  | appealVenue (facts : DecisionReview)
  | stayingSecurity (facts : DecisionReview)
  | securityLinks (facts : DecisionReview)
  deriving Repr, ToJson, FromJson

def decisionAppealsPlan : DecisionAppealsQuestion → Plan TradeEffect
  | .finalityOfAppeal x => ⟨"US:7481",finalityOfAppealRows x⟩
  | .appealVenue x => ⟨"US:7482",appealVenueRows x⟩
  | .stayingSecurity x => ⟨"US:7485",stayingSecurityRows x⟩
  | .securityLinks x => ⟨"US:7487",securityLinksRows x⟩

abbrev decisionAppealsRule := readPlan decisionAppealsPlan
theorem decisionAppeals_cases (k : String) (x : DecisionAppealsQuestion) (v : Judgments TradeEffect) :
    resolve (decisionAppealsRule k) x = some v ↔ permits (decisionAppealsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
