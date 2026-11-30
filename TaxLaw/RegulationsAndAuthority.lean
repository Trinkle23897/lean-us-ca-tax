import TaxLaw.MarketEntries
import TaxLaw.StatutoryAuthority

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace AgencyDerive
deriving instance Repr,ToJson,FromJson for Examination.RuleDates,Examination.Assistance,Examination.Nonbinding
end AgencyDerive

open California (Date)
inductive RegState where
  | proposed | temporary | finalReplacement | finalStandalone
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CustodyType where
  | general | compromise | realEstate | levySurplus | landSurplus | reports | malpractice | interagency | publicRuling | stateHelp | assigned
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OrderedItem where
  | levy | chapter64 | bankruptcy | chapter78 | designated | noneHere
  deriving Repr, DecidableEq, ToJson, FromJson
structure AdminDuty where
  chapter : Nat
  incident : Bool
  expressOther : Bool
  existingJustice : Bool
  deriving Repr, ToJson, FromJson

structure TreasuryStaff where
  overrideSecretary : Bool
  fieldAssignment : Bool
  priorDisqualifyingDismissal : Bool
  failedToPayDemand : Bool
  unaccounted : Nat
  notice : Option Date
  deriving Repr, ToJson, FromJson

structure RulePackage where
  policy : Examination.RuleDates
  form : RegState
  authorityElsewhere : Bool
  forDefect : Bool
  sba : Option Date
  deriving Repr, ToJson, FromJson

structure DailyAccount where
  source : CustodyType
  grossCents : Nat
  costsTaxesCents : Nat
  accepted : Option Bool
  deriving Repr, ToJson, FromJson

structure AdvocateOrder where
  request : Examination.Assistance
  subject : OrderedItem
  publishedGuidanceIgnored : Bool
  orderIssued : Bool
  authorizedReview : Bool
  writtenReasons : Bool
  irsAction : Bool
  contractor : Bool
  received : Option Date
  decided : Option Date
  suspension : Option (Date × Date)
  deriving Repr, ToJson, FromJson

structure CriticalPay where
  appointed : Date
  authority : Nat
  criticalIT : Bool
  deriving Repr, ToJson, FromJson

structure StartCode where
  chapter : Nat
  event : Date
  yearStart : Date
  service : Date
  earlierE : Bool
  formerTax : Bool
  legacySavings : Bool
  afterSpecialDate : Option Date
  deriving Repr, ToJson, FromJson

inductive AuthorityResult where
  | office (justice custom : Bool)
  | personnel (appointmentAllowed fieldDirected : Bool) (demand : Nat) (assessed : Option Date)
  | regulation (barred : Bool) (outsideExpiry commentsDue : Option Date) (timely : Option Bool)
  | construction (force : Bool)
  | account (treasury deposit service agencyReimbursement refund other : Nat)
  | order (statutoryHardship applicationEligible favorable mayRevise : Bool)
      (duringRequest specificPeriod : Option (Date × Date))
  | employment (allowed : Bool)
  | transition (use1954 preserve : Bool)
  deriving Repr,DecidableEq,ToJson
def attorneyAdmin (x : AdminDuty) :=
  x.chapter == 53 || (x.chapter ≥ 61 && x.chapter ≤ 80 && x.incident)
def regulationComments (x : RulePackage) :=
  x.sba.map (California.Statute.plusDays 28)
def agencyPosition (x : CriticalPay) :=
  x.criticalIT && x.appointed.valid && 20190701 ≤ x.appointed.stamp && x.appointed.stamp ≤ 20250930 &&
    [9503,9504,9505].contains x.authority
def specialServices (s : CustodyType) :=
  [CustodyType.reports,.malpractice,.interagency,.publicRuling].contains s
def agencyReceipts (x : DailyAccount) : AuthorityResult :=
  let n := x.grossCents
  let fromOffer := x.source == .compromise || x.source == .realEstate
  let deposit := if fromOffer && x.accepted.isNone then n else
    if x.source == .levySurplus || x.source == .landSurplus then n-x.costsTaxesCents else 0
  let refund := if fromOffer && x.accepted == some false then n else 0
  let services := if specialServices x.source then n else 0
  let agencies := if x.source == .stateHelp then min (n/10) x.costsTaxesCents else 0
  let other := if x.source == .assigned then n else 0
  .account (n-deposit-refund-services-agencies-other) deposit services agencies refund other
def agencyDates (d e : Date) := d.valid && e.valid && d.stamp ≤ e.stamp
def reviewInterval (x : AdvocateOrder) : Option (Date × Date) := do
  let d ← x.received
  let e ← x.decided
  guard (x.request.application && x.subject != .noneHere && x.irsAction && agencyDates d e)
  return (d,e)
def orderInterval (x : AdvocateOrder) : Option (Date × Date) := do
  let z ← x.suspension
  guard (x.orderIssued && x.subject != .noneHere && x.irsAction && agencyDates z.1 z.2)
  return z
def codeCommenced (x : StartCode) :=
  let c := x.chapter
  let enactment := 19540816
  let t := x.event.stamp
  let rule :=
    if [1,2,6].contains c then x.yearStart.stamp > 19531231 && t > enactment
    else if c == 3 || c == 12 then t ≥ 19550101
    else if c == 22 then t ≥ 19550101 && x.service.stamp ≥ 19550101
    else if 21 ≤ c && c < 61 && c != 53 && !x.earlierE then t ≥ 19550101
    else if c ≥ 61 && x.formerTax then
      if [63,64,65].contains c then t ≥ 19550101 else 73 ≤ c && c ≤ 80 && t > enactment
    else t > enactment
  x.event.valid && (x.afterSpecialDate.map (fun d => d.valid && t > d.stamp)).getD rule

def regDelay : RulePackage :=
  ⟨⟨⟨2021,1,1⟩,⟨2025,2,1⟩,⟨2025,2,1⟩,none,none,⟨2024,12,31⟩,false,false,false,false⟩,
   .temporary,false,false,some ⟨2025,2,10⟩⟩
def heldRefund : AdvocateOrder :=
  ⟨⟨true,false,31,false,true,false⟩,.levy,true,true,true,true,true,false,
    some ⟨2025,6,1⟩,some ⟨2025,7,2⟩,none⟩

def administerCodeValue (x : AdminDuty) : AuthorityResult :=
  .office (attorneyAdmin x) x.expressOther

def staffDirectionValue (x : TreasuryStaff) : AuthorityResult :=
  .personnel (!x.overrideSecretary && !x.priorDisqualifyingDismissal)
    (!x.overrideSecretary && x.fieldAssignment) x.unaccounted
    (if x.failedToPayDemand && x.unaccounted > 0 then x.notice else none)

def regulationDatesValue (x : RulePackage) : AuthorityResult :=
  .regulation (Examination.barred x.policy)
    (if x.form == .temporary then some (Procedure.months x.policy.issued 36) else none)
    (regulationComments x)
    (if x.form == .finalStandalone then (regulationComments x).map (fun d => decide (d.stamp ≤ x.policy.issued.stamp)) else none)

def editorialAidValue (x : Examination.Nonbinding) : AuthorityResult :=
  .construction (Examination.interpretiveEffect x)

def dailyDepositsValue (x : DailyAccount) : AuthorityResult :=
  agencyReceipts x

def hardshipOrderValue (x : AdvocateOrder) : AuthorityResult :=
  let y := Examination.advocate x.request
  .order y.1 y.2.1 x.publishedGuidanceIgnored
    (x.orderIssued && x.authorizedReview && x.writtenReasons) (reviewInterval x) (orderInterval x)

def payWindowValue (x : CriticalPay) : AuthorityResult :=
  .employment (agencyPosition x)

def transitionDatesValue (x : StartCode) : AuthorityResult :=
  .transition (codeCommenced x) x.legacySavings

theorem pay_authority_closes :
    agencyPosition ⟨⟨2025,9,30⟩,9504,true⟩ ∧ !agencyPosition ⟨⟨2025,10,1⟩,9504,true⟩ := by decide +kernel
def administerCodeRows (x : AdminDuty) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let j := attorneyAdmin x

  [[traceIf (!j && !x.expressOther) "Treasury"],
   [ok j],
   [ok (x.chapter == 53)],
   [ok (j && x.chapter != 53)],
   [traceIf j "Preserve interpretations and consult Treasury"],
   [traceIf j "Preserve interpretations and consult Treasury"],
   [ok x.existingJustice]]

def staffDirectionRows (x : TreasuryStaff) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  List.flatten
    [[[ok (!x.overrideSecretary && !x.priorDisqualifyingDismissal)]],
     List.replicate 3 [ok (!x.overrideSecretary && x.fieldAssignment)],
     [[val (x.unaccounted > 0) x.unaccounted, day x.notice],
      [ok x.priorDisqualifyingDismissal]]]

def regulationDatesRows (x : RulePackage) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let p := x.policy
  let temp := x.form == .temporary
  let single := x.form == .finalStandalone

  List.flatten
    [[[ok (!x.authorityElsewhere)],
      [ok (Examination.barred p)],
      [dateIf true p.filedRegister],
      [day p.relevantPreliminaryFilingForFinal],
      [day p.publicSubstantialNotice],
      [ok (Examination.eventWithin18 p.enactment p.issued || Examination.eventWithin18 p.enactment p.filedRegister)],
      [ok (p.retroactivityForAbuseOrDefectDirected && !x.forDefect)],
      [ok (p.retroactivityForAbuseOrDefectDirected && x.forDefect)],
      [ok p.internalPoliciesPracticesOrProcedures],
      [ok p.supersedingLegislativeGrantUsed],
      [ok p.authorizedTaxpayerElection],
      [checkIf true "Confirm Treasury ruling, directions and forms"],
      [checkIf true "Confirm Treasury ruling, directions and forms"],
      [ok p.authorizedTaxpayerElection],
      [traceIf temp "Also issue proposed regulation"],
      [dateIf temp (Procedure.months p.issued 36)],
      [day (regulationComments x)]],
     List.replicate 3 [traceIf (x.form == .finalReplacement) "Consider SBA comments and discuss response in preamble"],
     [[traceIf single "Standalone final requires SBA process"],
      [ok (single && (regulationComments x).any (fun d => d.stamp ≤ p.issued.stamp))],
      [traceIf single "Standalone final requires SBA process"]]]

def editorialAidRows (x : Examination.Nonbinding) : TradeRows :=
  let cross := match x with | .seeCrossReference => true | _ => false

  [[traceIf cross "Convenience only"],
   [traceIf (!cross) "Placement and outline carry no inference"]]

def dailyDepositsRows (x : DailyAccount) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let s := x.source
  let n := x.grossCents
  let offer := s == .compromise || s == .realEstate
  let surplus := n-x.costsTaxesCents

  [[pay (s == .general) n],
   [pay (offer && x.accepted.isNone) n],
   [pay (s == .compromise) n],
   [pay (s == .realEstate) n],
   [pay (s == .levySurplus) surplus],
   [pay (s == .landSurplus) surplus],
   [traceIf (offer && x.accepted == some true) "Deposit", traceIf (offer && x.accepted == some false) "Refund"],
   [pay (specialServices s) n],
   [pay (s == .reports) n],
   [pay (s == .malpractice) n],
   [pay (s == .interagency) n],
   [pay (s == .publicRuling) n],
   [pay (specialServices s) n],
   [pay (s == .stateHelp) (n/10)],
   [pay (s == .stateHelp) (n/10-x.costsTaxesCents)]]

def hardshipOrderRows (x : AdvocateOrder) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let q := x.request
  let issued := x.orderIssued && x.subject != .noneHere
  let item (t : OrderedItem) := ok (issued && x.subject == t)

  [[ok (Examination.advocate q).2.1],
   [ok q.advocateFindsActualOrImminentHardshipCaused],
   [ok q.otherRegulatoryCriteria],
   [ok (Examination.advocate q).1],
   [ok q.immediateThreat],
   [countIf (q.accountDelayDays > 30) q.accountDelayDays],
   [ok q.significantCostsOrEnduringOrIrreparableInjury],
   [ok q.significantCostsOrEnduringOrIrreparableInjury],
   [ok x.publishedGuidanceIgnored],
   [ok issued],
   [item .levy],
   [ok (issued && x.subject != .levy)],
   [item .chapter64],
   [item .bankruptcy],
   [item .chapter78],
   [item .designated],
   [ok (issued && x.authorizedReview && x.writtenReasons)],
   [ok x.authorizedReview],
   [ok x.writtenReasons],
   [ok (x.irsAction && x.subject != .noneHere)],
   [day ((reviewInterval x).map Prod.fst), day ((reviewInterval x).map Prod.snd)],
   [day ((orderInterval x).map Prod.fst), day ((orderInterval x).map Prod.snd)],
   [traceIf (!q.application) "Advocate may act independently"],
   [traceIf issued "Includes authorized designee"],
   [ok (issued && x.contractor)]]

def payWindowRows (x : CriticalPay) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := agencyPosition x

  List.flatten
    [[[ok a]],
     List.replicate 4 [ok (a && x.authority == 9503)],
     [[ok (a && x.authority == 9504)]],
     List.replicate 3 [ok (a && x.authority == 9505)]]

def transitionDatesRows (x : StartCode) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := codeCommenced x
  let c := x.chapter
  let ch (n : Nat) := ok (a && c == n)

  List.flatten
    [[[ok a],
      [ok (a && [1,2,6].contains c)],
      [ch 3],
      [day x.afterSpecialDate]],
     List.replicate 3 [ok (x.formerTax && c == 1 && x.event.stamp > 19540331)],
     [[ch 11],
      [ch 12],
      [ok (a && 21 ≤ c && c < 31)],
      [ok (a && 31 ≤ c && c < 51)],
      [ok (a && 51 ≤ c && c < 61)],
      [ok (a && 61 ≤ c)],
      [ok (x.event.stamp ≥ 19550101 && [63,64,65].contains c)],
      [ok (x.formerTax && a && 73 ≤ c && c ≤ 80)],
      [ch 73],
      [ch 74],
      [ch 75],
      [ch 76],
      [ch 77],
      [ch 78],
      [ch 79],
      [ch 80],
      [ok (x.formerTax && !a)],
      [ok (x.afterSpecialDate.isNone && a)]],
     List.replicate 9 [traceIf x.legacySavings "Apply specific statutory savings provision"],
     [[traceIf true "Use corresponding provision of the applicable code"]]]

inductive AdministrativeAuthorityQuestion where
  | administerCode (facts : AdminDuty)
  | staffDirection (facts : TreasuryStaff)
  | regulationDates (facts : RulePackage)
  | editorialAid (facts : Examination.Nonbinding)
  | dailyDeposits (facts : DailyAccount)
  | hardshipOrder (facts : AdvocateOrder)
  | payWindow (facts : CriticalPay)
  | transitionDates (facts : StartCode)
  deriving Repr, ToJson, FromJson

def administrativeAuthorityPlan : AdministrativeAuthorityQuestion → Plan TradeEffect
  | .administerCode x => ⟨"US:7801",administerCodeRows x⟩
  | .staffDirection x => ⟨"US:7804",staffDirectionRows x⟩
  | .regulationDates x => ⟨"US:7805",regulationDatesRows x⟩
  | .editorialAid x => ⟨"US:7806",editorialAidRows x⟩
  | .dailyDeposits x => ⟨"US:7809",dailyDepositsRows x⟩
  | .hardshipOrder x => ⟨"US:7811",hardshipOrderRows x⟩
  | .payWindow x => ⟨"US:7812",payWindowRows x⟩
  | .transitionDates x => ⟨"US:7851",transitionDatesRows x⟩

abbrev administrativeAuthorityRule := readPlan administrativeAuthorityPlan
theorem administrativeAuthority_cases (k : String) (x : AdministrativeAuthorityQuestion) (v : Judgments TradeEffect) :
    resolve (administrativeAuthorityRule k) x = some v ↔ permits (administrativeAuthorityRule k) x v :=
  prescribed_effect _ _ _

def administrativeAuthorityAnswer (x : AdministrativeAuthorityQuestion) :=
  some (match x with
    | .administerCode q => administerCodeValue q
    | .staffDirection q => staffDirectionValue q
    | .regulationDates q => regulationDatesValue q
    | .editorialAid q => editorialAidValue q
    | .dailyDeposits q => dailyDepositsValue q
    | .hardshipOrder q => hardshipOrderValue q
    | .payWindow q => payWindowValue q
    | .transitionDates q => transitionDatesValue q)

def administrativeAuthorityCalcRule (k : String) (x : AdministrativeAuthorityQuestion) : Option (Resolution AuthorityResult) := do
  let ok : Bool := match x with
    | .administerCode _ => k == "US:7801"
    | .staffDirection _ => k == "US:7804"
    | .regulationDates _ => k == "US:7805"
    | .editorialAid _ => k == "US:7806"
    | .dailyDeposits _ => k == "US:7809"
    | .hardshipOrder _ => k == "US:7811"
    | .payWindow _ => k == "US:7812"
    | .transitionDates _ => k == "US:7851"
  guard ok
  let r ← administrativeAuthorityAnswer x
  return .onlyWhen true r r

theorem administrativeAuthorityCalc_exact (k : String) (x : AdministrativeAuthorityQuestion) (r : AuthorityResult) :
    resolve (administrativeAuthorityCalcRule k) x = some r ↔ permits (administrativeAuthorityCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
