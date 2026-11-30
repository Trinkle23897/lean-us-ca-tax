import TaxLaw.MarketEntries
import TaxLaw.TaxCorrection

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Elections (Finding ErrorItem Finality Relationship Mitigation Redetermination)
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive BasisMistake where
  | inclusion | recognized | capitalAccount | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure OneItemRelief where
  data : Mitigation
  subjectToRevenueLaw : Bool := true
  basisError : BasisMistake := .other
  holidays : List Date := []
  -- Original adjustments signed positive for assessments and
  -- negative for refunds. In a revised agreement atDate is the
  -- effective date of alteration or revocation.
  paidOriginalAdjustment : List (Nat × Int) := []
  previousAgreementReliefAndNewFinalTermsVerified : Bool := false
  carrybackLossClose : List (Nat × Date) := []
  deriving Repr, ToJson, FromJson

def basisMeeting (x : OneItemRelief) : Bool :=
  match x.data.facts.error with
  | .basis _ _ yes => yes && (x.basisError != BasisMistake.other)
  | _ => true

def correctedYearChange (x : OneItemRelief) (y : Redetermination) :=
  let collected := (x.paidOriginalAdjustment.find? (fun s => s.1 == y.year)).map Prod.snd
  Elections.delta y - collected.getD 0

def revisedDetermination (x : OneItemRelief) :=
  !x.paidOriginalAdjustment.isEmpty && x.previousAgreementReliefAndNewFinalTermsVerified &&
    x.data.facts.kind == .signedMitigationAgreement

structure CorrectionsDue where
  qualifies : Bool
  timely : Bool
  lastBusinessDay : Date
  assessmentOrRefund : List (Nat × Int)
  noInterestBefore : List (Nat × Date)
  deriving Repr, DecidableEq, ToJson

def errorYearRemedy (x : OneItemRelief) : Option CorrectionsDue := do
  let m := x.data
  let p := m.facts
  let all := m.errorYear::m.affected172Or1212Only
  let years := all.map (·.year)
  let paid := x.paidOriginalAdjustment.map Prod.fst
  let amended := revisedDetermination x
  guard (m.oneItemCompleteYearsFinalFactsOtherTimeLimitsResolved && p.atDate.valid && m.actionOn.valid &&
    years.eraseDups == years && all.all (fun y => y.rebates ≤ y.declared+y.earlierDeficiencies) &&
    paid.eraseDups == paid && paid.all years.contains && (paid.isEmpty || amended) &&
    x.carrybackLossClose.all (fun y => years.contains y.1 && y.2.valid && y.2.year>y.1))
  let direct := Elections.remedy m
  let last ← Returns.following direct.nominalLastDay x.holidays
  let timely := p.atDate.stamp ≤ m.actionOn.stamp && m.actionOn.stamp ≤ last.stamp
  guard (amended || Elections.validAdjustment m)
  let accepted := x.subjectToRevenueLaw && !p.employmentTax &&
    (amended || (basisMeeting x && direct.qualifies))
  let items := if accepted && timely then all.map (fun y => (y.year,correctedYearChange x y)) else []
  return ⟨accepted,timely,last,items,if items.isEmpty then [] else x.carrybackLossClose⟩

def adjustmentTestRows (x : OneItemRelief) : TradeRows :=
  let p := x.data.facts
  let more := decide (Elections.delta x.data.errorYear>0)
  let regular := !Elections.openOriginally p
  let conflicting := regular && Elections.partyTest p more
  let ok := (errorYearRemedy x).any (·.qualifies)
  [[traceIf ok "Reopen statutory error otherwise barred except §7122"],
   [traceIf conflicting "Adopted inconsistent position"],
   [traceIf (!more && conflicting) "Secretary's position supports refund"],
   [traceIf (more && conflicting) "Taxpayer's position supports assessment"],
   [traceIf (regular && p.positionsAdoptedAgainstEarlierTreatment) "Inconsistent prior treatment"],
   [traceIf (p.error == .doubleExclusion false && p.openAtFirstSpecifiedWrittenAssertion)
     "Assessment open at first §6212 notice or Tax Court assertion"],
   [traceIf (p.error == .disallowanceBoth && p.openAtFirstSpecifiedWrittenAssertion)
     "Refund open when taxpayer first asserted in writing"],
   [traceIf (more && p.error != .doubleExclusion false && Elections.other1313 p.inErrorYear &&
      p.relatedAtFirstPositionOrFinality) "Related also at first inconsistent claim or determination"]]

def circumstanceRows (x : OneItemRelief) : TradeRows :=
  let p := x.data.facts
  let found := Elections.determined p.kind && Elections.described p && basisMeeting x
  let item := fun e s => traceIf (found && p.error == e) s
  let (basis,buyer,donor) := match p.error with
    | .basis b g _ => (found,b,g)
    | _ => (false,false,false)
  [[traceIf found "Listed circumstance"],[item .includedTwice "Same income included twice"],
   [item .allowedTwice "Deduction or credit allowed twice"],
   [item (.doubleExclusion true) "Exclusion of item reported or tax paid"],
   [item (.doubleExclusion false) "Exclusion of unreported, unpaid item"],
   [item .disallowanceBoth "Double disallowance"],[item .correlativeTrust "Estate or trust correlative item"],
   [item .correlativeRelatedCorporations "Affiliated corporate deduction or credit"],
   [traceIf basis "Basis determination depends on prior transaction"],
   [traceIf basis "Qualifying chain"],[traceIf (basis && p.inErrorYear == .same) "Same taxpayer"],
   [traceIf (basis && buyer) "Acquired title in transaction and passed it on"],
   [traceIf (basis && donor) "Held title at transaction with §1015(a) chain"],
   [traceIf basis "Error in predicate transaction"],
   [traceIf (basis && x.basisError == .inclusion) "Inclusion or omission"],
   [traceIf (basis && x.basisError == .recognized) "Recognition of gain or loss"],
   [traceIf (basis && x.basisError == .capitalAccount) "Deduction or capital charge"]]

def determinationRows (x : OneItemRelief) : TradeRows :=
  let p := x.data.facts
  let done := Elections.determined p.kind
  let day := fun kind => dateIf (p.kind == kind) p.atDate
  let related := fun kind => countIf (p.inErrorYear == kind) x.data.errorYear.year
  let allowed := p.kind == .refundAllowedOrOffsetNotice
  let denied := p.kind == .deniedOrOffsetItem true false
  [[dateIf done p.atDate],[day .courtFinal],[day .closing7121],
   [dateIf (allowed || denied) p.atDate],[dateIf allowed p.atDate],[dateIf denied p.atDate],
   [day .signedMitigationAgreement],[traceIf x.subjectToRevenueLaw "Taxpayer under applicable revenue law"],
   [countIf (Elections.other1313 p.inErrorYear) x.data.errorYear.year],
   [related .spouses],[related .grantorFiduciary],[related .grantorBeneficiary],
   [related .fiduciaryBeneficiaryOrHeir],[related .decedentEstate],[related .partners],[related .affiliated1504]]

def recomputationRows (x : OneItemRelief) : TradeRows :=
  let o := errorYearRemedy x
  let y := x.data.errorYear
  let q := o.any (·.qualifies)
  let r := o.getD ⟨false,false,x.data.actionOn,[],[]⟩
  let assessed := q && r.timely
  [[valueIf q (Elections.taxDetermined y),checkIf o.isNone "Verify prior taxes, agreement changes and civil dates"],
   [valueIf q (y.declared+y.earlierDeficiencies)],[valueIf q y.declared],
   [valueIf q y.earlierDeficiencies],[valueIf q y.rebates],
   valueIf q (Elections.delta y) :: r.assessmentOrRefund.map (fun a => valueIf assessed a.2),
   [dateIf q r.lastBusinessDay,valueIf (assessed && revisedDetermination x) (correctedYearChange x y)] ++
     r.noInterestBefore.map (fun z => dateIf assessed z.2),
   [traceIf q "No unrelated offset, claim, recovery or refund suit"],
   [traceIf x.data.facts.employmentTax "Employment tax outside part"]]

def errorYearRemedyRule (k : String) (x : OneItemRelief) : Option (Resolution CorrectionsDue) := do
  guard (["US:1311","US:1312","US:1313","US:1314"].contains k)
  let v ← errorYearRemedy x
  return .onlyWhen true v v

theorem errorYearRemedy_exact (k : String) (x : OneItemRelief) (v : CorrectionsDue) :
    resolve (errorYearRemedyRule k) x = some v ↔ permits (errorYearRemedyRule k) x v :=
  prescribed_effect _ _ _

def julyRelief (d : Nat) : OneItemRelief := {data := Elections.refundJuly d}
def unreportedRemedy (openAtFirst : Bool) : OneItemRelief := {data := Elections.twiceOmitted openAtFirst}

def revisedAgreement : OneItemRelief :=
  let m := Elections.refundJuly 8
  {data := {m with facts := {m.facts with kind := .signedMitigationAgreement}},
   paidOriginalAdjustment := [(2018,-5700),(2019,-1000)],previousAgreementReliefAndNewFinalTermsVerified := true}

theorem revised_adjustment_accounts_for_previous_refunds :
    (errorYearRemedy revisedAgreement).map (·.assessmentOrRefund) = some [(2018,400),(2019,100)] :=
  by decide +kernel

theorem closed_anniversary_and_omission :
    (errorYearRemedy (julyRelief 9)).map (·.timely) = some false ∧
    (errorYearRemedy {(julyRelief 9) with holidays := [⟨2026,7,8⟩]}).map (·.timely) = some true ∧
    (errorYearRemedy (unreportedRemedy true)).map (·.qualifies) = some true ∧
    (errorYearRemedy (unreportedRemedy false)).map (·.qualifies) = some false :=
  by decide +kernel

inductive ErrorYearQuestion where
  | reopen (facts : OneItemRelief)
  | circumstance (facts : OneItemRelief)
  | finality (facts : OneItemRelief)
  | recompute (facts : OneItemRelief)
  deriving Repr, ToJson, FromJson

def errorYearsPlan : ErrorYearQuestion → Plan TradeEffect
  | .reopen x => ⟨"US:1311",adjustmentTestRows x⟩
  | .circumstance x => ⟨"US:1312",circumstanceRows x⟩
  | .finality x => ⟨"US:1313",determinationRows x⟩
  | .recompute x => ⟨"US:1314",recomputationRows x⟩

abbrev errorYearsRule := readPlan errorYearsPlan
theorem errorYears_cases (k : String) (x : ErrorYearQuestion) (v : Judgments TradeEffect) :
    resolve (errorYearsRule k) x = some v ↔ permits (errorYearsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
