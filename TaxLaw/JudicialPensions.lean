import TaxLaw.MarketEntries
import TaxLaw.FederalTaxJudges

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive TrialAssignment where
  | declaration | small | modest | collection | employment | informer | other
  deriving Repr, DecidableEq, ToJson, FromJson

deriving instance Repr, ToJson, FromJson for Proceedings.Removal
deriving instance Repr, ToJson, FromJson for Proceedings.TermFacts

structure JudicialService where
  special : Bool
  chief : Bool
  term : Proceedings.TermFacts
  entered : California.Date
  ageAtDeparture : Nat
  serviceMonths : Nat
  districtPayCents : Nat
  asOf : California.Date
  chiefAppointedAssigned : Bool := false
  assignment : TrialAssignment := .other
  deficiencyDisputed : Nat := 0
  overpayment : Nat := 0
  courtDelegatesDecision : Bool := false
  seatsOnPanel : Nat := 19
  attending : Nat := 0
  allowedTravelCents : Nat := 0
  removed : Bool := false
  byDisability : Bool := false
  noReappointment : Bool := false
  willingnessGiven : Option California.Date := none
  salaryStopped : Option California.Date := none
  electedWhileServing : Bool := false
  lateElection : Option California.Date := none
  successorEntered : Option California.Date := none
  revokedWithOPM : Option California.Date := none
  validFreezeElection : Option California.Date := none
  frozenRateCents : Nat := 0
  recallFullTimeMonths : Nat := 0
  recalledDaysThisYear : Nat := 0
  consentsExtra : Bool := false
  unable : Bool := false
  performingNow : Bool := false
  firstFailureRequired : Option California.Date := none
  disqualifyingPrivatePractice : Bool := false
  paidFederalOfficeHere : Bool := false
  approvedTeachingAndCertification : Bool := false
  creditAndInterestOnRevocation : Nat := 0
  civilServiceWithholdingOrDeposit : Bool := false
  employerFundDue : Nat := 0
  authorizedThriftElection : Bool := false
  permittedThriftLimitAndRequest : Nat := 0
  thriftAccountBalance : Nat := 0
  distributionThreshold : Nat := 0
  distributionOffsetHere : Nat := 0
  deriving Repr, ToJson, FromJson
def ageTest (x : JudicialService) : Proceedings.JudgeAge :=
  let timely := x.willingnessGiven.any (fun t =>
    (Procedure.months x.entered 171).stamp ≤ t.stamp && t.stamp ≤ (Procedure.months x.entered 174).stamp)
  ⟨x.ageAtDeparture,x.serviceMonths/12,x.byDisability,x.noReappointment,timely⟩
def endsOffice (x : JudicialService) :=
  if x.special then Proceedings.specialRetire (ageTest x) else Proceedings.regularRetire (ageTest x)
def payElected (x : JudicialService) :=
  x.electedWhileServing || (x.noReappointment && x.lateElection.any (fun t =>
    if x.special then x.salaryStopped.any (fun d => d.stamp ≤ t.stamp && civilDay t ≤ civilDay d + 60)
    else x.successorEntered.all (fun d => t.stamp ≤ d.stamp)))
def revokedPay (x : JudicialService) :=
  payElected x && x.revokedWithOPM.any (fun t =>
    t.stamp ≤ x.asOf.stamp && x.salaryStopped.all (fun d => t.stamp ≤ d.stamp))
def frozenSince (x : JudicialService) :=
  (x.validFreezeElection.map (fun t => {Procedure.months t 1 with day := 1})).filter
    (fun _ => Proceedings.tableEligible (ageTest x))
def salaryRate (x : JudicialService) :=
  if x.special then x.districtPayCents*9/10 else x.districtPayCents
def unfrozenRate (x : JudicialService) :=
  let rate := salaryRate x
  let years := (x.serviceMonths+x.recallFullTimeMonths+6)/12
  if x.byDisability then (if x.serviceMonths < 120 then rate/2 else rate)
  else min rate (rate*years/(if x.special then 15 else 10))
def permissibleSpecialDecision (x : JudicialService) :=
  x.special && x.chiefAppointedAssigned && x.courtDelegatesDecision && x.assignment != .other &&
    (x.assignment != .modest || max x.deficiencyDisputed x.overpayment ≤ 50000)
structure JudicialPay where
  salary : Nat
  termEnd : Option California.Date
  removable : Bool
  practiceBar : Bool
  specialMayDecide : Bool
  quorum : Bool
  mandatoryExit : Bool
  optionalExit : Bool
  retired : Bool
  elected : Bool
  accrues : Option California.Date
  freezeEffective : Option California.Date
  mayRecall : Bool
  compensatingRecall : Bool
  forfeited : Bool
  retiredRateCents : Nat
  allowedTeaching : Bool
  lumpThrift : Nat
  revocationRefund : Nat
  deriving Repr, DecidableEq, ToJson
def judicialPay (x : JudicialService) : JudicialPay :=
  let removal := !x.special && Proceedings.presidentRemoval x.term
  let closed := endsOffice x
  let departed := x.salaryStopped.any (fun d => d.stamp < x.asOf.stamp)
  let retired := (closed.1 || closed.2) && departed && !x.removed
  let elected := payElected x && !revokedPay x
  let freeze := (frozenSince x).filter (fun _ => elected)
  let fixed := freeze.any (fun d => d.stamp ≤ x.asOf.stamp)
  let called := retired && !fixed && (if x.special then !x.byDisability else elected) &&
    !x.unable && (x.recalledDaysThisYear ≤ 90 || x.consentsExtra)
  let serving := called && x.performingNow
  let defaulted := x.firstFailureRequired.any (fun d =>
    d.stamp ≤ x.asOf.stamp && x.asOf.stamp < (Procedure.months d 12).stamp)
  let forfeit := retired && elected && (x.paidFederalOfficeHere ||
    (!fixed && (defaulted || x.disqualifyingPrivatePractice)))
  let pay := if fixed then x.frozenRateCents else unfrozenRate x
  let lump := departed && (retired || !Proceedings.tableEligible (ageTest x)) &&
    x.thriftAccountBalance < x.distributionThreshold
  ⟨salaryRate x,if x.special then none else some (Procedure.months x.entered 180),removal,
   removal && x.removed,permissibleSpecialDecision x,
   x.attending ≤ x.seatsOnPanel && 2*x.attending > x.seatsOnPanel,closed.1,closed.2,retired,elected,
   if retired && elected then x.salaryStopped.map (California.Statute.plusDays 1) else none,
   freeze,called,serving,forfeit,if retired && elected && !serving && !forfeit then pay-x.distributionOffsetHere else 0,
   !x.special && retired && x.approvedTeachingAndCertification,if lump then x.thriftAccountBalance else 0,
   if revokedPay x then x.creditAndInterestOnRevocation else 0⟩
def judicialCompensation (x : JudicialService) : Option JudicialPay := do
  guard (x.entered.valid && x.asOf.valid &&
    [x.willingnessGiven,x.salaryStopped,x.lateElection,x.successorEntered,x.revokedWithOPM,
     x.validFreezeElection,x.firstFailureRequired].all (fun d => d.all California.Date.valid))
  return judicialPay x
def retiredJudge (special : Bool) : JudicialService :=
  {special, chief := false, term := ⟨2014,true,.other,false⟩,entered := ⟨2014,7,1⟩,
   ageAtDeparture := 70,serviceMonths := 126,districtPayCents := 25800000,asOf := ⟨2025,1,2⟩,
   electedWhileServing := true, salaryStopped := some ⟨2024,12,31⟩,attending := 10,
   chiefAppointedAssigned := special,assignment := .modest,courtDelegatesDecision := special}
theorem trial_service_half_year :
    (judicialPay (retiredJudge true)).retiredRateCents = 17028000 ∧
    (judicialPay {retiredJudge true with serviceMonths := 125}).retiredRateCents = 15480000 ∧
    (judicialPay (retiredJudge false)).retiredRateCents = 25800000 :=
  by decide +kernel
theorem disability_uses_actual_ten :
    unfrozenRate {retiredJudge false with byDisability := true,serviceMonths := 119} = 12900000 :=
  by decide +kernel

def judicialMembersRows (x : JudicialService) : TradeRows :=
  let v := judicialPay x
  let regular := !x.special
  let ok (b : Bool) := traceIf b "Applies"
  let day (d : Option California.Date) := dateIf d.isSome (d.getD x.asOf)
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[countIf true 19],
   [ok (regular && x.term.appointedByPresidentWithSenateOnFitness)],
   [pay regular v.salary],
   [checkIf regular "28 USC §135 and 5 USC §5505"],
   [pay regular x.allowedTravelCents],
   [day v.termEnd],
   [ok v.removable],
   [ok v.practiceBar]]

def judicialQuorumRows (x : JudicialService) : TradeRows :=
  let v := judicialPay x
  let ok (b : Bool) := traceIf b "Applies"

  [[traceIf true "Judicial notice of court seal"],
   [countIf true 2],
   [countIf (x.seatsOnPanel > 0) x.seatsOnPanel],
   [ok v.quorum]]

def regularJudicialPayRows (x : JudicialService) : TradeRows :=
  let v := judicialPay x
  let regular := !x.special
  let revoked := revokedPay x
  let table := Proceedings.tableEligible (ageTest x)
  let ok (b : Bool) := traceIf b "Applies"
  let day (d : Option California.Date) := dateIf d.isSome (d.getD x.asOf)
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  List.flatten
    [[[ok regular],
      [ok regular],
      [ok (regular && !v.compensatingRecall)],
      [countIf regular x.serviceMonths],
      [ok (regular && x.ageAtDeparture ≥ 70)],
      [ok (regular && table)],
      [ok (regular && x.noReappointment && (ageTest x).writtenWillingnessWithinSixToNineMonths && x.serviceMonths ≥ 180)],
      [ok (regular && x.byDisability)],
      [traceIf regular "5 USC §8335(a) inapplicable"],
      [ok v.mayRecall],
      [countIf v.mayRecall x.recalledDaysThisYear],
      [ok x.unable],
      [pay v.compensatingRecall v.salary],
      [pay v.retired v.retiredRateCents],
      [pay (v.retired && !x.byDisability) (unfrozenRate x)],
      [pay x.byDisability v.retiredRateCents],
      [pay (x.byDisability && x.serviceMonths ≥ 120) v.salary],
      [pay (x.byDisability && x.serviceMonths < 120) (v.salary/2)],
      [day v.accrues],
      [ok v.elected],
      [ok v.elected],
      [checkIf v.elected "Irrevocable except subsection (i)"],
      [traceIf (v.elected && !x.chief) "File with chief judge"],
      [traceIf (v.elected && x.chief) "File with OPM"],
      [traceIf (v.elected && !x.chief) "Chief transmits copy to OPM"],
      [ok v.elected],
      [day x.firstFailureRequired],
      [ok (v.forfeited && x.disqualifyingPrivatePractice)],
      [ok (v.forfeited && x.paidFederalOfficeHere)],
      [day v.freezeEffective],
      [day v.freezeEffective],
      [pay v.freezeEffective.isSome x.frozenRateCents],
      [ok table],
      [ok table]],
     List.replicate 3 [checkIf x.validFreezeElection.isSome "Election while eligible or receiving pay. Irrevocable at commencement."],
     [[day v.freezeEffective],
      [ok (!v.elected)]],
     List.replicate 3 [traceIf v.elected "No civil-service annuity or retirement withholding"],
     [[checkIf v.elected "Lump-sum credit upon OPM application"],
      [checkIf x.byDisability "Certification or involuntary retirement proceedings"],
      [checkIf x.byDisability "Certification or involuntary retirement proceedings"],
      [ok revoked],
      [day x.revokedWithOPM]],
     List.replicate 4 [traceIf revoked "Disregard pay and §7448 elections"],
     [[pay revoked v.revocationRefund],
      [ok (revoked && x.civilServiceWithholdingOrDeposit)],
      [pay revoked x.employerFundDue],
      [ok (revoked && x.civilServiceWithholdingOrDeposit)]],
     List.replicate 3 [ok x.authorizedThriftElection],
     [[pay x.authorizedThriftElection x.permittedThriftLimitAndRequest],
      [traceIf v.elected "No government thrift contribution"],
      [ok x.salaryStopped.isSome],
      [ok v.retired],
      [ok (x.salaryStopped.isSome && !v.retired)],
      [traceIf v.retired "Retirement is separation"],
      [checkIf x.authorizedThriftElection "5 USC §8351(b)(5)"],
      [pay true v.lumpThrift],
      [pay v.retired x.distributionOffsetHere],
      [ok v.allowedTeaching]]]

def specialAssignmentsRows (x : JudicialService) : TradeRows :=
  let v := judicialPay x
  let ok (b : Bool) := traceIf b "Applies"
  let kind (k : TrialAssignment) := ok (x.assignment == k)
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  List.flatten
    [[[ok (x.special && x.chiefAppointedAssigned)],
      [ok (x.special && x.chiefAppointedAssigned)],
      [kind .declaration],
      [kind .small],
      [ok (x.assignment == .modest && max x.deficiencyDisputed x.overpayment ≤ 50000)],
      [kind .collection],
      [kind .employment],
      [kind .informer],
      [kind .other],
      [ok x.chiefAppointedAssigned],
      [ok v.specialMayDecide]],
     List.replicate 3 [pay x.special v.salary],
     [[pay x.special x.allowedTravelCents]]]

def specialJudicialPayRows (x : JudicialService) : TradeRows :=
  let v := judicialPay x
  let table := Proceedings.tableEligible (ageTest x)
  let ok (b : Bool) := traceIf b "Applies"
  let day (d : Option California.Date) := dateIf d.isSome (d.getD x.asOf)
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  List.flatten
    [[[ok (x.special && table)],
      [countIf x.special x.serviceMonths],
      [ok (x.special && x.byDisability)],
      [ok v.mayRecall],
      [countIf v.mayRecall x.recalledDaysThisYear],
      [ok x.unable],
      [pay v.compensatingRecall v.salary],
      [pay (x.special && !x.byDisability) v.retiredRateCents],
      [countIf x.special ((x.serviceMonths+x.recallFullTimeMonths+6)/12)],
      [countIf x.special 15],
      [pay x.special v.salary],
      [pay x.byDisability v.retiredRateCents],
      [pay (x.byDisability && x.serviceMonths ≥ 120) v.salary],
      [pay (x.byDisability && x.serviceMonths < 120) (v.salary/2)],
      [day v.accrues],
      [countIf x.special ((x.serviceMonths+x.recallFullTimeMonths+6)/12)],
      [countIf x.special x.recallFullTimeMonths]],
     List.replicate 3 [ok v.elected],
     [[traceIf v.elected "Written filing with chief judge, who transmits to OPM"],
      [traceIf v.elected "Written filing with chief judge, who transmits to OPM"],
      [checkIf x.special "Incorporated §7447 rules. Chief judge instead of President."]]]

def judgeRetirementCalcRule (k : String) (x : JudicialService) : Option (Resolution JudicialPay) := do
  guard (["US:7443","US:7444","US:7447","US:7443A","US:7447A"].contains k)
  let r ← judicialCompensation x
  return .onlyWhen true r r

theorem judgeRetirementCalc_exact (k : String) (x : JudicialService) (r : JudicialPay) :
    resolve (judgeRetirementCalcRule k) x = some r ↔ permits (judgeRetirementCalcRule k) x r :=
  prescribed_effect _ _ _

inductive JudgeRetirementQuestion where
  | judicialMembers (facts : JudicialService)
  | judicialQuorum (facts : JudicialService)
  | regularJudicialPay (facts : JudicialService)
  | specialAssignments (facts : JudicialService)
  | specialJudicialPay (facts : JudicialService)
  deriving Repr, ToJson, FromJson

def judgeRetirementPlan : JudgeRetirementQuestion → Plan TradeEffect
  | .judicialMembers x => ⟨"US:7443",judicialMembersRows x⟩
  | .judicialQuorum x => ⟨"US:7444",judicialQuorumRows x⟩
  | .regularJudicialPay x => ⟨"US:7447",regularJudicialPayRows x⟩
  | .specialAssignments x => ⟨"US:7443A",specialAssignmentsRows x⟩
  | .specialJudicialPay x => ⟨"US:7447A",specialJudicialPayRows x⟩

abbrev judgeRetirementRule := readPlan judgeRetirementPlan
theorem judgeRetirement_cases (k : String) (x : JudgeRetirementQuestion) (v : Judgments TradeEffect) :
    resolve (judgeRetirementRule k) x = some v ↔ permits (judgeRetirementRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
