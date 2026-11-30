import TaxLaw.MarketEntries
import TaxLaw.ForeignBenefit
import TaxLaw.Expatriation
import TaxLaw.Redetermination
import TaxLaw.StatementThresholds

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
structure RealInterestAnnual where
  own : Nat
  spouseAndMinor : Nat
  passthroughCombined : Nat
  foreignPerson : Bool
  usBusiness : Bool
  virginIslands : Bool
  affected897Or1445 : Bool
  directed : Bool
  deriving Repr, ToJson, FromJson

structure StatusApplication where
  passport : Bool
  residence : Bool
  excepted : Bool
  reasonable : Bool
  failures : Nat
  deriving Repr, ToJson, FromJson

structure LossReport where
  statement : International.Statement8854
  departed : International.ExitTest
  daysHere : Nat
  received : Option Date
  deriving Repr, ToJson, FromJson

structure NativeTransfers where
  contributed : Date
  returnDeadline : Date
  cash : Nat
  property : Nat
  distributed : Nat
  deemedNative : Nat
  electing247 : Bool
  electing646 : Bool
  closed : List Date
  deriving Repr, ToJson, FromJson

def sameDayProperty (x : RealInterestAnnual) := x.own+x.spouseAndMinor+x.passthroughCombined
def directInterestReport (x : RealInterestAnnual) :=
  x.directed && x.foreignPerson && !x.usBusiness && sameDayProperty x ≥ 50000
def statusRequired (x : StatusApplication) := !x.excepted && (x.passport || x.residence)
def lossDuty (x : LossReport) :=
  {x.statement with dueForYear := x.statement.dueForYear || International.exited25 x.departed}
def quarterPublication (d : Date) :=
  California.Statute.plusDays 30 (Procedure.monthEndAfter d (2-(d.month-1)%3))

structure TrustEvent where
  usPerson : Bool := true
  foreign : Bool := true
  offshoreDeemed : Bool := false
  responsible : Bool := false
  created : Bool := false
  assets : Nat := 0
  consideration : Nat := 0
  atDeath : Bool := false
  grossEstateIncludes : Bool := false
  ownerDuringYear : Bool := false
  exception402 : Bool := false
  exempt501 : Bool := false
  suspended : Bool := false
  trustAgent : Bool := false
  distributions : Nat := 0
  adequateRecords : Bool := true
  approvedElection : Bool := false
  yearsExisting : Nat := 0
  livesWorksAbroad : Bool := false
  extensionUS : Bool := false
  extensionTrust : Option Date := none
  substitute : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def crossTrust (x : TrustEvent) :=
  x.usPerson && (x.foreign || x.offshoreDeemed) && !x.suspended
def trustNotice (x : TrustEvent) :=
  crossTrust x && !x.exception402 && !x.exempt501 &&
    (x.created || x.assets > x.consideration || (x.atDeath && (x.grossEstateIncludes || x.ownerDuringYear)))
def trustAccumulation (x : TrustEvent) :=
  crossTrust x && x.distributions > 0 && !x.adequateRecords && !x.approvedElection
structure TrustForms where
  form3520 : Option Date
  form3520A : Option Date
  reportableEvent : Bool
  discretionary : Bool
  accumulation : Nat
  years668Halves : Nat
  deriving Repr,DecidableEq,ToJson
def annualTrustForms (x : TrustEvent) : TrustForms :=
  let event := trustNotice x && x.responsible
  let owner := crossTrust x && x.ownerDuringYear
  let distribution := crossTrust x && x.distributions > 0
  let month := if x.extensionUS then 10 else if x.livesWorksAbroad then 6 else 4
  let regular : Date := ⟨2026,month,15⟩
  let a : Date := if x.substitute then regular else x.extensionTrust.getD ⟨2026,3,15⟩
  let accum := trustAccumulation x
  ⟨if event || owner || distribution then Returns.following regular x.closed else none,
    if owner then Returns.following a x.closed else none,trustNotice x,owner && !x.trustAgent,
    if accum then x.distributions else 0,if accum then x.yearsExisting else 0⟩
def distributedAbroad : TrustEvent :=
  {distributions := 3100, adequateRecords := false,yearsExisting := 11}
def residentLoss : LossReport :=
  ⟨⟨false,false,false⟩,International.citizenLoss true false,61,some ⟨2025,9,1⟩⟩
inductive FamilyDisclosure where
  | estateAsset (need : Bool) (value : Nat) (fileWithVirginIslands : Option Bool)
  | applicant (need : Bool) (penalty : Nat)
  | gifts (result : Option ReturnsData.Findings)
  | loss (due : Bool) (fine : Nat) (publishBy : Option Date)
  | native (trustReturn : Option Date) (statement : Nat) (contributions : Option Date)
  | trust (forms : TrustForms)
  deriving Repr,DecidableEq,ToJson
def affectedTrustValue (x : TrustEvent) : FamilyDisclosure :=
  .trust (annualTrustForms x)

def directPropertyInvestmentValue (x : RealInterestAnnual) : FamilyDisclosure :=
  .estateAsset (directInterestReport x) (sameDayProperty x) (if x.affected897Or1445 then some x.virginIslands else none)

def passportNoticeDueValue (x : StatusApplication) : FamilyDisclosure :=
  .applicant (statusRequired x) (if statusRequired x && !x.reasonable then 500*x.failures else 0)

def largeOverseasGiftValue (x : ReturnsData.Imports) : FamilyDisclosure :=
  .gifts (ReturnsData.externalGifts x).toOption

def exitingPersonValue (x : LossReport) : FamilyDisclosure :=
  .loss (lossDuty x).dueForYear (International.failure8854 (lossDuty x)) (x.received.map quarterPublication)

def settlementCorporationValue (x : NativeTransfers) : FamilyDisclosure :=
  .native (if x.electing646 then some x.returnDeadline else none)
    (if x.electing646 then x.deemedNative else 0)
    (if x.electing247 then annualStatements x.contributed.year x.closed else none)

theorem substitute_due_matches :
    (annualTrustForms {ownerDuringYear := true,substitute := true}).form3520A = some ⟨2026,4,15⟩ ∧
    (annualTrustForms {ownerDuringYear := true}).form3520A = some ⟨2026,3,16⟩ := by decide +kernel
theorem five_years_half :
    (annualTrustForms distributedAbroad).years668Halves = 11 ∧
    (annualTrustForms {distributedAbroad with adequateRecords := true}).accumulation = 0 := by decide +kernel
def affectedTrustRows (x : TrustEvent) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let s := annualTrustForms x
  let notice := s.reportableEvent

  List.flatten
    [[[day (if notice && x.responsible then s.form3520 else none)],
      [ok notice],
      [val notice x.assets]],
     List.replicate 3 [ok notice],
     [[ok x.created],
      [ok (x.assets > x.consideration)],
      [ok x.atDeath],
      [ok (x.atDeath && x.ownerDuringYear)],
      [ok (x.atDeath && x.grossEstateIncludes)],
      [ok (x.assets > 0 && x.assets ≤ x.consideration)],
      [ok (x.exception402 || x.exempt501)],
      [ok x.exception402],
      [ok x.exempt501],
      [ok x.responsible],
      [ok (x.responsible && x.created)],
      [ok (x.responsible && x.assets > x.consideration && !x.atDeath)],
      [ok (x.responsible && x.atDeath)]],
     List.replicate 3 [day s.form3520A],
     [[ok s.discretionary],
      [ok s.discretionary]],
     List.replicate 4 [ok x.trustAgent],
     List.replicate 4 [val (crossTrust x && x.distributions > 0) x.distributions],
     [[val (trustAccumulation x) s.accumulation],
      [ratioIf (trustAccumulation x) s.years668Halves 2],
      [ok (crossTrust x)],
      [ok x.offshoreDeemed],
      [day s.form3520],
      [ok x.suspended],
      [traceIf (crossTrust x) "§6034A(c)"]]]

def directPropertyInvestmentRows (x : RealInterestAnnual) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [List.replicate 5 [ok (directInterestReport x)],
     [[ok (!x.usBusiness)]],
     List.replicate 3 [val true (sameDayProperty x)],
     [[ok x.foreignPerson],
      [val true (sameDayProperty x)],
      [val true x.passthroughCombined],
      [val true x.spouseAndMinor],
      [ok (directInterestReport x)],
      [ok x.affected897Or1445],
      [ok (x.affected897Or1445 && !x.virginIslands)],
      [ok (x.affected897Or1445 && x.virginIslands)]]]

def passportNoticeDueRows (x : StatusApplication) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [[[ok (statusRequired x)],
      [ok x.passport],
      [ok x.residence]],
     List.replicate 3 [ok (statusRequired x)],
     [[ok x.passport],
      [countIf x.residence 3],
      [ok (statusRequired x)],
      [val (statusRequired x && !x.reasonable) (500*x.failures)]],
     List.replicate 4 [ok (statusRequired x)],
     [[ok x.excepted]]]

def largeOverseasGiftRows (x : ReturnsData.Imports) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let f := ReturnsData.foreignValue x

  [[ok f.partIVFromUnit],
   [val true f.grossGiftsInUnit],
   [ok f.secretaryDeterminesConsequencesForFailure],
   [ok f.secretaryDeterminesConsequencesForFailure],
   [pay f.partIVFromUnit f.potentialAdditionOnDemandCents],
   [ok x.reasonableCauseWithoutWillfulNeglect],
   [val true f.thresholdDollars],
   [countIf f.partIVFromUnit f.entriesOfUnit]]

def exitingPersonRows (x : LossReport) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let need := (lossDuty x).dueForYear

  List.flatten
    [List.replicate 7 [ok need],
     [[countIf need x.daysHere]],
     List.replicate 3 [ok need],
     [[ok (need && !x.statement.timelyAccurateComplete)],
      [val need (International.failure8854 (lossDuty x))]],
     List.replicate 6 [day x.received],
     [[day (x.received.map quarterPublication)]]]

def settlementCorporationRows (x : NativeTransfers) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  List.flatten
    [List.replicate 3 [dateIf x.electing646 x.returnDeadline],
     [[val x.electing646 x.distributed],
      [val x.electing646 x.distributed],
      [val x.electing646 x.deemedNative],
      [dateIf x.electing646 x.returnDeadline],
      [val x.electing646 x.deemedNative],
      [day (if x.electing247 then annualStatements x.contributed.year x.closed else none)],
      [val x.electing247 (x.cash+x.property)],
      [val x.electing247 (x.cash+x.property)],
      [val x.electing247 x.cash],
      [val x.electing247 x.property],
      [dateIf x.electing247 x.contributed],
      [val x.electing247 (x.cash+x.property)]]]

inductive FamilyDisclosuresQuestion where
  | affectedTrust (facts : TrustEvent)
  | directPropertyInvestment (facts : RealInterestAnnual)
  | passportNoticeDue (facts : StatusApplication)
  | largeOverseasGift (facts : ReturnsData.Imports)
  | exitingPerson (facts : LossReport)
  | settlementCorporation (facts : NativeTransfers)
  deriving Repr, ToJson, FromJson

def familyDisclosuresPlan : FamilyDisclosuresQuestion → Plan TradeEffect
  | .affectedTrust x => ⟨"US:6048",affectedTrustRows x⟩
  | .directPropertyInvestment x => ⟨"US:6039C",directPropertyInvestmentRows x⟩
  | .passportNoticeDue x => ⟨"US:6039E",passportNoticeDueRows x⟩
  | .largeOverseasGift x => ⟨"US:6039F",largeOverseasGiftRows x⟩
  | .exitingPerson x => ⟨"US:6039G",exitingPersonRows x⟩
  | .settlementCorporation x => ⟨"US:6039H",settlementCorporationRows x⟩

abbrev familyDisclosuresRule := readPlan familyDisclosuresPlan
theorem familyDisclosures_cases (k : String) (x : FamilyDisclosuresQuestion) (v : Judgments TradeEffect) :
    resolve (familyDisclosuresRule k) x = some v ↔ permits (familyDisclosuresRule k) x v :=
  prescribed_effect _ _ _

def familyDisclosuresAnswer (x : FamilyDisclosuresQuestion) :=
  some (match x with
    | .affectedTrust q => affectedTrustValue q
    | .directPropertyInvestment q => directPropertyInvestmentValue q
    | .passportNoticeDue q => passportNoticeDueValue q
    | .largeOverseasGift q => largeOverseasGiftValue q
    | .exitingPerson q => exitingPersonValue q
    | .settlementCorporation q => settlementCorporationValue q)

def familyDisclosuresCalcRule (k : String) (x : FamilyDisclosuresQuestion) : Option (Resolution FamilyDisclosure) := do
  let ok : Bool := match x with
    | .affectedTrust _ => k == "US:6048"
    | .directPropertyInvestment _ => k == "US:6039C"
    | .passportNoticeDue _ => k == "US:6039E"
    | .largeOverseasGift _ => k == "US:6039F"
    | .exitingPerson _ => k == "US:6039G"
    | .settlementCorporation _ => k == "US:6039H"
  guard ok
  let r ← familyDisclosuresAnswer x
  return .onlyWhen true r r

theorem familyDisclosuresCalc_exact (k : String) (x : FamilyDisclosuresQuestion) (r : FamilyDisclosure) :
    resolve (familyDisclosuresCalcRule k) x = some r ↔ permits (familyDisclosuresCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
