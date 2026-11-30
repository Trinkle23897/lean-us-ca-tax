import TaxLaw.MarketEntries
import TaxLaw.DatedPayments

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive RecoveryBenefits where
  | none | ssn | ssi | ssiChild | ssiWork | state | railOwn | railSpouse | railSurvivor | railDisabled | veteran | veteranSurvivor | pension | childVeteran
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RecoveryPayChannel where
  | other | authorized | taxpayerTreasury | treasuryAccount | oldCard
  deriving Repr, DecidableEq, ToJson, FromJson

structure RecoveryPerson where
  timelySsn : Bool
  validForWork : Bool
  adoptedAndAtin : Bool := false
  qualifyingChild24 : Bool := false
  aliveOpening : Bool := true
  military : Bool := false
  deriving Repr, FromJson, ToJson

structure RecoveryClaim where
  firstYear : Nat
  filer : RecoveryPerson
  spouse : Option RecoveryPerson
  head : Bool
  surviving : Bool
  dependents : List RecoveryPerson
  agi : Int
  nonresident : Bool := false
  dependentOther : Bool := false
  estateOrTrust : Bool := false
  advance : Bool := false
  sourceReturn : Option Nat := none
  additionalAfter2020 : Bool := false
  processed2020 : Option California.Date := none
  generalDeadline2020 : California.Date := ⟨2021,5,17⟩
  paid : Nat := 0
  splitPriorJoint : Bool := false
  payment : Option California.Date := none
  earlierPossessionEnd : Option California.Date := none
  benefits : RecoveryBenefits := .none
  excludedFromBenefitList : Bool := false
  statusRedeterminedAfterCutoff : Bool := false
  representative : Bool := false
  usedForPayee : Bool := true
  staleAuthorization : Bool := false
  channel : RecoveryPayChannel := .other
  omittedId : Bool := false
  deriving Repr, FromJson, ToJson

structure RecoveryAward where
  payable : Bool
  adults : Nat
  children : Nat
  floorIncome : Nat
  phaseRange : Nat
  beforeAdvanceNumerator : Nat
  priorTwice : Nat
  remainingNumerator : Nat
  denominator : Nat
  military : Bool
  deadline : California.Date
  laterTest : California.Date
  noticeWithin : Option California.Date
  deriving Repr, DecidableEq, ToJson

def benefitsProgram : RecoveryBenefits → Nat
  | .none => 0
  | .ssn => 1
  | .ssi | .ssiChild | .ssiWork | .state => 2
  | .railOwn | .railSpouse | .railSurvivor | .railDisabled => 3
  | _ => 4

def recoveryAdults (x : RecoveryClaim) := [x.filer] ++ x.spouse.toList

def knownId (arp : Bool) (p : RecoveryPerson) := p.timelySsn && (arp || p.validForWork)

def deathMilitaryOverride (x : RecoveryClaim) :=
  let a := recoveryAdults x
  x.advance && x.spouse.isSome && a.any RecoveryPerson.aliveOpening &&
    a.any (fun p => !p.aliveOpening && p.military && p.timelySsn)

def paymentAllowed (x : RecoveryClaim) (k : SpecialExcise.Rebate)
    (deadline secondLook : California.Date) :=
  let register := if x.excludedFromBenefitList then 0 else benefitsProgram x.benefits
  let history := match k with
    | .pandemicFirst => x.sourceReturn == some 2019 || x.sourceReturn == some 2018 ||
        (x.sourceReturn.isNone && (register == 1 || register == 3))
    | .pandemicSecond => x.sourceReturn == some 2019 || (x.sourceReturn.isNone && register > 0)
    | .arp =>
      let processed := x.processed2020.any (fun d => d.valid && x.payment.any (fun t => d.stamp ≤ t.stamp))
      (if processed then x.sourceReturn == some 2020 else x.sourceReturn == some 2019 || x.sourceReturn.isNone) &&
        (!x.additionalAfter2020 || (processed && x.processed2020.any (fun d => d.stamp < secondLook.stamp))) &&
        x.channel != .oldCard
  let earliest : California.Date := match k with
    | .pandemicFirst => ⟨2020,3,27⟩
    | .pandemicSecond => ⟨2020,12,27⟩
    | .arp => ⟨2021,3,11⟩
  history && deadline.valid && x.payment.any (fun d =>
    d.valid && earliest.stamp ≤ d.stamp && d.stamp ≤ deadline.stamp)

def recoverFamily (x : RecoveryClaim) (k : SpecialExcise.Rebate) : RecoveryAward :=
  let first := k == .pandemicFirst
  let arp := k == .arp
  let deadline : California.Date :=
    if first then ⟨2020,12,31⟩ else if arp then ⟨2021,12,31⟩
    else match x.earlierPossessionEnd with
         | none => ⟨2021,1,15⟩
         | some d => if d.stamp ≤ 20210930 then d else ⟨2021,9,30⟩
  let ninety := California.Statute.plusDays 90 x.generalDeadline2020
  let cap : California.Date := ⟨2021,9,1⟩
  let laterTest := if ninety.stamp < cap.stamp then ninety else cap
  let a := recoveryAdults x
  let valid (p : RecoveryPerson) := knownId arp p && p.aliveOpening
  let ids := (a.filter valid).length
  let specialDeath := arp && deathMilitaryOverride x
  let military := x.spouse.isSome && a.any RecoveryPerson.military && ids > 0 &&
    (!(arp && x.advance) || a.all RecoveryPerson.aliveOpening)
  let adults := if specialDeath then 1 else if military then 2 else ids
  let children :=
    if (arp || adults > 0) && a.any RecoveryPerson.aliveOpening then
      (x.dependents.filter (fun d => (arp || d.qualifyingChild24) &&
        (knownId arp d || d.adoptedAndAtin) && (!x.advance || d.aliveOpening))).length
    else 0
  let eligible := !(x.nonresident || x.dependentOther || x.estateOrTrust) &&
    (!x.advance || (paymentAllowed x k deadline laterTest &&
      (!first || ids == a.length || military)))
  let group : SpecialExcise.PaymentClass :=
    if x.spouse.isSome || x.surviving then .jointOrSurviving else if x.head then .head else .other
  let scale := SpecialExcise.fraction4 group
  let facts : SpecialExcise.Original := ⟨x.firstYear,group,adults,children,x.agi,0,eligible⟩
  let usable := SpecialExcise.forRebate k facts
  let gross := if usable then SpecialExcise.residual k facts else (0,1)
  let prior := if x.splitPriorJoint && !x.advance then x.paid else 2*x.paid
  let notice := if first && usable && x.advance then x.payment.map (California.Statute.plusDays 15) else none
  ⟨usable,adults,children,37500*scale,if arp then 2500*scale else 0,
   gross.1*2,prior,gross.1*2-prior*gross.2,2*gross.2,military,deadline,laterTest,notice⟩

def recoveryExample (y : Nat) : RecoveryClaim :=
  let person : RecoveryPerson := { timelySsn := true, validForWork := true }
  { firstYear := y, filer := person, spouse := some { person with timelySsn := false },
    head := false, surviving := false, dependents := [{ person with qualifyingChild24 := true }], agi := 150000 }

theorem recovery_joint_one_id :
    (recoverFamily (recoveryExample 2020) .pandemicFirst).remainingNumerator = 1700*40 := by decide +kernel

theorem arrears_never_create_recovery_in_2025 (k : SpecialExcise.Rebate) :
    (recoverFamily (recoveryExample 2025) k).remainingNumerator = 0 := by cases k <;> decide +kernel

theorem arp_only_dependent_has_id :
    let x := recoveryExample 2021
    (recoverFamily { x with filer := { x.filer with timelySsn := false } } .arp).remainingNumerator =
      1400*20000 := by decide +kernel

def firstStimulusValue (x : RecoveryClaim) : RecoveryAward :=
  recoverFamily x .pandemicFirst

def secondStimulusValue (x : RecoveryClaim) : RecoveryAward :=
  recoverFamily x .pandemicSecond

def thirdStimulusValue (x : RecoveryClaim) : RecoveryAward :=
  recoverFamily x .arp


def firstStimulusRows (x : RecoveryClaim) : TradeRows :=
  let v := firstStimulusValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let okYear := v.payable
  let residual (b : Bool) := ratioIf (okYear && b) v.remainingNumerator v.denominator
  let gross (b : Bool) := ratioIf (okYear && b) v.beforeAdvanceNumerator v.denominator
  let cut := x.agi.toNat > v.floorIncome
  let joint := x.spouse.isSome
  let upper := joint || x.surviving
  let info := x.advance && x.sourceReturn.isNone
  let program := benefitsProgram x.benefits
  let proxy := x.advance && x.representative
  let atin := x.dependents.any RecoveryPerson.adoptedAndAtin

  List.flatten
    [[[residual (!x.advance)],
      [val okYear (1200*v.adults)],
      [val okYear (500*v.children)],
      [residual (!x.advance)],
      [gross cut],
      [val upper v.floorIncome],
      [val (!upper && x.head) v.floorIncome],
      [val (!upper && !x.head) v.floorIncome],
      [ok okYear],
      [ok x.nonresident],
      [ok x.dependentOther],
      [ok x.estateOrTrust],
      [ratioIf (okYear && !x.advance) v.priorTwice 2, residual (!x.advance)],
      [ratioIf x.splitPriorJoint v.priorTwice 2],
      [residual x.advance],
      [residual x.advance],
      [dateIf x.advance v.deadline],
      [ok (x.advance && x.channel == .authorized && !x.staleAuthorization)],
      [traceIf x.advance "Treasury procedure, no interest"],
      [traceIf x.advance "Treasury procedure, no interest"],
      [ok (x.advance && x.sourceReturn != some 2019)],
      [ok (x.advance && x.sourceReturn == some 2018)],
      [ok info],
      [ok (info && program == 1)],
      [ok (info && program == 3)]],
     List.replicate 3 [checkIf (proxy && !x.usedForPayee) "Restore funds to beneficiary"],
     [[ok (proxy && program == 1)],
      [ok (proxy && program == 3)],
      [ok (proxy && program == 4)],
      [day v.noticeWithin],
      [gross (!x.advance)],
      [val (!joint && v.adults == 0) 0],
      [val joint (1200*v.adults)],
      [val (joint && v.adults == 1) 1200],
      [val (joint && v.adults == 0) 0]],
     List.replicate 3 [countIf (v.adults > 0) v.children],
     [[residual x.advance],
      [ok (x.advance && knownId false x.filer)],
      [ok (x.advance && joint && (v.military || x.spouse.any (knownId false)))],
      [countIf x.advance v.children],
      [ok (knownId false x.filer)],
      [ok atin],
      [ok v.military],
      [checkIf x.omittedId "Math error"],
      [traceIf okYear "Avoid duplicate advance"]]]

def secondStimulusRows (x : RecoveryClaim) : TradeRows :=
  let v := secondStimulusValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let okYear := v.payable
  let residual (b : Bool) := ratioIf (okYear && b) v.remainingNumerator v.denominator
  let gross (b : Bool) := ratioIf (okYear && b) v.beforeAdvanceNumerator v.denominator
  let cut := x.agi.toNat > v.floorIncome
  let joint := x.spouse.isSome
  let upper := joint || x.surviving
  let info := x.advance && x.sourceReturn.isNone
  let program := benefitsProgram x.benefits
  let benefit := info && program > 0 && !x.excludedFromBenefitList
  let category (k : RecoveryBenefits) := ok (benefit && x.benefits == k)
  let proxy := x.advance && x.representative
  let atin := x.dependents.any RecoveryPerson.adoptedAndAtin
  let death := x.advance && !(recoveryAdults x).all RecoveryPerson.aliveOpening
  let deadAll := death && !(recoveryAdults x).any RecoveryPerson.aliveOpening

  List.flatten
    [[[residual (!x.advance)],
      [val okYear (600*v.adults)],
      [val okYear (600*v.children)],
      [residual (!x.advance)],
      [gross cut],
      [val upper v.floorIncome],
      [val (!upper && x.head) v.floorIncome],
      [val (!upper && !x.head) v.floorIncome],
      [ok okYear],
      [ok x.nonresident],
      [ok x.dependentOther],
      [ok x.estateOrTrust],
      [ratioIf (okYear && !x.advance) v.priorTwice 2, residual (!x.advance)],
      [ratioIf x.splitPriorJoint v.priorTwice 2],
      [residual x.advance],
      [residual x.advance],
      [countIf death v.adults]],
     List.replicate 3 [val deadAll 0],
     [[dateIf x.advance v.deadline],
      [dateIf x.advance v.deadline]],
     List.replicate 3 [dateIf (x.advance && x.earlierPossessionEnd.isSome) v.deadline],
     [[ok (x.advance && x.channel != .other)],
      [ok (x.advance && x.channel == .authorized && !x.staleAuthorization)],
      [ok (x.advance && x.channel == .taxpayerTreasury)],
      [ok (x.advance && x.channel == .treasuryAccount)],
      [traceIf x.advance "Treasury procedure, no interest"],
      [traceIf x.advance "Treasury procedure, no interest"],
      [ok benefit],
      [ok (benefit && program == 1)],
      [ok (benefit && program == 3)],
      [ok (benefit && program == 4)],
      [ok benefit],
      [ok (benefit && program == 1)],
      [ok (benefit && program == 2)],
      [ok (benefit && program == 3)],
      [ok (benefit && program == 4)],
      [ok (benefit && program == 1)],
      [ok (program == 1 && x.excludedFromBenefitList)],
      [ok (benefit && program == 2)],
      [category .ssiChild],
      [category .ssiWork],
      [category .state],
      [ok (program == 2 && x.excludedFromBenefitList)],
      [ok (benefit && program == 3)],
      [category .railOwn],
      [category .railSpouse],
      [category .railSurvivor],
      [category .railDisabled],
      [ok (benefit && program == 4)],
      [category .veteran],
      [category .veteranSurvivor],
      [category .pension],
      [category .childVeteran],
      [ok (benefit && program == 4)],
      [ok (program == 4 && x.excludedFromBenefitList)],
      [ok (x.statusRedeterminedAfterCutoff && benefit)],
      [checkIf (proxy && !x.usedForPayee) "Restore funds to beneficiary"],
      [ok (proxy && (program == 1 || program == 2))],
      [ok (proxy && program == 3)],
      [ok (proxy && program == 4)],
      [residual (!benefit)],
      [traceIf (okYear && x.advance) "Mail payment notice"],
      [val (!joint && v.adults == 0) 0],
      [val joint (600*v.adults)],
      [val (joint && v.adults == 1) 600],
      [val (joint && v.adults == 0) 0]],
     List.replicate 3 [countIf (v.adults > 0) v.children],
     [[ok (knownId false x.filer)],
      [ok atin],
      [ok v.military],
      [ok benefit],
      [checkIf x.omittedId "Math error"],
      [traceIf okYear "Avoid duplicate advance"]]]

def thirdStimulusRows (x : RecoveryClaim) : TradeRows :=
  let v := thirdStimulusValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let okYear := v.payable
  let residual (b : Bool) := ratioIf (okYear && b) v.remainingNumerator v.denominator
  let gross (b : Bool) := ratioIf (okYear && b) v.beforeAdvanceNumerator v.denominator
  let cut := x.agi.toNat > v.floorIncome
  let joint := x.spouse.isSome
  let upper := joint || x.surviving
  let info := x.advance && x.sourceReturn.isNone
  let atin := x.dependents.any RecoveryPerson.adoptedAndAtin
  let death := x.advance && !(recoveryAdults x).all RecoveryPerson.aliveOpening
  let deadAll := death && !(recoveryAdults x).any RecoveryPerson.aliveOpening

  List.flatten
    [[[residual (!x.advance)],
      [gross okYear],
      [val okYear (1400*v.adults)],
      [val okYear (1400*v.children)],
      [ok okYear],
      [ok x.nonresident],
      [ok x.dependentOther],
      [ok x.estateOrTrust],
      [gross cut],
      [val cut (x.agi.toNat-v.floorIncome)],
      [val cut (x.agi.toNat-v.floorIncome)],
      [val (!upper && !x.head) v.floorIncome],
      [val (!upper && !x.head) v.phaseRange],
      [val upper v.floorIncome, val upper v.phaseRange],
      [val (!upper && x.head) v.floorIncome, val (!upper && x.head) v.phaseRange],
      [countIf okYear x.dependents.length],
      [val (!joint && v.adults == 0) 0],
      [val joint (1400*v.adults)],
      [val (joint && v.adults == 1) 1400],
      [val (joint && v.adults == 0) 0],
      [countIf okYear v.children],
      [ok (knownId true x.filer)],
      [ok atin],
      [ok v.military],
      [ok info],
      [checkIf x.omittedId "Math error"],
      [residual (!x.advance)],
      [residual (!x.advance)],
      [ratioIf x.splitPriorJoint v.priorTwice 2],
      [residual x.advance],
      [residual x.advance],
      [countIf death v.adults],
      [countIf death v.adults],
      [countIf (deathMilitaryOverride x) 1],
      [val deadAll 0],
      [dateIf x.advance v.deadline],
      [traceIf x.advance "No interest"],
      [ok (x.advance && x.sourceReturn == some 2020)],
      [residual x.additionalAfter2020],
      [gross x.additionalAfter2020],
      [val x.additionalAfter2020 x.paid]],
     List.replicate 3 [dateIf x.additionalAfter2020 v.laterTest],
     [[dateIf x.additionalAfter2020 x.generalDeadline2020],
      [ok info],
      [day x.processed2020],
      [checkIf (x.advance && x.channel == .oldCard) "Change payment channel"]],
     List.replicate 4 [traceIf okYear "Treasury guidance, duplicate controls and outreach"]]

inductive RecoveryFamilyQuestion where
  | firstStimulus (facts : RecoveryClaim)
  | secondStimulus (facts : RecoveryClaim)
  | thirdStimulus (facts : RecoveryClaim)
  deriving Repr, ToJson, FromJson

def recoveryFamilyPlan : RecoveryFamilyQuestion → Plan TradeEffect
  | .firstStimulus x => ⟨"US:6428",firstStimulusRows x⟩
  | .secondStimulus x => ⟨"US:6428A",secondStimulusRows x⟩
  | .thirdStimulus x => ⟨"US:6428B",thirdStimulusRows x⟩

abbrev recoveryFamilyRule := readPlan recoveryFamilyPlan
theorem recoveryFamily_cases (k : String) (x : RecoveryFamilyQuestion) (v : Judgments TradeEffect) :
    resolve (recoveryFamilyRule k) x = some v ↔ permits (recoveryFamilyRule k) x v :=
  prescribed_effect _ _ _

def recoveryFamilyAnswer (x : RecoveryFamilyQuestion) :=
  some (match x with
    | .firstStimulus q => firstStimulusValue q
    | .secondStimulus q => secondStimulusValue q
    | .thirdStimulus q => thirdStimulusValue q)

def recoveryFamilyCalcRule (k : String) (x : RecoveryFamilyQuestion) : Option (Resolution RecoveryAward) := do
  let ok : Bool := match x with
    | .firstStimulus _ => k == "US:6428"
    | .secondStimulus _ => k == "US:6428A"
    | .thirdStimulus _ => k == "US:6428B"
  guard ok
  let r ← recoveryFamilyAnswer x
  return .onlyWhen true r r

theorem recoveryFamilyCalc_exact (k : String) (x : RecoveryFamilyQuestion) (r : RecoveryAward) :
    resolve (recoveryFamilyCalcRule k) x = some r ↔ permits (recoveryFamilyCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
