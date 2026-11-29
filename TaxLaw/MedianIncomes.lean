import TaxLaw.DutyProperty
import TaxLaw.AffordableCredit
namespace TaxLaw.WelfareLand
open SourceReading Procedure Merchants Lean
/-- A continuation test after the income increase. Each applicable
    published limit, household size, event and met rent cap is a finding.
    The CA adjusted AMI caps are not multiples of the federal election. -/
inductive FederalTest where
 | setAside (section42IncomeLimit : Nat)
 | average (area60Limit imputedLimit : Nat)
 deriving ToJson,FromJson,Repr
structure NewResident where
  sameBuilding : Bool
  comparableOrSmallerResidentialRental : Bool
  lowIncomeUnit : Bool
  exceedsNewHouseholdApplicableLimit : Bool
  exceedsAdjusted40Pct : Bool
  deriving ToJson,FromJson,Repr
/-- In averaging projects the ordinary comparison uses the applicable
    imputed limitation for the new unit per clause (v). Exceeding the
    lesser of two thresholds means exceeding at least one of them. -/
def disqualifies (deep : Bool) (test : FederalTest) (p : NewResident) :=
 let averaging := match test with | .setAside _ => false | .average .. => true
 p.sameBuilding &&
  if deep then p.lowIncomeUnit && (p.exceedsAdjusted40Pct ||
           (averaging && p.exceedsNewHouseholdApplicableLimit))
  else p.comparableOrSmallerResidentialRental && p.exceedsNewHouseholdApplicableLimit
structure UnitHistory where
  test : FederalTest
  project142d4b : Bool
  initiallyWithinFederalLimit : Bool
  remainedFederallyRentRestricted : Bool
  newResidentsWhileAboveLimit : Option (List NewResident)
  annualIncomeNow : Nat
  receivesFederalCredit : Bool
  caPublicAgreementNonCredit : Bool
  qualifyingCommunityTrustLease : Bool
  initiallyLowerIncomeAtRequiredLien : Bool
  remainedStateRentRestricted : Bool
  published100PctAMI : Nat
  published140PctAMI : Nat
  deriving Repr,ToJson,FromJson
def UnitHistory.specifiedNewResidentDisqualifyingEvent (q : UnitHistory) :=
 q.newResidentsWhileAboveLimit.map (fun es => es.any (disqualifies q.project142d4b q.test))
theorem another_building (t : FederalTest) (b : Bool) (r : NewResident)
 (outside : r.sameBuilding=false) : disqualifies b t r = false := by simp [disqualifies,outside]
def federalBase (q : UnitHistory) := match q.test with
 | .setAside n => n
 | .average sixty imputed => max sixty imputed
def trigger100 (q : UnitHistory) :=
 federalBase q * (if q.project142d4b then 170 else 140)
def federalContinue (q : UnitHistory) : Option Bool :=
 if !(q.initiallyWithinFederalLimit && q.remainedFederallyRentRestricted) then some false
 else if q.annualIncomeNow*100 ≤ trigger100 q then some true
 else q.specifiedNewResidentDisqualifyingEvent.map Bool.not
theorem equal_limit_preserved (q : UnitHistory)
 (initial : q.initiallyWithinFederalLimit) (rent : q.remainedFederallyRentRestricted)
 (atLimit : q.annualIncomeNow*100=trigger100 q) : federalContinue q = some true := by
 simp [federalContinue,initial,rent,atLimit]
theorem increase_alone (q : UnitHistory)
 (initial : q.initiallyWithinFederalLimit) (rent : q.remainedFederallyRentRestricted)
 (noEvent : q.specifiedNewResidentDisqualifyingEvent=some false) :
 federalContinue q = some true := by simp [federalContinue,initial,rent,noEvent]
def creditWindow (successor : Bool) (start : Nat) :=
 2018≤start && start≤(if successor then 2028 else 2027)
/-- Just the continuing-occupancy clauses. Separate §214(g)(3) and
    full county eligibility are independently tested or established. -/
def stateContinue (successor : Bool) (start : Nat) (q : UnitHistory) :=
 let c := q.receivesFederalCredit && creditWindow successor start
 let t := q.qualifyingCommunityTrustLease && 2022≤start && start≤2027
 let a := !q.receivesFederalCredit && q.caPublicAgreementNonCredit && 2024≤start && start≤2028
 q.initiallyLowerIncomeAtRequiredLien && q.remainedStateRentRestricted &&
  (((c || t) && q.annualIncomeNow≤q.published140PctAMI) ||
    (a && q.annualIncomeNow≤q.published100PctAMI))
theorem common_2025 (q : UnitHistory) : stateContinue true 2025 q = stateContinue false 2025 q := rfl
theorem later_text : creditWindow true 2028 = true ∧ creditWindow false 2028 = false := by decide
structure Building where
  tenant : UnitHistory
  otherFederalQualifying : Nat
  otherStateQualifying : Nat
  equalSizeUnits : Nat
  residentialValue : Nat
  nonexemptOtherValue : Nat
  federalEligibleBasis : Nat
  rateBP : Nat
  annualFederalLimit : Nat
  ordinaryFortySixtySingleBuildingWithAllOtherBasesAndStatusVerified : Bool
  deriving ToJson,FromJson,Repr
structure Shares where
  incomeTriggerTimes100 : Nat
  onFederalCredit : Bool
  onStateExemption : Bool
  federalRegularYearBeforeRecapture : Nat
  localExemptionDollars : Nat
  basicTaxCents : Nat
  deriving DecidableEq,Repr,ToJson
def increase (p : Building) : Except String Shares := do
 let q := p.tenant
 let some fed := federalContinue q | throw "Review subsequent new occupants of smaller or comparable units."
 let state := stateContinue false 2025 q
 let f := p.otherFederalQualifying + (if fed then 1 else 0)
 let g := p.otherStateQualifying + (if state then 1 else 0)
 let n := p.equalSizeUnits
 let space := Incentives.Occupancy.mk n f n f
 let regular := Incentives.Occupied.mk .fortySixty [] space p.federalEligibleBasis p.rateBP p.annualFederalLimit
 let ordinary := match q.test with | .setAside _ => true | .average .. => false
 if !p.ordinaryFortySixtySingleBuildingWithAllOtherBasesAndStatusVerified ||
    q.project142d4b || !ordinary || !q.receivesFederalCredit || q.published140PctAMI < q.published100PctAMI ||
    !Incentives.cohort space .fortySixty || n≤p.otherFederalQualifying || n≤p.otherStateQualifying ||
    p.rateBP>10000 || federalBase q==0 || q.published100PctAMI==0 || p.residentialValue*g%n != 0 then
    throw "Confirm ordinary single election, continued project eligibility, allocation, disposition of other units and integral prorated value."
 let exempt := p.residentialValue*g/n
 return ⟨trigger100 q,fed,state,Incentives.annualFederal 2 regular,exempt,
    p.residentialValue-exempt+p.nonexemptOtherValue⟩
def tenants (income : Nat) (otherResident : Bool) : Building :=
 let q : UnitHistory := ⟨.setAside 60000,false,true,true,some [⟨true,true,false,otherResident,true⟩],income,true,false,false,
    true,true,100000,140000⟩
 ⟨q,7,7,10,2000000,500000,1200000,900,110000,true⟩
def housingWindowA : Article "CA:214" :=
  ⟨onFacts (fun q : Nat × UnitHistory =>
    let (fiscalYear,q) := q
    stateContinue false fiscalYear q)⟩
def housingWindowB : Article "CA:214" :=
  ⟨onFacts (fun q : Nat × UnitHistory =>
    let (fiscalYear,q) := q
    stateContinue true fiscalYear q)⟩
end TaxLaw.WelfareLand
