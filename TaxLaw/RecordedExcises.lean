import TaxLaw.SingleRuleBinding
import TaxLaw.CollectionPeriod
import TaxLaw.FuelReturns
import TaxLaw.GraduatedDelinquency
import TaxLaw.TwoPetitions

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedExcisesQuestion where
  | correctCA11426 («clerical» : Bool) («intentionShown» : Bool) («assessedOn» : Date) («today» : Date)
  | objectionCA11427 («increase» : Bool) («notice» : Nat) («hearingDate» : Nat) («opportunity» : Bool)
  | recordCA11428 («day» : Date) («nature» : String)
  | payMoreCA11429 («december10» : Date) («mailed» : Date) («increase» : Nat)
  | privateCarsCA11430 («expiry» : Date) («paid» : Date) («extra» : Nat)
  | accompanyCA30184 («taxDue» : Nat)
  | electronicCA30186 («monthEnd» : Date) («category» : Bool)
  | consumerCA30187 («quarter» : Date) («taxed30008b» : Bool) («uncollected» : Bool)
  | electronicCA30188 («monthEnd» : Date) («category» : Bool)
  | taxAtOnceCA30210 («unlicensed» : Bool) («manufacturedOrBrought» : Bool) («noLongerHeld» : Bool) («amount» : Nat)
  | liquorCA32251 («monthEnd» : Date)
  | alternativesCA32251_5 («authorized» : Bool) («periodMonths» : Nat)
  | harvestCA38402 («harvested» : Date) («assessorOfHarvestCountyAsks» : Bool)
  | accompanyCA38403 («taxDue» : Nat)
  | alternativesCA38404 («authorized» : Bool) («periodMonths» : Nat)
  | billCA40052 («billBeforeClose» : Bool) («taxDue» : Nat)
  | contentsCA40062 («firstBilledKWh» : Nat) («bought» : Nat) («produced» : Nat) («selfUse» : Nat)
  | prescribeCA40063 («otherThanUtility» : Bool)
  | accompanyCA40064 («taxDue» : Nat)
  | supplierDeadlineCA41051 («collected» : Date)
  | alternativesCA41052_1 («authorized» : Bool) («periodMonths» : Nat)
  | accompanyCA41053 («taxDue» : Nat)
  | payableCA41055 («amount» : Nat)
  | recordsCA41056 («due» : Date)
  | leadCA43152_14 («year» : Nat)
  | closingCA43160 («transferOrDiscontinuance» : Bool) («day» : Date)
  | alternativesCA46152 («necessary» : Bool) («otherPeriod» : Option Date)
  | oilReportCA46154_1 («late» : Bool)
  | quarterlyCA50109 («quarterEnd» : Date)
  | alternativesCA50110 («necessary» : Bool) («otherPeriod» : Option Date)
  | authenticateCA55040 («formApproved» : Bool) («methodAllowed» : Bool)
  | alternativesCA55041_1 («authorized» : Bool) («periodMonths» : Nat)
  | monthlySupplierCA60201 («period» : Date) («authorized» : Option Date) («amount» : Nat) («priorForPeriod» : Nat)
  | floorReturnCA60201_4 («taxApplies» : Bool) («amount» : Nat)
  | busCA60205 («period» : Date) («alternative» : Option Date) («exemptGallons» : Nat)
  | trainOrHighwayCA60206 («period» : Date) («alternative» : Option Date) («gallons» : Nat)
  deriving Repr, ToJson, FromJson

def recordedExcisesPlan : RecordedExcisesQuestion → Plan Finding
  | .correctCA11426 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.correct_11426.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11426",[[predicate d]]⟩
  | .objectionCA11427 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.objection_11427.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11427",[[implication d a0 ((a3 && a1+10≤a2)) rfl]]⟩
  | .recordCA11428 a0 a1 =>
    let d : SourceReading.Decision (Date × String × String) := ExciseAssessment.record_11428.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11428",[[computed d]]⟩
  | .payMoreCA11429 a0 a1 a2 =>
    let d : SourceReading.Decision (Date × Nat) := ExciseAssessment.payMore_11429.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11429",[[computed d]]⟩
  | .privateCarsCA11430 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Date × Date × String)) := ExciseAssessment.privateCars_11430.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11430",[[optional d]]⟩
  | .accompanyCA30184 a0 =>
    let d : SourceReading.Decision (Nat × String) := ExciseAssessment.accompany_30184.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30184",[[computed d]]⟩
  | .electronicCA30186 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × String)) := ExciseAssessment.electronic_30186.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30186",[[optional d]]⟩
  | .consumerCA30187 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Date) := ExciseAssessment.consumer_30187.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30187",[[optional d]]⟩
  | .electronicCA30188 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × String)) := ExciseAssessment.electronic_30188.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30188",[[optional d]]⟩
  | .taxAtOnceCA30210 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Nat) := ExciseAssessment.taxAtOnce_30210.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30210",[[computed d]]⟩
  | .liquorCA32251 a0 =>
    let d : SourceReading.Decision (Date × String) := ExciseAssessment.liquor_32251.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"32251",[[computed d]]⟩
  | .alternativesCA32251_5 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.alternatives_32251_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"32251.5",[[predicate d]]⟩
  | .harvestCA38402 a0 a1 =>
    let d : SourceReading.Decision (Date × Bool) := ExciseAssessment.harvest_38402.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38402",[[computed d]]⟩
  | .accompanyCA38403 a0 =>
    let d : SourceReading.Decision (Nat × String) := ExciseAssessment.accompany_38403.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"38403",[[computed d]]⟩
  | .alternativesCA38404 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.alternatives_38404.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"38404",[[predicate d]]⟩
  | .billCA40052 a0 a1 =>
    let d : SourceReading.Decision Nat := ExciseAssessment.bill_40052.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40052",[alternative d (a0) (a1) (0) rfl]⟩
  | .contentsCA40062 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat × Nat × Nat) := ExciseAssessment.contents_40062.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"40062",[[computed d]]⟩
  | .prescribeCA40063 a0 =>
    let d : SourceReading.Decision String := ExciseAssessment.prescribe_40063.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"40063",[[computed d]]⟩
  | .accompanyCA40064 a0 =>
    let d : SourceReading.Decision (Nat × String) := ExciseAssessment.accompany_40064.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"40064",[[computed d]]⟩
  | .supplierDeadlineCA41051 a0 =>
    let d : SourceReading.Decision Date := ExciseAssessment.supplierDeadline_41051.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"41051",[[computed d]]⟩
  | .alternativesCA41052_1 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.alternatives_41052_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41052.1",[[predicate d]]⟩
  | .accompanyCA41053 a0 =>
    let d : SourceReading.Decision (Nat × String) := ExciseAssessment.accompany_41053.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"41053",[[computed d]]⟩
  | .payableCA41055 a0 =>
    let d : SourceReading.Decision (Nat × String) := ExciseAssessment.payable_41055.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"41055",[[computed d]]⟩
  | .recordsCA41056 a0 =>
    let d : SourceReading.Decision Date := ExciseAssessment.records_41056.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"41056",[[computed d]]⟩
  | .leadCA43152_14 a0 =>
    let d : SourceReading.Decision Date := ExciseAssessment.lead_43152_14.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43152.14",[[computed d]]⟩
  | .closingCA43160 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := ExciseAssessment.closing_43160.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"43160",[[optional d]]⟩
  | .alternativesCA46152 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := ExciseAssessment.alternatives_46152.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46152",[[optional d]]⟩
  | .oilReportCA46154_1 a0 =>
    let d : SourceReading.Decision Nat := ExciseAssessment.oilReport_46154_1.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"46154.1",[alternative d (a0) (50000) (0) rfl]⟩
  | .quarterlyCA50109 a0 =>
    let d : SourceReading.Decision Date := ExciseAssessment.quarterly_50109.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"50109",[[computed d]]⟩
  | .alternativesCA50110 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := ExciseAssessment.alternatives_50110.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"50110",[[optional d]]⟩
  | .authenticateCA55040 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.authenticate_55040.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"55040",[[predicate d]]⟩
  | .alternativesCA55041_1 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.alternatives_55041_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"55041.1",[[predicate d]]⟩
  | .monthlySupplierCA60201 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Date × Nat) := ExciseAssessment.monthlySupplier_60201.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60201",[[computed d]]⟩
  | .floorReturnCA60201_4 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × Nat)) := ExciseAssessment.floorReturn_60201_4.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60201.4",[[optional d]]⟩
  | .busCA60205 a0 a1 a2 =>
    let d : SourceReading.Decision (Date × Nat) := ExciseAssessment.bus_60205.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60205",[[computed d]]⟩
  | .trainOrHighwayCA60206 a0 a1 a2 =>
    let d : SourceReading.Decision (Date × Nat) := ExciseAssessment.trainOrHighway_60206.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60206",[[computed d]]⟩

def recordedExcisesRule := readPlan recordedExcisesPlan
theorem recordedExcises_cases (k : String) (x : RecordedExcisesQuestion) (v : Judgments Finding) :
    resolve (recordedExcisesRule k) x = some v ↔ permits (recordedExcisesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
