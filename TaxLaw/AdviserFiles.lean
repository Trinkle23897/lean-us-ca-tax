import TaxLaw.SignsAndPlace
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure Adviser where
  aidsReportableTransaction : Bool
  substantiallyAllNatural : Bool
  listed : Bool
  specialPrescribedAmount : Option Nat
  directAndIndirectGross : Nat
  caOrganizedDoingBusinessOrIncomeSourceEitherAdviserOrClient : Bool
  excusedReturn : Bool
  anotherMaintainsListUnderRegulation : Bool
  requiredRetentionYears : Option Nat
  deriving Repr,ToJson,FromJson
def adviserFloor (a : Adviser) :=
  a.specialPrescribedAmount.getD (if a.listed then
    (if a.substantiallyAllNatural then 10000 else 25000)
    else if a.substantiallyAllNatural then 50000 else 250000)
def material (a : Adviser) (state : Bool) :=
  (!state || a.caOrganizedDoingBusinessOrIncomeSourceEitherAdviserOrClient) &&
   a.aidsReportableTransaction && a.directAndIndirectGross>adviserFloor a
def mustDisclose (state : Bool) (a : Adviser) := material a state && !a.excusedReturn
def keepList (state : Bool) (a : Adviser) :=
  if material a state && !a.anotherMaintainsListUnderRegulation then some (a.requiredRetentionYears.getD 7) else none
theorem list_independent (s : Bool) (a : Adviser) (r : Bool) :
    keepList s {a with excusedReturn := r} = keepList s a := rfl
theorem below_floor (s : Bool) (a : Adviser) (h : a.directAndIndirectGross ≤ adviserFloor a) :
    mustDisclose s a = false ∧ keepList s a = none := by
  simp [mustDisclose,keepList,material,Nat.not_lt.mpr h]
def disclosures : Article "US:6111" := ⟨onFacts (mustDisclose false)⟩
def lists : Article "US:6112" := ⟨onFacts (keepList false)⟩
def disclosuresCA : Article "CA:18628" := ⟨onFacts (mustDisclose true)⟩
def listsCA : Article "CA:18648" := ⟨onFacts (keepList true)⟩
def specialListDate (entered designation effective : Date) (federal : Bool) :=
  if entered.stamp ≥ (if federal then 20000228 else 20030902) then
    some (California.Statute.plusDays 60 (Remedy.laterDate entered (Remedy.laterDate designation effective)))
  else none
def treaty : Article "US:6114" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1)
    (fun (_treatyWouldModifyOrOverride,_waived,returnRequired) =>
       if returnRequired then "On return or attached statement" else "Prescribed form")⟩
def treatySecrecy : Article "US:6105" := ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
  let (entitled,procedural,under6103iWithRestriction,noParticularTaxpayerAndConsultationDetermination) := q
  !(entitled || procedural || under6103iWithRestriction || noParticularTaxpayerAndConsultationDetermination))⟩
def publishFile : Article "US:6110" :=
  ⟨direct (fun publicationRequired : Bool => publicationRequired)
    (fun _ => "Open determination or background file after mandatory subsection (c) deletions and procedures.")⟩
def statistics : Article "US:6108" :=
  ⟨direct (fun reasonablyAvailable : Bool => reasonablyAvailable)
    (fun _ => "Annual statistics or more frequently, subject to disclosure limits.")⟩
def oilRecords : Article "US:6117" :=
  ⟨direct (fun gasOrOilInspection : Bool => gasOrOilInspection) (fun _ => 4102)⟩
def campaign (tax applicableCredits : Nat) (joint : Bool) :=
  if joint && tax-applicableCredits≥6 then 2 else if tax-applicableCredits≥3 then 1 else 0
def checkoff : Article "US:6096" :=
  ⟨direct (fun q : Bool × Nat × Nat × Bool => !q.1)
    (fun (_nra,t,c,j) => 3 * campaign t c j)⟩
def incarcerated : Article "US:6116" :=
  ⟨direct (fun q : Nat × Date × Date => q.1≥2012 && q.2.1.stamp≤q.1*10000+831 && q.2.2.year≥q.1-2)
    (fun (year,_first,_last) => California.Date.mk year 9 15)⟩
end TaxLaw.ReturnsData
