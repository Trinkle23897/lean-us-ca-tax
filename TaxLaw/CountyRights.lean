import TaxLaw.CountyGrants
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
structure AnnualRebates where
  agency53084_5 : Bool
  oneOrMoreAgreementsResultedInPriorFiscalYearRebate : Bool
  timelyAndCompleteStatementForExtension : Bool
  reasonableCauseBeyondControlOrdinaryCareNoWillfulNeglect : Bool
  confidentialityBasis : Bool
  certifiedMailOfDepartmentFailureNotice : Option Date
  resolvedDaysNoncompliantAfterApplicableCurePeriod : Nat
  deriving Repr, ToJson, FromJson
def mayExtend (x : AnnualRebates) :=
  x.timelyAndCompleteStatementForExtension && x.reasonableCauseBeyondControlOrdinaryCareNoWillfulNeglect &&
    !x.confidentialityBasis
def lateCeiling (n : Nat) := 1000*min n 180 + 4000*min 185 (n-180)
structure RebateDuty where
  reportBy : Date
  publishSubdDBy : Option Date
  departmentPublishesBy : Date
  basicDay45 : Option Date
  mayExtend30FromNextBusinessDay : Bool
  maximumOptionalDollars : Nat
  deriving Repr, DecidableEq, ToJson
def rebateDuty (x : AnnualRebates) : RebateDuty :=
  let due : Date := ⟨2025,4,30⟩
  let m := x.certifiedMailOfDepartmentFailureNotice
  ⟨due, if x.oneOrMoreAgreementsResultedInPriorFiscalYearRebate then some due else none,
    ⟨2025,6,1⟩,m.map (California.Statute.plusDays 45),m.isSome && mayExtend x,
    if m.isSome then lateCeiling x.resolvedDaysNoncompliantAfterApplicableCurePeriod else 0⟩
def rebateReporting : Article "CA:7213" := ⟨direct AnnualRebates.agency53084_5 rebateDuty⟩
theorem outside_year (n : Nat) : lateCeiling n ≤ 920000 ∧
    (lateCeiling n = 920000 ↔ 365 ≤ n) := by unfold lateCeiling; omega
def localRights : Article "CA:7221" := ⟨onFacts (fun _ : Unit => "Bradley-Burns Bill of Rights")⟩
structure Office where
  empoweredPart15OrConformity : Bool
  otherTaxImposedInConformity : Bool
  localTaxImposedUnderPart : Bool
  stateAdministrationContract : Bool
  writtenInquiry : Bool
def meanings : Article "CA:7222" :=
  ⟨onFacts (fun x : Office => (x.empoweredPart15OrConformity,x.stateAdministrationContract,
    (x.empoweredPart15OrConformity && x.localTaxImposedUnderPart) || x.otherTaxImposedInConformity))⟩
def oversight : Article "CA:7223" :=
  ⟨direct Office.empoweredPart15OrConformity (fun x => ("Open uniform consistent administration",
    if x.stateAdministrationContract then some "Informative and responsive board service" else none))⟩
def uniformTreatment : Article "CA:7224" :=
  ⟨direct Office.empoweredPart15OrConformity (fun _ => "Right to uniform administration")⟩
def replies : Article "CA:7225" :=
  ⟨direct Office.empoweredPart15OrConformity (fun x =>
    ("Rely on written information and answers. Prompt accurate responses.",x.writtenInquiry))⟩
def deductServices : Article "CA:7226" :=
  ⟨onFacts (fun charge7204_3CostOfActRevenue : Nat × Nat × Nat =>
    let (general,service,revenue) := charge7204_3CostOfActRevenue
    (revenue : Int)-general-service)⟩
end TaxLaw.Local
