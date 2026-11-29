import TaxLaw.OilAccounts
namespace TaxLaw.ResourceFee
open SourceReading Procedure Merchants Lean
def excessDue (cash : Nat) (legallyDetermined noPurposeOrDebt dueThisYear : Bool) :=
 legallyDetermined && noPurposeOrDebt && dueThisYear && 10*cash>11*54875000
theorem discretionary_at_limit (cash : Nat) (a b c : Bool) (h : 10*cash≤11*54875000) :
 excessDue cash a b c=false := by unfold excessDue; grind
structure Tank where
 period : Date
 owner : Bool
 requiresPermit25284 : Bool
 petroleum : Bool
 firstPlacementsGallons : Nat
 redepositsGallons : Nat
 exclusionsAndTankQuantityVerified : Bool
 deriving Repr,ToJson,FromJson
def covered (x : Tank) := x.owner && x.requiresPermit25284 && x.petroleum
def feeCents (x : Tank) := 2*(x.firstPlacementsGallons+x.redepositsGallons)
theorem reentry (x : Tank) (more : Nat) :
 feeCents {x with redepositsGallons:=x.redepositsGallons+more} = feeCents x+2*more := by
 unfold feeCents; simp; omega
structure Maintenance where
 registeredOwnerRequired : Bool
 cents : Nat
 deriving Repr,ToJson,DecidableEq
def storage (x : Tank) : Except String Maintenance := do
 if !x.period.valid2025 || !x.exclusionsAndTankQuantityVerified then throw "Check special exclusions, actual owner and every placement."
 return ⟨covered x,if covered x then feeCents x else 0⟩
def tank (n : Nat) : Tank := ⟨⟨2025,3,31⟩,true,true,true,10000,n,true⟩
def records_46602 : Article "CA:46602" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (payer,sufficientRequiredRecords) := q
    payer && !sufficientRequiredRecords)⟩
def power_46603 : Article "CA:46603" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (feepayer,necessaryExamination) := q
    feepayer && necessaryExamination)⟩
def treasurer_46651 : Article "CA:46651" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (under46051,under46052) := q
    (("Prevention and Administration",under46051),("Response Trust",under46052)))⟩
def draw_46652 : Article "CA:46652" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (controllerOrder,authorizedRefund) := q
    if controllerOrder then authorizedRefund else 0)⟩
def draw_50158 : Article "CA:50158" :=
  ⟨draw_46652.rule⟩
def excess_46653 : Article "CA:46653" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × List Nat =>
    let (cashDollars,determined,noPurposeOrDebt,dueYear,contributorsLast12PayableMonths) := q
    (excessDue cashDollars determined noPurposeOrDebt dueYear,Utilities.apportion (cashDollars-54875000) contributorsLast12PayableMonths))⟩
def report_46701 : Article "CA:46701" :=
  ⟨onFacts (fun refusalOffenses : Nat => (500*refusalOffenses,refusalOffenses>0))⟩
def recordsSanction_46702 : Article "CA:46702" :=
  ⟨onFacts (fun knowinglyFalseRefusesInspectionMissingBusinessRecordsOrAltersToFalsify : Bool => if knowinglyFalseRefusesInspectionMissingBusinessRecordsOrAltersToFalsify then some (100,1000,1,6,true) else none)⟩
def general_46704 : Article "CA:46704" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (conviction,specificPunishment) := q
    if conviction && !specificPunishment then some (1000,6,true) else none)⟩
def felony_46705 : Article "CA:46705" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (felonyConviction,specificPunishment) := q
    if felonyConviction && !specificPunishment then some (5000,1170,true) else none)⟩
def information_46751 : Article "CA:46751" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (obtainedUnderPart,toAdministrator) := q
    obtainedUnderPart && toAdministrator)⟩
def name_50101 : Article "CA:50101" :=
  ⟨CivicProperty.institution "Underground Storage Tank Maintenance Fee Law."⟩
def chapter_50102 : Article "CA:50102" :=
  ⟨CivicProperty.institution "Apply Health and Safety Code chapter 6.75 definitions."⟩
def construction_50103 : Article "CA:50103" :=
  ⟨construction_46003.rule⟩
def previous_50105 : Article "CA:50105" :=
  ⟨previous_46005.rule⟩
def department_50106 : Article "CA:50106" :=
  ⟨agency_46009.rule⟩
def payor_50107 : Article "CA:50107" :=
  ⟨onFacts (fun liableHsc25299_41 : Bool => liableHsc25299_41)⟩
def storage_50108 : Article "CA:50108" :=
  ⟨onFacts storage⟩
def enroll_50108_1 : Article "CA:50108.1" :=
  ⟨onFacts covered⟩
def auction_50108_2 : Article "CA:50108.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat × Nat × Nat =>
    let (necessaryCompliance,reasonableSize,recoveryNecessary,properNotice,byMail,noticeDays,realized,due) := q
    (necessaryCompliance && reasonableSize,recoveryNecessary && properNotice && noticeDays≥(if byMail then 40 else 30),realized-due))⟩
def enforcement_50152 : Article "CA:50152" :=
  ⟨CivicProperty.institution "Board enforces the part and may adopt and enforce administrative rules."⟩
def audit_50153 : Article "CA:50153" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (payerOrCoveredOperator,necessaryExamination) := q
    payerOrCoveredOperator && necessaryExamination)⟩
def proof_50155 : Article "CA:50155" :=
  ⟨Utilities.evidence_40191.rule⟩
def deposit_50157 : Article "CA:50157" :=
  ⟨CivicProperty.institution "Remit to the Board for deposit in Underground Storage Tank Cleanup Fund."⟩
def data_50159 : Article "CA:50159" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (stateWaterBoard,payer,confidentialLesseeOperatorOrSupplierData,necessaryAssessmentAdministrationOrVerification) := q
    (stateWaterBoard,payer && confidentialLesseeOperatorOrSupplierData && necessaryAssessmentAdministrationOrVerification))⟩
def successor_50160 : Article "CA:50160" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (successorOrOtherListed,directlyInterested,permittedFeeData) := q
    successorOrOtherListed && directlyInterested && permittedFeeData)⟩
def unchanged_50161 : Article "CA:50161" :=
  ⟨onFacts (fun exception50159BCor50162 : Bool => !exception50159BCor50162)⟩
def otherAgency_50162 : Article "CA:50162" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (foreignOfficialTaxRequestAndEssential,domesticAgencyFuelLawNecessary,purposeRestricted) := q
    (foreignOfficialTaxRequestAndEssential || domesticAgencyFuelLawNecessary) && purposeRestricted)⟩
end TaxLaw.ResourceFee
