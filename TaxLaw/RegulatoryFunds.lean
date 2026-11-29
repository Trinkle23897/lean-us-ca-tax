import TaxLaw.AnnualGeneration
namespace TaxLaw.Environmental
open SourceReading Procedure Merchants Lean
inductive Account where
 | federalReceipts | waste | toxic | occupationalLead | childhoodLead
 deriving Repr,DecidableEq
def deposit (sectionNo : Nat) (us : Bool) : Option Account :=
 if us && [43051,43053,43054,43055].contains sectionNo then some .federalReceipts
 else if [43051,43053,43055].contains sectionNo then some .waste
 else if sectionNo==43054 then some .toxic
 else if sectionNo==43056 then some .occupationalLead
 else if sectionNo==43057 then some .childhoodLead else none
theorem federal_priority (s : Nat) (h : [43051,43053,43054,43055].contains s) :
 deposit s true=some .federalReceipts := by simp only [deposit,h,Bool.true_and,↓reduceIte]
def sendTo (a : Account) :=
 direct (fun x : Nat × Bool × Nat => deposit x.1 x.2.1==some a)
  (fun x => (a,x.2.2))
def surfaceFeeDue (motor : Bool) (fiscalStart : Nat) (assessment : Date) :=
 if motor then California.Date.mk fiscalStart 12 31 else Stamped.plus 30 assessment
def wasteDestination (paragraph : Nat) :=
 if paragraph==1 then some "Integrated Waste Management Account"
 else if paragraph==2 then some "State Solid Waste Postclosure and Corrective Action Trust Fund" else none
def solid (participating : Bool) (fullyTaxableTons : Nat) :=
 (140*fullyTaxableTons,if participating then 12*fullyTaxableTons else 0)
theorem trust_rate (n : Nat) :
 (solid true n).1+(solid true n).2=152*n := by simp [solid]; omega
def examine_43502 : Article "CA:43502" :=
  ⟨ResourceFee.power_46603.rule⟩
def examine_45852 : Article "CA:45852" :=
  ⟨examine_43502.rule⟩
def available_43505 : Article "CA:43505" :=
  ⟨onFacts (fun boardHoldsHazardInformation : Bool => boardHoldsHazardInformation)⟩
def account_43551 : Article "CA:43551" :=
  ⟨sendTo .waste⟩
def account_43552 : Article "CA:43552" :=
  ⟨sendTo .toxic⟩
def account_43553 : Article "CA:43553" :=
  ⟨sendTo .occupationalLead⟩
def account_43554 : Article "CA:43554" :=
  ⟨sendTo .childhoodLead⟩
def account_43555 : Article "CA:43555" :=
  ⟨sendTo .federalReceipts⟩
def omissions_43602 : Article "CA:43602" :=
  ⟨onFacts (fun refusedRequiredOffenses : Nat => 500*refusedRequiredOffenses)⟩
def omissions_45951 : Article "CA:45951" :=
  ⟨omissions_43602.rule⟩
def records_43603 : Article "CA:43603" :=
  ⟨StateTrade.specified_32551.rule⟩
def records_45952 : Article "CA:45952" :=
  ⟨records_43603.rule⟩
def ordinary_43605 : Article "CA:43605" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (conviction,noSpecialPunishment) := q
    if conviction && noSpecialPunishment then some (500,6) else none)⟩
def ordinary_45954 : Article "CA:45954" :=
  ⟨ordinary_43605.rule⟩
def felony_43606 : Article "CA:43606" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (felonyConviction,noSpecialPunishment) := q
    if felonyConviction && noSpecialPunishment then some (5000,1170) else none)⟩
def felony_45955 : Article "CA:45955" :=
  ⟨felony_43606.rule⟩
def information_43651 : Article "CA:43651" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (obtainedUnderPart,recipientDphOrDtsc) := q
    obtainedUnderPart && recipientDphOrDtsc)⟩
def designation_43800 : Article "CA:43800" :=
  ⟨CivicProperty.institution "Hazardous Spill Prevention Fee Law."⟩
def definition_43801 : Article "CA:43801" :=
  ⟨onFacts (fun explicitHereOr55001 : Bool => !explicitHereOr55001)⟩
def administers_43802 : Article "CA:43802" :=
  ⟨CivicProperty.institution "Department means Department of Toxic Substances Control."⟩
def administers_43810 : Article "CA:43810" :=
  ⟨administers_43802.rule⟩
def director_43803 : Article "CA:43803" :=
  ⟨CivicProperty.institution "Director means Director of Toxic Substances Control."⟩
def material_43804 : Article "CA:43804" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (federal172,health25501,vehicle2402_7,calReg1160_3) := q
    federal172 || health25501 || vehicle2402_7 || calReg1160_3)⟩
def waste_43805 : Article "CA:43805" :=
  ⟨onFacts (fun health25117 : Bool => health25117)⟩
def subject_43806 : Article "CA:43806" :=
  ⟨onFacts (fun q : Bool × Option Bool =>
    let (fee7714_5,regulatoryOverride) := q
    regulatoryOverride.getD fee7714_5)⟩
def deadline_43807 : Article "CA:43807" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Date =>
    let (validFee7714_5,motorNotRail,fiscalYearStart,assessed) := q
    if validFee7714_5 then some (surfaceFeeDue motorNotRail fiscalYearStart assessed) else none)⟩
def treasurer_43808 : Article "CA:43808" :=
  ⟨CivicProperty.institution "Revenue, interest and penalties to Hazardous Spill Prevention Account in Railroad Accident Prevention and Response Fund."⟩
def title_45001 : Article "CA:45001" :=
  ⟨CivicProperty.institution "Integrated Waste Management Fee Law."⟩
def external_45002 : Article "CA:45002" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (chapter2PRC40100,expresslySuperseded) := q
    chapter2PRC40100 && !expresslySuperseded)⟩
def interpret_45003 : Article "CA:45003" :=
  ⟨context_43003.rule⟩
def prior_45005 : Article "CA:45005" :=
  ⟨continued_43005.rule⟩
def participants_45006 : Article "CA:45006" :=
  ⟨Utilities.persons_38106.rule⟩
def authority_45007 : Article "CA:45007" :=
  ⟨authority_43007.rule⟩
def payer_45009 : Article "CA:45009" :=
  ⟨onFacts (fun liablePRC48000 : Bool => liablePRC48000)⟩
def solid_45051 : Article "CA:45051" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat =>
    let (d,fullySubjectPRC48000,ownerNoticeParticipating,wholeTons) := q
    if d.valid2025 && fullySubjectPRC48000 then some (solid ownerNoticeParticipating wholeTons) else none)⟩
def register_45101 : Article "CA:45101" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (landfillOperator,needsPRC44001Permit) := q
    landfillOperator && needsPRC44001Permit)⟩
def security_45102 : Article "CA:45102" :=
  ⟨security_43102.rule⟩
def department_45855 : Article "CA:45855" :=
  ⟨onFacts (fun hasSolidWasteInformation : Bool => hasSolidWasteInformation)⟩
def account_45901 : Article "CA:45901" :=
  ⟨onFacts wasteDestination⟩
def prosecute_45956 : Article "CA:45956" :=
  ⟨onFacts (fun date : Date => months date 36)⟩
def share_45981 : Article "CA:45981" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (underPart,generatedOrDisposalData) := q
    (underPart,underPart && generatedOrDisposalData))⟩
def proprietary_45982 : Article "CA:45982" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (coveredPrivate,isPublicAgency,expressAuthority,validGovernorOrder,publicationScope) := q
    (coveredPrivate && !isPublicAgency && !expressAuthority && !validGovernorOrder,validGovernorOrder && publicationScope))⟩
def successor_45983 : Article "CA:45983" :=
  ⟨ResourceFee.successor_50160.rule⟩
def access_45984 : Article "CA:45984" :=
  ⟨CivicProperty.institution "Public access to disposal and generation information collected under other laws is unchanged."⟩
end TaxLaw.Environmental
