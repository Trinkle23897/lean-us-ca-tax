import TaxLaw.ExecutorExposure
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
def in24 (start issued : Date) :=
   start.stamp ≤ issued.stamp && issued.stamp ≤ (months start 24).stamp
def stateBar (x : Examination.RuleDates) (conformingFederalFiling : Option Date) : Option Bool :=
  if in24 x.enactment x.issued || conformingFederalFiling.any (fun d => in24 d x.issued) ||
    x.retroactivityForAbuseOrDefectDirected || x.internalPoliciesPracticesOrProcedures ||
    x.supersedingLegislativeGrantUsed || x.authorizedTaxpayerElection then some false
  else x.publicSubstantialNotice.map (earlier x.yearEnd)
theorem separate_timing (x : Examination.RuleDates) (n : Date)
   (h : in24 n x.issued) : stateBar x (some n) = some false := by simp [stateBar,h]
def keep (ordinary : Bool) (due today : Date) (disposedByOrder : Bool) :=
  !disposedByOrder || (ordinary && earlier today (months due 36))
theorem retention_no_order (b : Bool) (due today : Date) :
    keep b due today false=true := by simp [keep]
def reportDate (signed : Date) : Date :=
  if earlier ⟨signed.year,9,15⟩ signed then Examination.add 120 signed else ⟨signed.year+1,1,10⟩
def parts : Article "CA:19501" :=
  ⟨direct (fun partCode : String => ["10","10.2","10.7","11"].contains partCode)
    (fun _ => "FTB administers and enforces.")⟩
def offices : Article "CA:19502" :=
  ⟨direct (fun establishingDistrictOrOffice : Bool => establishingDistrictOrOffice)
    (fun _ => "Consider administrative economy and service to taxpayers.")⟩
def stateRegs : Article "CA:19503" :=
  ⟨onFacts (fun q : Examination.RuleDates × Option Date => stateBar q.1 q.2)⟩
def boardStaff : Article "CA:19505" :=
  ⟨direct (fun deemedNecessary : Bool => deemedNecessary)
    (fun _ => "May appoint and remove by law and prescribe powers and duties.")⟩
def deputies : Article "CA:19506" :=
  ⟨onFacts (fun _ : Unit => "May delegate hearings, regulations and other duties to deputies or assistants.")⟩
def temporary : Article "CA:19507" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (temporaryBranchEmployee,eligible,residentOfOfficeDistrict) := q
    temporaryBranchEmployee && !(eligible && residentOfOfficeDistrict))⟩
def travelExpenses : Article "CA:19508" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun (_reasonableNecessaryOfficialExpenses,amount) => amount)⟩
def faithfulStaff : Article "CA:19509" :=
  ⟨direct (fun designated : Bool => designated)
    (fun _ => "Board may require faithful performance bond.")⟩
def staffOath : Article "CA:19511" :=
  ⟨direct (fun boardOrDesignee : Bool => boardOrDesignee)
    (fun _ => "Oath or acknowledgment for covered reports authorized.")⟩
def pensionData : Article "CA:19518" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_ownerEmployeeContribution,_specified401aOr403aPlan) => "Furnish information as prescribed.")⟩
def claimsToEDD : Article "CA:19519" :=
  ⟨direct (fun allowedUnderNamedSections : Bool => allowedUnderNamedSections)
    (fun _ => "Forward credit or refund claim to EDD Director.")⟩
def relatedEnforcement : Article "CA:19520" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
   (fun (_authorityToCollectAsUnpaidIncomeTax,_override) => "Authorized enforcement information use includes collection.")⟩
def annualReport : Article "CA:19522" :=
  ⟨direct (fun changeSigned : Date => changeSigned.valid) reportDate⟩
def barredAppraisal : Article "CA:19523" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1 && x.2.1 && x.2.2)
     (fun (_penalty6701,_federalNoProbativeEffect,_evidenceBarred) => "Presumed no probative effect before BOE and FTB.")⟩
def disbarred : Article "CA:19523.5" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1 && x.2.1 && !x.2.2)
     (fun (_federalSuspensionOrDisbarment,_noticeAndOpportunity,_clearlyErroneous) => "Must suspend or disbar during federal period.")⟩
def boardReward : Article "CA:19525" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && !q.2.1)
    (fun (_underreportingIdentified,_agencyEmployeeOrContractor,collected) => ("Maximum 10 percent",collected,10))⟩
def crossFile : Article "CA:19526" :=
  ⟨onFacts (fun _ : Unit => "Develop and maintain cross-reference file for nonwage filing enforcement.")⟩
def licenseID : Article "CA:19528" :=
  ⟨onFacts (fun partnershipLicensee : Bool => if partnershipLicensee then "Federal EIN" else "ITIN or SSN")⟩
def contractor : Article "CA:19529" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_chapter9ArraignmentOrCharges,_licensedOrUnlawfulContractor) => "Notify named state enforcement agencies.")⟩
def retention : Article "CA:19530" :=
  ⟨onFacts (fun q : Bool × Date × Date × Bool =>
    let (ordinaryReturn,due,today,boardDisposalOrder) := q
    keep ordinaryReturn due today boardDisposalOrder)⟩
def publications : Article "CA:19532" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_taxNewsOrPackageX,_publicDistributionSite) => "May charge related costs. Reimburse under 19605.")⟩
def priorityAmended : Article "CA:19533" :=
  ⟨direct (fun q : Date × Bool × Bool =>
      !earlier q.1 ⟨2026,6,29⟩ && q.2.1)
    (fun (_event,_insufficientForMultipleDebts,voluntaryDesignatedPITor19722) =>
      if voluntaryDesignatedPITor19722 then ["As designated"] else ["(a)(1)","10878","19280","19291","22000"])⟩
end TaxLaw.TaxableYear
