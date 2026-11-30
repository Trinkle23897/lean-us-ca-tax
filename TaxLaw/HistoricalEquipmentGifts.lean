import TaxLaw.CaliforniaCorporateRecipients

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Charity (enhancedTwice)
open California (Date)

inductive ResearchSystem where
  | uc | csu | communityCollege | privateSchool
  deriving Repr, ToJson, FromJson, DecidableEq

structure EquipmentGift where
  taxYearBegan : Nat
  contributed : Date
  acquiredOrOriginallyCompleted : Date
  basis : Nat
  fmv : Nat
  service414 : Bool := false
  sCompany : Bool := false
  personalHolding542 : Bool := false
  tangibleInventory1221 : Bool := false
  californiaHigher170and3304 : Bool := false
  scienceResearchTrainingOrInstruction : Bool := false
  instructionalUse : Bool := false
  writtenPromises : Bool := false
  writtenIntegration : Bool := false
  computerSoftwareAndStaffPromise : Bool := false
  systemName : ResearchSystem := .uc
  reportsFiledAndForwarded : Bool := false
  donorOriginal : Bool := false
  doneeOriginal : Bool := false
  noPaidTransfer : Bool := false
  computer : Bool := false
  education170 : Bool := false
  exempt23701dK12Support : Bool := false
  publicLibrary : Bool := false
  relatedK12UseCA : Bool := false
  chargesOnlyAllowedCosts : Bool := false
  educationalPlanFit : Bool := false
  willUseAndDisposeAsRequired : Bool := false
  treasurySuitability : Bool := false
  privateFoundation509 : Bool := false
  foundationPermittedTransfer : Bool := false
  redonated : Option Date := none
  donorInformed : Option Date := none
  constructed : Bool := false
  reacquired : Bool := false
  outsidePartsCost : Nat := 0
  deriving Repr, FromJson, ToJson

def giftWithin (x : EquipmentGift) (months : Nat) :=
  let first := x.acquiredOrOriginallyCompleted
  first.valid && x.contributed.valid && first.stamp≤x.contributed.stamp &&
    x.contributed.stamp≤(ISO.afterMonths first months).stamp

def researchYearsCA (x : EquipmentGift) :=
  x.contributed.stamp≥19830701 && x.contributed.stamp≤19931231
def researchPromises (x : EquipmentGift) :=
  x.writtenPromises && (!x.instructionalUse || x.writtenIntegration) &&
    (!x.computer || x.computerSoftwareAndStaffPromise)
def researchGiftCA (x : EquipmentGift) :=
  researchYearsCA x && !x.service414 && x.tangibleInventory1221 && x.californiaHigher170and3304 &&
    giftWithin x 24 && x.doneeOriginal && x.scienceResearchTrainingOrInstruction && x.noPaidTransfer &&
    researchPromises x && x.reportsFiledAndForwarded

def researchGiftRows (x : EquipmentGift) : List Finding :=
  let years := researchYearsCA x
  let yes := researchGiftCA x
  let ins := instructionIf
  [shareIf yes (enhancedTwice x.fmv x.basis) 2 ++ ins (!yes) "No research enhancement.",
   shareIf yes (x.fmv-x.basis) 2,
   shareIf yes (2*x.fmv-(x.fmv-x.basis)-4*x.basis) 2,
   ins (yes && x.tangibleInventory1221) "Qualified tangible inventory contribution.",
   ins x.californiaHigher170and3304 "California higher-education organization.",
   ins (giftWithin x 24) "Within two years of substantial completion.",
   ins x.doneeOriginal "Donee's original use.",
   ins x.scienceResearchTrainingOrInstruction "Scientific equipment substantially all for prescribed research, training or instruction.",
   ins x.noPaidTransfer "Donee receives no money, property or services on transfer.",
   ins (researchPromises x) "Written use and disposition. Include integration for instruction and operational software and staff for computers.",
   ins years "Contribution made July 1983 through December 1993.",
   ins years "Report recipient name and address, property, fair market value and date to FTB. Send forms and statements to designated official.",
   ins (years && x.systemName == .uc) "President of the University of California.",
   ins (years && x.systemName == .privateSchool) "California Postsecondary Education Commission.",
   ins (years && x.systemName == .csu) "Chancellor of California State University.",
   ins (years && x.systemName == .communityCollege) "Chancellor of California Community Colleges.",
   ins x.service414 "Exclude service organizations."]

def eligibleComputerDonor (x : EquipmentGift) := !x.sCompany && !x.personalHolding542 && !x.service414
def computerDonee (x : EquipmentGift) := x.education170 || x.exempt23701dK12Support || x.publicLibrary
def transferEligible (x : EquipmentGift) := x.noPaidTransfer || x.chargesOnlyAllowedCosts
def computerUse (x : EquipmentGift) :=
  x.relatedK12UseCA && transferEligible x && x.educationalPlanFit && x.willUseAndDisposeAsRequired
def timelyRedonation (x : EquipmentGift) :=
  x.redonated.any fun d => x.donorInformed.any fun n =>
    d.valid && n.valid && x.contributed.stamp≤d.stamp && d.stamp≤n.stamp &&
      civilDay n≤civilDay x.contributed+30

def computerGiftCA (x : EquipmentGift) :=
  let time := x.taxYearBegan≤x.contributed.stamp && x.taxYearBegan≤20031231 &&
    !(x.taxYearBegan≥20000101 && x.taxYearBegan<20011231)
  let original := x.doneeOriginal || x.donorOriginal || (x.reacquired && x.constructed)
  let route := if x.privateFoundation509 then x.foundationPermittedTransfer && timelyRedonation x
    else original && x.treasurySuitability
  time && eligibleComputerDonor x && x.computer && giftWithin x 36 &&
    (!x.constructed || 2*x.outsidePartsCost≤x.basis) && computerDonee x && computerUse x && route

def computerGiftRows (x : EquipmentGift) : List Finding :=
  let yes := computerGiftCA x
  let ins := instructionIf
  let donee := computerDonee x
  let reacquired := x.reacquired && x.constructed && 2*x.outsidePartsCost≤x.basis
  [shareIf yes (enhancedTwice x.fmv x.basis) 2 ++ ins (!yes) "No computer enhancement.",
   shareIf yes (x.fmv-x.basis) 2,
   shareIf yes (2*x.fmv-(x.fmv-x.basis)-4*x.basis) 2,
   ins yes "Computer contribution qualified.",
   ins donee "Qualified direct or final donee.",
   ins x.education170 "Educational §170(b)(1)(A)(ii) institution.",
   ins x.exempt23701dK12Support "Exempt §23701d organization primarily supporting California K–12.",
   ins x.publicLibrary "Statutory public library.",
   ins (giftWithin x 36) "Within three years of acquisition or qualifying substantial completion.",
   ins (x.doneeOriginal || x.donorOriginal) "Original use by donor or donee.",
   ins x.relatedK12UseCA "Substantially all related California K–12 educational use.",
   ins (transferEligible x) "Only permitted incidental shipping, installation and transfer costs.",
   ins x.educationalPlanFit "Fits the educational plan productively.",
   ins x.willUseAndDisposeAsRequired "Use and disposition satisfy (4) and (5).",
   ins x.treasurySuitability "Meets applicable Treasury functionality and suitability standards.",
   ins (yes && x.privateFoundation509) "Qualifies via foundation redonation.",
   ins (x.privateFoundation509 && giftWithin x 36 && x.foundationPermittedTransfer) "Satisfy timing and transfer conditions at foundation.",
   ins (x.privateFoundation509 && timelyRedonation x) "Forward and notify within thirty days.",
   ins (x.privateFoundation509 && donee && computerUse x) "Redonate to a qualifying educational recipient.",
   optionalDate (if x.privateFoundation509 then x.donorInformed else none),
   ins reacquired "Reacquired by constructor.",
   dateIf reacquired x.acquiredOrOriginallyCompleted,
   ins reacquired "Disregard original use.",
   ins (x.constructed && 2*x.outsidePartsCost≤x.basis) "Other-than-taxpayer-or-related parts cost at most half of basis.",
   ins true "Apply the defined item and donor classes.",
   ins x.computer "Statutory software, equipment, peripherals or related fiber optics.",
   ins (eligibleComputerDonor x) "Eligible corporation.",
   ins x.sCompany "S corporation excluded.",
   ins x.personalHolding542 "Personal holding company excluded.",
   ins x.service414 "Service organization excluded.",
   ins (x.taxYearBegan≥20000101 && x.taxYearBegan<20011231) "Temporary exclusion.",
   ins (x.taxYearBegan>20031231) "No qualifying contribution for this tax year."]

def schoolMachine (y : Nat) : EquipmentGift :=
  { taxYearBegan := y*10000+101, contributed := ⟨y,8,8⟩, acquiredOrOriginallyCompleted := ⟨y,1,1⟩,
    fmv := 20000, basis := 4000, education170 := true, computer := true, doneeOriginal := true,
    noPaidTransfer := true, educationalPlanFit := true, relatedK12UseCA := true,
    willUseAndDisposeAsRequired := true, treasurySuitability := true }

def scienceMachine (y : Nat) : EquipmentGift :=
  { schoolMachine y with
    tangibleInventory1221 := true, californiaHigher170and3304 := true,
    scienceResearchTrainingOrInstruction := true, writtenPromises := true,
    computerSoftwareAndStaffPromise := true, reportsFiledAndForwarded := true }

theorem enhancement_windows :
    researchGiftCA (scienceMachine 1993) = true ∧ researchGiftCA (scienceMachine 2025) = false ∧
    computerGiftCA (schoolMachine 2001) = false ∧ computerGiftCA (schoolMachine 2003) = true ∧
    computerGiftCA (schoolMachine 2025) = false ∧ enhancedTwice 20000 4000 = 16000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
