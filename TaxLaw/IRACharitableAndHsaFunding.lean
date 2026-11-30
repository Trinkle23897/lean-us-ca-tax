import TaxLaw.QualificationThroughCoverage
import TaxLaw.CharityAndIRABasis

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw

inductive SplitVehicle
  | crut | crat | giftAnnuity
  deriving Repr, FromJson, ToJson, BEq

structure SplitIRAInterest where
  entity : SplitVehicle
  electedEarlierYear : Bool
  directFromIRAAccount : Bool
  fundedOnlyByQcd : Bool
  giftValueOtherwiseDeductible : Bool
  onlyOwnerOrSpouse : Bool
  nonassignable : Bool
  fixedRateBP : Nat
  firstPayment : Option Date
  deriving Repr, FromJson, ToJson

def satisfiesInterestRules (p : FromIRA) (s : SplitIRAInterest) :=
  p.gift.amount ≤ 54000 && p.gift.amount ≤ p.combinedValue-p.combinedCost &&
  s.directFromIRAAccount && !s.electedEarlierYear && s.fundedOnlyByQcd && s.giftValueOtherwiseDeductible &&
  s.onlyOwnerOrSpouse && s.nonassignable && (s.entity != .giftAnnuity ||
    (s.fixedRateBP ≥ 500 && s.firstPayment.any (fun d =>
      d.valid && p.paid.stamp ≤ d.stamp && d.stamp ≤ (ISO.afterMonths p.paid 12).stamp)))

def recognizedQCD (p : FromIRA) (s : Option SplitIRAInterest) : Option DirectEffect := do
  match s with
  | none => (← outrightIRA p)
  | some v =>
    guard (satisfiesInterestRules p v)
    let special := {p with gift := {p.gift with trusteeToEligibleOutrightPublicCharity := true},
                           entirelyEligible170BeforeLimited := true}
    (← outrightIRA special)

structure IRAToHealthAccount where
  elects : Bool := false
  eligible223 : Bool := false
  nonSepNonSimple : Bool := true
  directOwnHsa : Bool := false
  transfer : Date := ⟨2025,1,1⟩
  annual223Limit : Nat := 0
  previousFunding : Nat := 0
  previousTransfer : Option Date := none
  priorElections : Nat := 0
  changedToFamilyLaterMonthSameYear : Bool := false
  distribution : Nat := 0
  totalTaxableIRAs : Nat := 0
  firstMonthOfIneligibility : Option Date := none
  deathOrDisability : Bool := false
  deriving Repr, ToJson, FromJson

def hsaTransferExcluded (h : IRAToHealthAccount) :=
  if h.elects && h.transfer.valid2025 && h.eligible223 && h.nonSepNonSimple && h.directOwnHsa &&
    ((h.priorElections == 0 && h.previousFunding == 0) ||
      (h.priorElections == 1 && h.changedToFamilyLaterMonthSameYear &&
        h.previousTransfer.any (fun d => d.valid2025 && d.month < h.transfer.month))) then
    min (h.annual223Limit-h.previousFunding) (min h.totalTaxableIRAs h.distribution)
  else 0

def failedHsaTest (h : IRAToHealthAccount) (transfer : Date) :=
  let beginMonth : Date := ⟨transfer.year,transfer.month,1⟩
  !h.deathOrDisability && h.firstMonthOfIneligibility.any
    (fun d => d.valid && beginMonth.stamp ≤ d.stamp && d.stamp < (ISO.afterMonths beginMonth 13).stamp)

def repayHsaFunding (h : IRAToHealthAccount) :=
  (if failedHsaTest h h.transfer then hsaTransferExcluded h else 0) +
  (if h.previousTransfer.any (failedHsaTest h) then h.previousFunding else 0)

def annualGiftToAnnuity (rate : Nat) : SplitIRAInterest :=
  ⟨.giftAnnuity,false,true,true,true,true,true,rate,some ⟨2026,12,23⟩⟩

def charitableOrHealthRows (q : FromIRA) (vehicle : Option SplitIRAInterest)
    (h : IRAToHealthAccount) : List Finding :=
  let rule := instructionIf true
  let out := recognizedQCD q vehicle
  let ordinary := vehicle.isNone
  let s := vehicle.getD (annualGiftToAnnuity 0)
  let split := vehicle.isSome
  let eligible := split && out.isSome
  let ann := split && s.entity == .giftAnnuity
  let exclusion := hsaTransferExcluded h
  let recapture := repayHsaFunding h
  let loss := recapture > 0
  [optionalAmount (out.map (·.qcdExcluded)),
   amountIf true q.gift.deductions219StartingYear70half,
   amountIf true q.gift.pastExclusionReductions,
   instructionIf (!q.ongoingSEPOrSIMPLE) "Use IRA payments outside ongoing SEP and SIMPLE plans.",
   instructionIf ordinary "Require direct trustee payment under section 170(b)(1)(A) outside supporting organizations and donor-advised funds.",
   dateIf true (ISO.afterMonths q.born 846),
   optionalAmount (out.map (·.eligibleQCD)),
   instructionIf ordinary "Require a fully allowable charitable gift before percentage limits and QCD treatment.",
   optionalAmount (out.map (·.remainingBasis)) ++ instructionIf true "Assign pretax IRA dollars first and adjust other distributions.",
   optionalAmount (if ordinary then out.map (·.offeredForItemization) else none) ++ instructionIf true "Exclude tax-free QCDs from charitable deductions.",
   instructionIf split "Elect direct trustee payment to a qualifying split-interest entity.",
   instructionIf (split && !s.electedEarlierYear) "Make the election in only one year.",
   amountIf split 54000,
   instructionIf eligible "Require qualifying deduction and beneficiary interests.",
   instructionIf split "Fund the split-interest entity exclusively with QCDs.",
   instructionIf (split && s.entity == .crat) "Use a section 664(d)(1) remainder annuity trust.",
   instructionIf (split && s.entity == .crut) "Use a section 664(d)(2) remainder unitrust.",
   instructionIf ann "Require fixed charitable gift annuity payments of at least five percent starting within one year.",
   instructionIf split "Compute section 170 entitlement ignoring percentage and QCD limits.",
   instructionIf (split && !ann) "Require deduction of the entire charitable remainder value.",
   instructionIf ann "Require deduction of the distribution net of annuity value.",
   instructionIf split "Restrict income rights.",
   instructionIf split "Admit income interests only of the IRA owner and spouse.",
   instructionIf split "Require nonassignment.",
   instructionIf (eligible && !ann) "Treat trust distributions as ordinary income notwithstanding section 664(b).",
   amountIf (eligible && ann) 0 ++ instructionIf (eligible && ann) "Add no section 72 investment for the QCD.",
   amountIf true 108000 ++ amountIf true 54000,
   rule "Index both amounts after 2023.",
   rule "Use the section 1(f)(3) increase with 2022 base.",
   rule "Round to the nearest $1,000.",
   amountIf h.elects exclusion,
   instructionIf h.directOwnHsa "Require direct trustee transfer to the owner's HSA outside SEP and SIMPLE.",
   amountIf h.elects (h.annual223Limit-h.previousFunding),
   amountIf h.elects h.annual223Limit,
   amountIf h.elects h.previousFunding,
   instructionIf h.elects "Allow a single irrevocable lifetime election subject to the family upgrade.",
   instructionIf h.changedToFamilyLaterMonthSameYear "Allow a second transfer on moving to family HDHP coverage in a later month of the same year. Test coverage on the first of each month.",
   amountIf loss recapture,
   optionalDate (if loss then h.firstMonthOfIneligibility else none),
   shareIf loss recapture 10,
   instructionIf h.deathOrDisability "Waive recapture and the extra tax for death or disability.",
   dateIf h.elects (ISO.afterMonths ⟨h.transfer.year,h.transfer.month,1⟩ 13) ++ instructionIf h.elects "End the testing period immediately before this month starts.",
   amountIf h.elects (min h.distribution h.totalTaxableIRAs) ++ instructionIf h.elects "Assign aggregate taxable value first. Adjust other payments."]

def switchToFamily (month : Nat) : IRAToHealthAccount :=
  ⟨true,true,true,true,⟨2025,5,20⟩,8550,4300,some ⟨2025,2,16⟩,1,true,5000,35000,some ⟨2026,month,1⟩,false⟩

theorem hsa_test_covers_anniversary_month :
    hsaTransferExcluded (switchToFamily 5) = 4250 ∧
    repayHsaFunding (switchToFamily 2) = 8550 ∧
    repayHsaFunding (switchToFamily 5) = 4250 ∧
    repayHsaFunding (switchToFamily 6) = 0 := by decide +kernel

def qcdAtFullLimit : FromIRA :=
  {amy with gift := ⟨false,54000,2500,2000⟩,combinedValue := 150000}

theorem split_interest_requires_five_percent_for_annuity :
    recognizedQCD qcdAtFullLimit (some (annualGiftToAnnuity 499)) = none ∧
    (recognizedQCD qcdAtFullLimit (some (annualGiftToAnnuity 500))).map (·.qcdExcluded)
      = some 53500 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
