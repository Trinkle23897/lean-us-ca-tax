import TaxLaw.ResidenceDeductions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure CitizenService where
  domesticParent : Bool
  agreement3121l : Bool
  usCitizenEmployedByForeignSubsidiary : Bool
  paymentsForServicesThisYear : Nat
  compensatedCurrentAmount : Nat
  recoveryReceivedOfEarlierDeductions : Nat
  deriving Repr, ToJson, FromJson

def serviceRows (x : CitizenService) : List EstimateLine :=
  let covered := x.domesticParent && x.agreement3121l && x.usCitizenEmployedByForeignSubsidiary
  [[clause (covered && x.paymentsForServicesThisYear > 0)
      (x.paymentsForServicesThisYear ≤ x.compensatedCurrentAmount)
      (.dollars (x.paymentsForServicesThisYear-x.compensatedCurrentAmount)),
    clause (x.recoveryReceivedOfEarlierDeductions > 0) False
      (.instruction "Include the recovery of a prior §176 deduction in receipt-year gross income."),
    clause (x.recoveryReceivedOfEarlierDeductions > 0) False (.dollars x.recoveryReceivedOfEarlierDeductions)]]

structure AcquiredLease where
  lesseeQualifiesToRecoverAcquisitionCost : Bool
  totalCost : Nat
  costForRemainingTerm : Nat
  firmMonths : Nat
  optionalExtensions : Nat
  otherExpectedExtensionMonths : Nat
  deriving Repr, ToJson, FromJson

def recoveryMonths (x : AcquiredLease) :=
  if 4*x.costForRemainingTerm < 3*x.totalCost then
    x.firmMonths + x.optionalExtensions + x.otherExpectedExtensionMonths
  else x.firmMonths

def leaseRows (x : AcquiredLease) : List EstimateLine :=
  let eligible := x.lesseeQualifiesToRecoverAcquisitionCost && x.totalCost > 0 &&
    x.costForRemainingTerm ≤ x.totalCost && x.firmMonths > 0
  [numbers eligible (recoveryMonths x) ++
     taxUnless eligible (4*x.costForRemainingTerm ≥ 3*x.totalCost)
       "Include renewal options and all other reasonably expected extension periods.",
   numbers eligible x.firmMonths ++ taxLine eligible "Remove lessee options from the acquisition-date term."]

theorem at_lease_threshold (x : AcquiredLease) (h : 4*x.costForRemainingTerm = 3*x.totalCost) :
    recoveryMonths x = x.firmMonths := by simp [recoveryMonths,h]

inductive CivilInjury where
  | usPatent | contractOrFiduciaryBreach | businessOrPropertyClayton4 | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure InjuryYear where
  overlapsInjuryPeriod : Bool
  loss172 : Nat
  injuryInYear : Nat
  totalAlreadyUsedUnder172 : Nat
  deriving Repr, ToJson, FromJson

def injuryPart (y : InjuryYear) :=
  if y.overlapsInjuryPeriod then min y.loss172 y.injuryInYear else 0
def takenForInjury (y : InjuryYear) :=
  min (injuryPart y) (y.totalAlreadyUsedUnder172 - (y.loss172 - injuryPart y))

theorem other_losses_used_first (y : InjuryYear) :
    takenForInjury y ≤ injuryPart y ∧
    (y.totalAlreadyUsedUnder172 ≤ y.loss172 - injuryPart y → takenForInjury y = 0) := by
  unfold takenForInjury
  omega

structure CivilRecovery where
  injury : CivilInjury
  includedAwardOrSettlementThisYear : Nat
  costsSecuringAwardThisYear : Nat
  separateLossYears : List InjuryYear
  previous186 : Nat
  injuryCarryToCurrentYear : Nat
  expiredUnrecovered : Nat
  deriving Repr, ToJson, FromJson

def attributedLoss (x : CivilRecovery) := (x.separateLossYears.map injuryPart).sum
def alreadyUsed (x : CivilRecovery) := (x.separateLossYears.map takenForInjury).sum
def uncompensatedLoss (x : CivilRecovery) := attributedLoss x - (alreadyUsed x + x.previous186)
def proceeds186 (x : CivilRecovery) := x.includedAwardOrSettlementThisYear-x.costsSecuringAwardThisYear
def recoveryOffset (x : CivilRecovery) := min (proceeds186 x) (uncompensatedLoss x)
def carryReduction (x : CivilRecovery) :=
  min x.injuryCarryToCurrentYear (recoveryOffset x - x.expiredUnrecovered)

def recoveryRows (x : CivilRecovery) : List EstimateLine :=
  let covered := x.injury != .other
  let known := x.expiredUnrecovered + x.injuryCarryToCurrentYear ≤ uncompensatedLoss x &&
    alreadyUsed x + x.previous186 ≤ attributedLoss x &&
    x.separateLossYears.all (fun y => y.totalAlreadyUsedUnder172 ≤ y.loss172)
  let active := covered && known && 0 < x.includedAwardOrSettlementThisYear
  let charge := active && x.injuryCarryToCurrentYear > 0
  let patent := x.injury == .usPatent
  let breach := x.injury == .contractOrFiduciaryBreach
  let competition := x.injury == .businessOrPropertyClayton4
  [baseLine active (recoveryOffset x) ++ missingEstimate (covered && !known)
     "Reconcile prior recoveries, prior §172 use, expired losses and the current carryover.",
   baseLine active (proceeds186 x),baseLine active (uncompensatedLoss x),
   taxLine covered "Compensable injury.",taxLine patent "U.S. patent infringement.",
   taxLine breach "Contract or fiduciary violation.",taxLine competition "Actionable antitrust injury.",
   baseLine active (proceeds186 x),baseLine active (uncompensatedLoss x),
   baseLine covered (attributedLoss x),baseLine covered (alreadyUsed x+x.previous186),
   baseLine covered (alreadyUsed x),baseLine covered x.previous186,
   taxLine covered "Use all years overlapping the applicable injury period.",
   taxLine patent "Use the infringement period.",taxLine breach "Use the period of lost receipts or accruals.",
   taxLine competition "Use the period the injury was sustained.",
   taxLine covered "Keep year-specific, separately ordered losses.",
   baseLine covered (attributedLoss x),baseLine covered (alreadyUsed x) ++
     taxLine covered "Exhaust the other portion of each loss first.",
   baseLine charge (carryReduction x) ++ baseLine charge (x.injuryCarryToCurrentYear-carryReduction x),
   baseLine charge (recoveryOffset x),baseLine charge x.expiredUnrecovered]

def sampleInjury : CivilRecovery := ⟨.usPatent,8000,1000,[⟨true,25000,17500,9000⟩],2500,12000,1500⟩

theorem recoveries_and_expired_carry :
    alreadyUsed sampleInjury = 1500 ∧ uncompensatedLoss sampleInjury = 13500 ∧
    recoveryOffset sampleInjury = 7000 ∧ carryReduction sampleInjury = 5500 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
