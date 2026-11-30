import TaxLaw.DividendDeductionScreens

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (clause)

-- One cash or disjoint property tranche, split for partial dispositions.
-- Income ceilings are the amounts remaining after other contributions.
-- For a trust inclusion specify the deduction actually attributable to
-- this property (including any adjustments to the receipt-year return).
structure AnnualChoice where
  yearIndex : Nat
  madeOnReturnOrAmendmentOrSupplement : Bool
  revokedOnTimelyAmendmentOrSupplement : Bool
  deriving Repr, FromJson, ToJson
def chosen (x : AnnualChoice) (year : Nat) :=
  x.yearIndex == year && x.madeOnReturnOrAmendmentOrSupplement && !x.revokedOnTimelyAmendmentOrSupplement

structure TrustContribution where
  nativeAndSettlement646h : Bool
  violatesANCSA39 : Bool
  companyElection : AnnualChoice
  contributionYear : Nat
  receiptYear : Nat
  cash : Option Nat
  assetBasis : Nat
  assetFMV : Nat
  daysPreviouslyHeld : Nat
  priorAnnualCeilingsEarliestFirst : List Nat
  currentIncomeWithout247 : Nat
  deductionAttributableForTrust : Nat
  trustElection : AnnualChoice
  identifiedParticularly : Bool
  returnFiled : Date
  disposedInYear : Option Nat
  realizedSaleGainOrLoss : Int
  additionalTaxAndInterest : Nat
  proposedAssessmentOrSuit : Option Date
  deriving Repr, FromJson, ToJson
def deductibleTrust (t : TrustContribution) :=
  t.nativeAndSettlement646h && !t.violatesANCSA39 && chosen t.companyElection t.contributionYear
def trustBasis (t : TrustContribution) := min t.assetBasis t.assetFMV
def trustAmount (t : TrustContribution) := t.cash.getD (trustBasis t)
def priorAllowances (t : TrustContribution) :=
  min (trustAmount t) (t.priorAnnualCeilingsEarliestFirst.take 16).sum
def trustDeduction (t : TrustContribution) : Nat × Nat :=
  if !deductibleTrust t then (0,0)
  else DRD.alaska ⟨true,t.cash.getD 0,if t.cash.isSome then 0 else t.assetBasis,
    t.assetFMV,t.currentIncomeWithout247,t.priorAnnualCeilingsEarliestFirst.length,priorAllowances t⟩
def deferred247 (t : TrustContribution) :=
  deductibleTrust t && t.cash.isNone && t.identifiedParticularly && chosen t.trustElection t.receiptYear
def earlyDisposal (t : TrustContribution) :=
  deferred247 t && t.disposedInYear == some (t.receiptYear+1)
def trustIncomeYear (t : TrustContribution) :=
  if !deductibleTrust t then none
  else if deferred247 t && !earlyDisposal t then t.disposedInYear
  else some t.receiptYear
def fourYears247 (t : TrustContribution) := {t.returnFiled with year := t.returnFiled.year+4}
def assessment247 (t : TrustContribution) :=
  t.returnFiled.valid && (fourYears247 t).valid &&
    t.proposedAssessmentOrSuit.any (fun x => x.valid && t.returnFiled.stamp ≤ x.stamp &&
      x.stamp ≤ (fourYears247 t).stamp)
def validTrust (t : TrustContribution) :=
  t.receiptYear ≥ t.contributionYear && t.disposedInYear.all (· ≥ t.receiptYear) &&
    t.deductionAttributableForTrust ≤ trustAmount t &&
    (!deferred247 t || (t.returnFiled.valid && (fourYears247 t).valid)) &&
    t.proposedAssessmentOrSuit.all (·.valid)

theorem alaska_expiry (t : TrustContribution) (h : t.priorAnnualCeilingsEarliestFirst.length > 15) :
    trustDeduction t = (0,0) := by
  have l : ¬t.priorAnnualCeilingsEarliestFirst.length < 15 := by omega
  simp [trustDeduction,DRD.alaska,Nat.not_le.mpr h,l]
theorem trust_amends_first_year (t : TrustContribution) (e : earlyDisposal t) :
    trustIncomeYear t = some t.receiptYear := by
  have d : deductibleTrust t := by simp [earlyDisposal,deferred247] at e; grind
  simp [trustIncomeYear,e,d]

def contributedProperty : TrustContribution :=
  ⟨true,false,⟨2024,true,false⟩,2024,2024,none,3000,2000,700,[1200],800,2000,
    ⟨2024,true,false⟩,true,⟨2025,3,1⟩,some 2025,-500,220,some ⟨2029,3,1⟩⟩
theorem disposition_year_and_deadline :
    let t := contributedProperty
    validTrust t ∧ trustDeduction t = (800,0) ∧ trustIncomeYear t = some 2024 ∧
    trustIncomeYear {t with disposedInYear := some 2026} = some 2026 ∧
    assessment247 t ∧ ¬assessment247 {t with proposedAssessmentOrSuit := some ⟨2029,3,2⟩} :=
  by decide +kernel

def alaskaRows (t : TrustContribution) : List Finding :=
  let ok := validTrust t
  let applied := ok && deductibleTrust t
  let property := applied && t.cash.isNone
  let claimed := property && t.deductionAttributableForTrust > 0
  let elected := ok && deferred247 t
  let early := ok && earlyDisposal t
  let later := elected && t.disposedInYear.isSome && !early
  let (used, remainder) := trustDeduction t
  let inclusion := t.deductionAttributableForTrust
  [[clause (ok ∧ t.nativeAndSettlement646h ∧ chosen t.companyElection t.contributionYear)
      t.violatesANCSA39 (.dollars used),
    clause (¬ok) False (.review "Verify tax years, election filing date, amount allocated to the receipt-year return and partial dispositions.")],
   amountIf applied (trustAmount t), amountIf (applied && t.cash.isSome) (trustAmount t),
   amountIf property (trustBasis t), amountIf property t.assetBasis, amountIf property t.assetFMV,
   amountIf applied used, amountIf applied remainder,
   instructionIf t.nativeAndSettlement646h "Native corporation and Settlement Trust under §646(h).",
   instructionIf (chosen t.companyElection t.contributionYear) "Annual election covers the contribution year.",
   instructionIf t.companyElection.revokedOnTimelyAmendmentOrSupplement "Revoke the annual election.",
   amountIf applied used, amountIf claimed 0,
   amountIf (applied && (!elected || early)) inclusion,
   [clause property False (.days t.daysPreviouslyHeld)],
   amountIf claimed (trustBasis t), amountIf claimed t.assetBasis, amountIf claimed t.assetFMV,
   amountIf t.violatesANCSA39 0,
   amountIf (elected && !early) inclusion,
   -- Form 1041-N line 4 reports the deferred amount and Schedule D
   -- reports the gain or loss computed using the ordinary basis.
   balanceIf later (inclusion+t.realizedSaleGainOrLoss),
   amountIf later inclusion, balanceIf later t.realizedSaleGainOrLoss,
   instructionIf elected "Elect for this identified noncash property in the receipt year.",
   instructionIf t.trustElection.revokedOnTimelyAmendmentOrSupplement "Revoke the annual property election.",
   instructionIf early "Disposition in the immediately following trust taxable year.",
   instructionIf early "Recompute as if the trust had made no deferral election.",
   amountIf early inclusion, shareIf early (11*t.additionalTaxAndInterest) 10,
   [clause early False (.date (fourYears247 t)),
    clause (early ∧ assessment247 t) False (.instruction "Assessment or suit within the special four-year period.")]]
end TaxLaw.CorporateEarningsLaw
