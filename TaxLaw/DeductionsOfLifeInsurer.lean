import TaxLaw.DividendsOfLifeCarrier

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers

-- Ordinary calendar-year 2025 insurer. The general expense ledger
-- excludes gifts and includes interest under review. Dividends in
-- the gross ledger are before §805. No §250, NOL, capital carrybacks,
-- §1059 differences or deduction timing adjustments beyond these entries.
structure DomesticLifeYear where
  beforeSpecialDeductions : LifeCase
  premiums : GrossLifePremiums
  holder : HolderDividend
  stock : CarrierStock
  assumedByOthersExceptIndemnity : Nat
  interestOn807Items : Nat
  eligibleOrdinaryGifts : Nat
  ordinaryLimitsAndLossComputationChecked : Bool
  deriving Repr, FromJson, ToJson

structure DomesticLifeBill where
  statement : LifeBill
  policyholderDeduction : Nat
  nonDividendClaims : Nat
  charityBaseCents : Nat
  charityCents : Nat
  beforeLimitedDividendCents : Int
  lossWaivesDividendCap : Bool
  grossOrdinaryDeductionCents : Nat
  ordinaryDeductionCents : Nat
  fullDeductionCents : Nat
  deriving Repr, DecidableEq, ToJson

def lifeYearTax (x : DomesticLifeYear) : Option DomesticLifeBill := do
  let q := x.beforeSpecialDeductions
  let b := q.lifeBook
  let s := x.stock
  let a := q.acquisitionBeforeState
  guard (x.ordinaryLimitsAndLossComputationChecked && premiumBookMatches x.premiums b &&
    holderDataValid x.holder && carrierStockValid s && !s.domesticToForeignButFor1504b3 &&
    s.fullyQualifying243Or245b+s.eligibleOrdinary50+s.eligibleOrdinary65 ≤ b.otherIncludibleIncome &&
    b.fullyAllowedDRD == 0 && b.otherwiseAllowedDRDSubjectToShare == 0 &&
    x.assumedByOthersExceptIndemnity ≤ b.claimsAndAccruedLossesPlusTransfers &&
    100*x.interestOn807Items ≤ a.generalDeductionsCents &&
    grossHolderDividend x.holder == b.benefits.policyholderDistributionsPaidOrAccrued &&
    reinvestedByHolder x.holder == returnedAsPremium b.benefits)
  let costs := {a with generalDeductionsCents := a.generalDeductionsCents-100*x.interestOn807Items}
  let first ← (lifeTax {q with acquisitionBeforeState := costs}).toOption
  -- In this branch §848 capitalization does not absorb the gift.
  guard (x.eligibleOrdinaryGifts == 0 ||
    first.acquisition.netRequiredCents.toNat ≤ first.acquisition.capitalizedCents+a.priorUnusedNegativeCents)
  let policy := grossHolderDividend x.holder-legacyReduction x.holder
  let basic := first.deductionsCents - 100*legacyReduction x.holder
  let giftBase := (first.grossIncomeCents-basic+100*policy).toNat
  let gift := min (100*x.eligibleOrdinaryGifts) (giftBase/10)
  let full := insurerFullCents s
  let nominal := DRD.Deductions.mk (65*s.eligibleOrdinary65) (50*s.eligibleOrdinary50) 0
  let income := first.grossIncomeCents-basic-gift-full
  let loss := decide (income < (insurerProratedCents s nominal : Int))
  let limitBase := income-100*subjectToCompanyShare s
  let d := DRD.limit ⟨limitBase,100*(s.eligibleOrdinary65+subjectToCompanyShare s),
    nominal.large,nominal.small,0,loss⟩
  let ordinary := insurerProratedCents s d
  let total := basic+gift+full+ordinary
  let taxable := (first.grossIncomeCents-total).toNat
  let tax := usCents taxable
  let acquisition := {first.acquisition with totalDeductibleCents := first.acquisition.totalDeductibleCents+gift}
  let result := {first with
    acquisition := acquisition,deductionsCents := total,taxableUSCents := taxable,
    federalCents := tax,combinedCents := tax+first.state.combinedCents}
  return ⟨result,policy,b.claimsAndAccruedLossesPlusTransfers-x.assumedByOthersExceptIndemnity,
    giftBase,gift,limitBase,loss,d.large+d.small,ordinary,full⟩

def reportedLifeCents (r : Option DomesticLifeBill) (f : DomesticLifeBill → Nat) :=
  centsIf r.isSome ((r.map f).getD 0)
def lifeYearReview (r : Option DomesticLifeBill) :=
  reviewIf r.isNone "Resolve insurer classification, disjoint premiums and policyholder benefits, nominal dividend tiers, method and capitalization."
def lifeBaseRows (x : DomesticLifeYear) : List Finding :=
  let r := lifeYearTax x
  [reportedLifeCents r (·.statement.federalCents) ++ lifeYearReview r,
   reportedLifeCents r (·.statement.taxableUSCents),
   insuranceAmount r.isSome (((r.map (·.statement.grossIncomeCents)).getD 0 : Rat)/100),
   reportedLifeCents r (·.statement.deductionsCents)]
def lifeReferralRows (x : DomesticLifeYear) : List Finding :=
  let r := lifeYearTax x
  [reportedLifeCents r (·.statement.deductionsCents) ++ lifeYearReview r]
def companyShareRows (year : Nat) : List Finding :=
  [ratioIf (year ≥ 2018) 7 10,ratioIf (year ≥ 2018) 3 10]

def lifeCostRows (x : DomesticLifeYear) : List Finding :=
  let r := lifeYearTax x
  let cents := reportedLifeCents r
  let ok := r.isSome
  let say := instructionIf ok
  let d := cents (fun z => z.fullDeductionCents+z.ordinaryDeductionCents)
  let reimbursement := amountIf ok x.beforeSpecialDeductions.lifeBook.benefits.reinsurerReimbursementsDueToOtherInsurer
  [cents (·.statement.deductionsCents) ++ lifeYearReview r,
   optionalAmount (r.map (·.nonDividendClaims)),cents (·.statement.reserveIncreaseCents),
   optionalAmount (r.map (·.policyholderDeduction)),d,cents (·.fullDeductionCents),cents (·.ordinaryDeductionCents),
   cents (·.grossOrdinaryDeductionCents),say "Exclude the §172 deduction from the dividend limit base.",
   say "Exclude deductions under §§243(a)(1) and 245.",say "Exclude capital loss carrybacks under §1212(a)(1).",
   instructionIf (r.any (·.lossWaivesDividendCap)) "A loss from operations removes this limit."] ++
  lifeDividendDetails x.stock (carrierStockValid x.stock) ++
  [instructionIf true "Paragraph (5) repealed.",amountIf ok x.assumedByOthersExceptIndemnity,
   reimbursement,say "Dividends on reinsured policies paid or accrued by the other insurer.",reimbursement,
   cents (·.statement.acquisition.totalDeductibleCents),say "Deduct direct policyholder dividends only under paragraph (3).",
   say "Apply the special expense limitations.",amountIf ok x.interestOn807Items ++
     say "Disallow §163 interest on reserve items under §807(c).",
   cents (·.charityCents),cents (·.charityBaseCents) ++ ratioIf ok 1 10,
   amountIf ok x.eligibleOrdinaryGifts,optionalAmount (r.map (·.policyholderDeduction)) ++ d,
   say "Exclude §172 loss carrybacks from the contribution limit.",say "Exclude capital loss carrybacks.",
   instructionIf (x.eligibleOrdinaryGifts > 0) "Reconcile charitable and net operating loss carryovers under the special rule.",
   say "Disapply the stand-alone §171 deduction.",say "Determine amortization under §811(b).",
   say "Limit §§243 and 245 to the deductions authorized by subsection (a)(4)."]
end TaxLaw.CorporateEarningsLaw
