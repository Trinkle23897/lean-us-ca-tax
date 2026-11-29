import TaxLaw.Publishers

namespace TaxLaw.Accounts
open SourceReading Lean

/-- Fraction of a month. Exactly one half is discarded. -/
def counted (elapsed size : Nat) := if 2*elapsed > size then 1 else 0
def partialMonth : Article "CA:24679" :=
  ⟨direct (fun q : Nat × Nat => q.1 < q.2) (fun q => counted q.1 q.2)⟩

inductive Injury where | patent | contract | fiduciary | antitrust
  deriving DecidableEq, Repr, ToJson, FromJson

structure Claim where
  injury : Injury
  awardNotSettlement : Bool
  USPatentCompensation : Bool
  civilAction : Bool
  corporation : Bool
  underClayton4 : Bool
  awardOrSettlementDay : Nat
  realizedDay : Nat
  taxableYearEnd : Nat
  awardWhole : Nat
  lostIncomeOfPriorYears : Nat
  actualOperationIncome : Nat
  deriving Repr, ToJson, FromJson

def eligibleClaim (c : Claim) :=
  c.civilAction && match c.injury with
    | .patent => c.USPatentCompensation && c.awardNotSettlement
    | .contract | .fiduciary => c.corporation && c.awardNotSettlement && c.awardWhole ≥ 3000
    | .antitrust => c.corporation && c.underClayton4 &&
        min c.taxableYearEnd (min c.awardOrSettlementDay c.realizedDay) > 19610623

structure AnnualIncrease where
  year : Nat
  months : Nat
  includedInAlternative : Nat
  attributableIncrease : Nat
  deriving Repr, ToJson, FromJson

structure Litigation where
  facts : Claim
  prior : List AnnualIncrease
  currentAttributableTax : Nat
  creditsDepletionAndDepreciationAndReconstructionReviewed : Bool
  deriving Repr, ToJson, FromJson

def breach (c : Claim) := c.injury == .contract || c.injury == .fiduciary
def disputed (c : Claim) :=
  if breach c then c.lostIncomeOfPriorYears else c.awardWhole

def spreadClaim (x : Litigation) :=
  let shares := (x.prior.map AnnualIncrease.includedInAlternative).sum
  let whole := (x.prior.map AnnualIncrease.months).sum
  let years := x.prior.map AnnualIncrease.year
  let c := x.facts
  !x.prior.isEmpty && years.eraseDups.length == years.length &&
    shares == disputed c && c.actualOperationIncome ≤ c.lostIncomeOfPriorYears &&
    c.lostIncomeOfPriorYears ≤ c.awardWhole &&
    x.prior.all (fun r => if breach c then r.year < c.taxableYearEnd/10000
      else r.year ≤ c.taxableYearEnd/10000 && 1 ≤ r.months && r.months ≤ 12 &&
        r.includedInAlternative * whole == shares * r.months)

def capAward (p : Litigation) :=
  if eligibleClaim p.facts then
    min p.currentAttributableTax (p.prior.map AnnualIncrease.attributableIncrease).sum
  else p.currentAttributableTax

def awardRule (group : Claim → Bool) :=
  direct (fun p : Litigation => group p.facts && eligibleClaim p.facts && spreadClaim p) capAward

def patents : Article "CA:24675" := ⟨awardRule (·.injury == .patent)⟩
def contractClaim : Article "CA:24677" := ⟨awardRule breach⟩
def clayton : Article "CA:24678" := ⟨awardRule (·.injury == .antitrust)⟩

theorem not_higher (c : Litigation) : capAward c ≤ c.currentAttributableTax := by
  unfold capAward; split <;> omega

structure Settlement where
  applies : Bool
  capOnAmount : Nat
  propertyOperationLimit : Nat
  collectible : Nat
  reduction : Nat
  deriving Repr, ToJson, DecidableEq

def litigation (q : Litigation) : Except String Settlement := do
  let c := q.facts
  let e := eligibleClaim c
  let valid := fun n => (California.Date.mk (n/10000) (n/100%100) (n%100)).valid
  if !q.creditsDepletionAndDepreciationAndReconstructionReviewed ||
    !valid c.awardOrSettlementDay || !valid c.realizedDay ||
    c.taxableYearEnd != 20251231 || !(c.awardOrSettlementDay ≤ c.realizedDay &&
     20250101 ≤ c.realizedDay && c.realizedDay ≤ c.taxableYearEnd) ||
    (e && !spreadClaim q) then
    throw "Need independently reconstructed returns, eligibility, attributable income and authorized amounts for each period"
  return ⟨e,if e then disputed c else 0,if e && breach c then c.actualOperationIncome else 0,
    capAward q,q.currentAttributableTax - capAward q⟩

def damages (a : Nat) (award := true) : Litigation :=
  ⟨⟨.contract,award,false,true,true,false,20250307,20250402,20251231,a,2500,500⟩,
   [⟨2023,0,800,32⟩,⟨2024,0,1700,65⟩],221,true⟩

theorem claim_floor :
    capAward (damages 2999) = 221 ∧ capAward (damages 3000) = 97 ∧
    capAward (damages 3000 false) = 221 ∧ counted 15 30 = 0 := by decide +kernel

structure ContractPrice where
  moreThanOneYear : Bool
  priceKnownAtMost3000 : Bool
  otherPricing1273or4 : Bool
  patentContingent : Bool
  purchaser163b : Bool
  salesPaymentsAfterSixMonths : Nat
  presentValueCoveredPaymentsPlusInterest : Nat
  landWithinFamily : Bool
  nonresidentAlien : Bool
  samePairPriorYearToDate : Nat
  priceNow : Nat

def missingInterest (p : ContractPrice) :=
  let use := p.moreThanOneYear && !p.priceKnownAtMost3000 && !p.otherPricing1273or4 &&
    !p.patentContingent && !p.purchaser163b
  let limitedPrice := if p.landWithinFamily && !p.nonresidentAlien then
    min p.priceNow (500000-p.samePairPriorYearToDate) else 0
  if use then (p.salesPaymentsAfterSixMonths-p.presentValueCoveredPaymentsPlusInterest,limitedPrice)
  else (0,0)

def implied : Article "US:483" :=
  ⟨direct (fun _ => true) missingInterest⟩

theorem no_cap_foreign (p : ContractPrice) (f : p.nonresidentAlien) :
    (missingInterest p).2 = 0 := by
  simp [missingInterest,f]; split <;> rfl

end TaxLaw.Accounts
