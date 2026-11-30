import TaxLaw.AcquiredIntangibles
import TaxLaw.PreferenceItems

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive ContractType264 where
  | lifeOrEndowment | ordinaryAnnuity | annuity72s | annuity72u
  deriving Repr, DecidableEq, ToJson, FromJson

inductive InsuredStatus where
  | corporatePercent (directStockBps voteBps : Nat)
  | noncorporatePercent (capitalBps profitsBps : Nat)
  | officer | directorOrEmployee | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson

def twentyPercentOwner : InsuredStatus → Bool
  | .corporatePercent a b | .noncorporatePercent a b => a ≥ 2000 || b ≥ 2000
  | _ => false

def ownershipKnown : InsuredStatus → Bool
  | .corporatePercent a b | .noncorporatePercent a b => a ≤ 10000 && b ≤ 10000
  | _ => true

/-- A full interest month at constant principal. Inputs give the
    published reference yield and the form of pre-1986 indebtedness.
    The key-person capacity is already allocated across all other
    loans on that individual and the controlled group. -/
structure LoanMonth where
  month : Nat
  principal : Nat
  paidCents : Nat
  availableKeyPrincipal : Nat := 50000
  referenceYearMonth : Nat := 0
  moodysBps : Nat := 0
  deriving Repr, ToJson, FromJson

structure PolicyCosts where
  purchased : Date
  issued : Date
  contractKind : ContractType264 := .lifeOrEndowment
  taxpayerBeneficiary : Bool := false
  premium : Nat := 0
  loanBuysOrCarries : Bool := false
  substantiallyPaidInFourYears : Bool := false
  substantialAdvanceAfter19540301 : Bool := false
  systematicBorrowing : Bool := false
  unfinancedPremiumsFirstSevenAfterReset : Nat := 0
  allAffectedAnnualAmounts : Nat := 0
  unforeseenSetback : Bool := false
  tradeOrBusinessLoan : Bool := false
  ownerWithIndividualInsured : Bool := false
  insured : InsuredStatus := .unrelated
  keyPersonsIncludingThisOne : Nat := 0
  totalOfficersAndEmployees : Nat := 0
  fixedRate : Bool := true
  variablePeriodMonths : Nat := 12
  months : List LoanMonth := []
  noninterestCarryingCents : Nat := 0
  rateAndControlledGroupAllocationsVerified : Bool
  deriving Repr, ToJson, FromJson

def policyInterest (p : PolicyCosts) := (p.months.map (·.paidCents)).sum

def referenceYieldMonth (p : PolicyCosts) (m : LoanMonth) :=
  let here := 12*2025+m.month-1
  let issued := basisMonth p.issued
  let i := if p.purchased.stamp > 19860620 then here else if p.fixedRate then basisMonth p.purchased
      else issued + ((here-issued)/p.variablePeriodMonths)*p.variablePeriodMonths - 3
  100*(i/12)+i%12+1

def allowedPolicyMonth (keyOnly : Bool) (m : LoanMonth) :=
  let covered := if keyOnly then min m.principal m.availableKeyPrincipal else m.principal
  let actual := DRD.ratio covered m.principal m.paidCents
  let ceiling := DRD.ratio m.moodysBps 1200 covered
  min actual ceiling

def policyFacts264 (q : PolicyCosts) : Overhead.Policy :=
  ⟨q.purchased.stamp,q.taxpayerBeneficiary,[ContractType264.annuity72s,.annuity72u].contains q.contractKind,
   q.premium,q.contractKind != .lifeOrEndowment,
   q.loanBuysOrCarries && (q.substantiallyPaidInFourYears || q.substantialAdvanceAfter19540301),
   q.loanBuysOrCarries && q.systematicBorrowing,q.unfinancedPremiumsFirstSevenAfterReset,
   q.allAffectedAnnualAmounts,q.unforeseenSetback || q.tradeOrBusinessLoan,
   policyInterest q,q.ownerWithIndividualInsured,
   q.keyPersonsIncludingThisOne > 0 && (q.insured == .officer || twentyPercentOwner q.insured),
   q.keyPersonsIncludingThisOne,q.totalOfficersAndEmployees,(q.months.map (allowedPolicyMonth true)).sum⟩

def carryingBar (p : Overhead.Policy) :=
  Overhead.singlePremium p || (p.acquired > 19630806 && p.systematicCashValueBorrowing && !Overhead.fourOfSeven p)

structure DirectInsuranceCosts where
  deniedPremium : Nat
  deniedInterestCents : Nat
  deniedCarryingCents : Nat
  deductibleCents : Nat
  deriving DecidableEq, Repr, ToJson

def directInsurance (q : PolicyCosts) : Option DirectInsuranceCosts := do
  let p := policyFacts264 q
  let bar := carryingBar p
  let grandfathered := q.ownerWithIndividualInsured && p.acquired ≤ 19860620
  let key := p.isEligibleOfficerOr20PctOwner && p.keyCount ≤ Overhead.keyLimit p.officersAndEmployees
  let yieldCap := !bar && (grandfathered || (q.ownerWithIndividualInsured && key))
  guard (q.rateAndControlledGroupAllocationsVerified && q.purchased.valid && q.issued.valid &&
    q.purchased.year ≤ 2025 && q.issued.year ≤ 2025 && ownershipKnown q.insured &&
    q.unfinancedPremiumsFirstSevenAfterReset ≤ 7 && q.variablePeriodMonths > 0 && q.variablePeriodMonths ≤ 12 &&
    (q.months.map (·.month)).Nodup &&
    q.months.all (fun m => 1 ≤ m.month && m.month ≤ 12 && m.principal > 0 &&
      202500+m.month ≥ q.purchased.stamp/100 && 202500+m.month ≥ q.issued.stamp/100 &&
      m.availableKeyPrincipal ≤ 50000 && (!yieldCap || m.referenceYearMonth == referenceYieldMonth q m)) &&
    (!p.systematicCashValueBorrowing || 100*q.allAffectedAnnualAmounts ≥ policyInterest q+q.noninterestCarryingCents))
  let oldExcess := if grandfathered then policyInterest q-(q.months.map (allowedPolicyMonth false)).sum else 0
  let premium := Overhead.premiumLoss p
  let interest := max oldExcess (Overhead.policyLoss p)
  let carrying := if bar then q.noninterestCarryingCents else 0
  let net := 100*(q.premium-premium)+(policyInterest q-interest)+(q.noninterestCarryingCents-carrying)
  return ⟨premium,interest,carrying,net⟩

structure CashReading where
  beforeSurrenderCharges : Nat
  reasonable : Bool
  statutoryReserve : Nat
  insurerLiability : Nat
  alternativeTreasuryValue : Option Nat
  debt : Nat
  businessBeneficiaryLimit : Option Nat
  deriving Repr, ToJson, FromJson

def cashMeasure (r : CashReading) :=
  if r.reasonable then r.beforeSurrenderCharges
  else r.alternativeTreasuryValue.getD (max r.statutoryReserve r.insurerLiability)

def netCashValue (r : CashReading) :=
  let v := cashMeasure r-r.debt
  min v (r.businessBeneficiaryLimit.getD v)

structure ContractValues where
  issuedOrReissued : Date
  heldByNaturalPerson : Bool
  separateBusinessBeneficiary : Bool
  soleProprietorOrEmployeeBeneficiary : Bool
  businessOwns : Bool
  statusWhenFirstCovered : InsuredStatus
  coversOnlyIndividual : Bool
  onlyAdditionalLifeIsSpouse : Bool
  annuity72u : Bool
  separatelyTreatedMasterPolicy : Bool
  equalIntervalValues : List CashReading
  deriving Repr, ToJson, FromJson

def insuredBusinessException (p : ContractValues) :=
  let owner := twentyPercentOwner p.statusWhenFirstCovered
  p.businessOwns && ((owner && (p.coversOnlyIndividual || p.onlyAdditionalLifeIsSpouse)) ||
    (p.coversOnlyIndividual && [InsuredStatus.officer,.directorOrEmployee].contains p.statusWhenFirstCovered))

def attributedContract (p : ContractValues) :=
  p.heldByNaturalPerson && p.separateBusinessBeneficiary && !p.soleProprietorOrEmployeeBeneficiary
def excludedCashValue (p : ContractValues) :=
  (p.heldByNaturalPerson && !attributedContract p) || p.annuity72u || insuredBusinessException p
def unborrowedAverage (p : ContractValues) :=
  if excludedCashValue p then 0 else
  DRD.ratio 1 p.equalIntervalValues.length (p.equalIntervalValues.map netCashValue).sum

/-- Interest is a single taxpayer's or controlled group's interest
    prior to §263A, including the direct loan above. Policy values
    exclude any subchapter L group member. -/
structure InsuranceAccount where
  policy : PolicyCosts
  otherOtherwiseAllowableInterestCents : Nat := 0
  separatelyDisallowed265Cents : Nat := 0
  debtWithDisallowedInterest264or265 : Nat := 0
  contracts : List ContractValues := []
  averageOtherAdjustedBases : Nat := 0
  subchapterL : Bool := false
  partnershipOrS : Bool := false
  fullBalancesAndDeductibilityVerified : Bool
  deriving Repr, ToJson, FromJson

structure InsuranceResult where
  direct : DirectInsuranceCosts
  interestBaseCents : Nat
  cashNumerator : Nat
  allUnborrowedValues : Nat
  adjustedAssetBase : Nat
  deniedOnOtherCashCents : Nat
  allowedCents : Nat
  deriving Repr, DecidableEq, ToJson

def insuranceDeduction (q : InsuranceAccount) : Option InsuranceResult := do
  let a ← directInsurance q.policy
  guard (q.fullBalancesAndDeductibilityVerified &&
    q.separatelyDisallowed265Cents ≤ q.otherOtherwiseAllowableInterestCents)
  let available := q.otherOtherwiseAllowableInterestCents-q.separatelyDisallowed265Cents
  let base := available+(policyInterest q.policy-a.deniedInterestCents)
  let contracts := if q.subchapterL then [] else q.contracts
  guard (contracts.all (fun c =>
    c.issuedOrReissued.valid && c.issuedOrReissued.year ≤ 2025 && ownershipKnown c.statusWhenFirstCovered &&
    (excludedCashValue c || (!c.equalIntervalValues.isEmpty &&
      c.equalIntervalValues.all (fun v => v.businessBeneficiaryLimit.isSome == attributedContract c)))))
  let all := (contracts.map unborrowedAverage).sum
  let post := ((contracts.filter (·.issuedOrReissued.stamp > 19970608)).map unborrowedAverage).sum
  let total := all + q.averageOtherAdjustedBases - q.debtWithDisallowedInterest264or265
  guard (post == 0 || base == 0 || post ≤ total)
  let denied := if post == 0 || base == 0 then 0 else DRD.ratio post total base
  return ⟨a,base,post,all,total,denied,a.deductibleCents+available-denied⟩

def borrowedPolicy (share : Nat) : PolicyCosts :=
  {purchased := ⟨2014,1,4⟩,issued := ⟨2014,1,4⟩,taxpayerBeneficiary := true,premium := 2000,
   ownerWithIndividualInsured := true,insured := .corporatePercent 0 share,
   keyPersonsIncludingThisOne := 5,totalOfficersAndEmployees := 57,rateAndControlledGroupAllocationsVerified := true,
   months := [⟨5,60000,40000,50000,202505,600⟩]}

def borrowingExample (share : Nat) : InsuranceAccount :=
  let contract := ContractValues.mk ⟨2002,4,15⟩ false false false true .unrelated true false false false
    [⟨75000,true,0,0,none,25000,none⟩]
  {policy := borrowedPolicy share,otherOtherwiseAllowableInterestCents := 975000,
   contracts := [contract],averageOtherAdjustedBases := 510000,debtWithDisallowedInterest264or265 := 60000,
   fullBalancesAndDeductibilityVerified := true}

theorem key_owner_yield_and_cash_value_limits :
    directInsurance (borrowedPolicy 2000) = some ⟨2000,15000,0,25000⟩ ∧
    directInsurance (borrowedPolicy 1999) = some ⟨2000,40000,0,0⟩ ∧
    (insuranceDeduction (borrowingExample 2000)).map
      (fun v => (v.adjustedAssetBase,v.cashNumerator,v.deniedOnOtherCashCents,v.allowedCents)) =
        some (500000,50000,100000,900000) :=
  by decide +kernel

theorem grandfathered_loan_still_has_yield_limit :
    let q := {borrowedPolicy 0 with
      purchased := ⟨1986,6,20⟩,issued := ⟨1986,6,20⟩,months := [⟨5,60000,40000,50000,198606,600⟩]}
    (directInsurance q).map (·.deniedInterestCents) = some 10000 ∧
    (directInsurance {q with purchased := ⟨1986,6,21⟩}).map (·.deniedInterestCents) = some 40000 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
