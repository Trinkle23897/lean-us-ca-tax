import TaxLaw.HsaPayments
import TaxLaw.Households

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- An increase by p/q of the original amount. Round the increase to
    the nearest $50. The published 2025 amounts govern the actual return. -/
def hsaIncrease (amount p q : Nat) := 50 * ((amount*p + 25*q) / (50*q))

theorem inflation_multiple (a p q : Nat) : hsaIncrease a p q % 50 = 0 := by
  simp [hsaIncrease]

structure HsaProcedure where
  contributionIndex : Bool
  baseAmount : Nat
  section1fIncreaseNumerator : Nat
  section1fIncreaseDenominator : Nat
  trusteeReportRequired : Bool
  planProviderReportRequired : Bool
  deriving Repr, ToJson, FromJson

def administrativeRows (p : HsaProcedure) : List (List (Norm Effect)) :=
  let valid := p.section1fIncreaseDenominator != 0 &&
    (if p.contributionIndex then [2250,4500] else [1000,2000,5000,10000]).contains p.baseAmount
  let increase := hsaIncrease p.baseAmount p.section1fIncreaseNumerator p.section1fIncreaseDenominator
  let amount := fun n => [clause valid False (Effect.dollars n)]
  let duty := fun (applicable : Bool) s => [clause applicable False (Effect.instruction s)]
  [amount (p.baseAmount+increase),
   amount p.baseAmount,
   duty valid "Use the modified §1(f)(3) COLA for the year the taxable year begins.",
   duty p.contributionIndex "Contribution amounts use 1997 as base year.",
   duty (!p.contributionIndex) "HDHP amounts use 2003 as base year.",
   [clause True True (.instruction "Direct primary care indexing after 2026 uses 2025 as base year.")],
   [clause True False (.instruction "Substitute March 31 for August 31 and publish by June 1 of the prior year.")],
   amount increase,
   duty true "Secretary may require reports.",
   duty p.trusteeReportRequired "Trustee reports contributions, distributions, returned excess and other required matters.",
   duty p.planProviderReportRequired "HDHP provider reports as required.",
   duty (p.trusteeReportRequired || p.planProviderReportRequired)
     "File with the Secretary and furnish to the beneficiary at the required times and in the required manner."]

structure HsaRecord where
  trust : HsaTrust
  contribution : ContributionYear
  monthBeingTested : HealthMonth
  directCare : PrimaryCare
  payment : AccountPayment
  inheritance : Option InheritedHsa
  procedure : HsaProcedure
  deriving Repr, ToJson, FromJson

inductive HealthQuery where
  | healthSavings (record : HsaRecord)
  deriving Repr, ToJson, FromJson

def hsaPlan : HealthQuery → Plan Effect
  | .healthSavings h => ⟨"US:223",
      contributionRows h.contribution (qualifiedTrust h.trust) ++ monthRows h.monthBeingTested h.directCare ++
      trustRows h.trust h.payment.costs ++ paymentRows h.trust h.payment h.inheritance ++
      administrativeRows h.procedure⟩

abbrev accountTestsRule := readPlan hsaPlan
theorem accountTests_cases (k : String) (x : HealthQuery) (v : Judgments Effect) :
    resolve (accountTestsRule k) x = some v ↔ permits (accountTestsRule k) x v :=
  prescribed_effect _ _ _

def decemberHsa : HsaRecord :=
  ⟨ordinaryTrust,onlyDecember ⟨2026,12,31⟩,regularMonth true,
   ⟨true,false,false,false,15000,false⟩,hsaWithdrawal,none,⟨true,2250,0,0,true,false⟩⟩

/-- Unmarried resident, a single established HSA and a 2025 payment.
    Exclude excess contributions, inherited accounts and prohibited transactions
    here. Their consequences and deadlines are reported in the paragraph query. -/
structure AccountHolder where
  owner : Personal.Input
  savings : HsaRecord
  interestEarned : Nat
  stateMedicalEligibleIn2025 : Nat
  ordinaryAccountAndDisjointFinalWages : Bool
  deriving Repr, ToJson, FromJson

def holderInput (r : AccountHolder) : Option Personal.Input := do
  let h := r.savings
  let c := h.contribution
  let p := h.payment
  let owner := r.owner
  guard (r.ordinaryAccountAndDisjointFinalWages && qualifiedTrust h.trust &&
    !h.trust.ubti511 && h.trust.deemedDistribution408e2Or4 == 0 &&
    consistentMonths c && paymentKnown p && p.received.year == 2025 && p.correctionPrincipal == 0 &&
    p.excessAcrossAccountsAfterPriorCorrections == 0 && !p.transferOfInterestUnder121DivorceInstrument &&
    (p.afterStatutoryMedicareAgeDate == (c.ageAtClose > 65) || c.ageAtClose == 65) &&
    !c.claimableByAnother && c.ageAtClose == owner.base.household.head.age &&
    c.joint.isNone && c.archerMSA == 0 && c.ira408d9 == 0 && h.inheritance.isNone &&
    owner.base.california.residence.source?.isNone && owner.hsa.isNone)
  let taxable := ordinaryInclusion p 0
  let account := { (forContribution c) with
    interestEarned := r.interestEarned
    distribution := usedMedically p + taxable
    usedForQualifiedExpenses := usedMedically p
    eligibleStateMedical := r.stateMedicalEligibleIn2025
    penaltyExceptionAmount := if noPenalty p then taxable else 0 }
  return {owner with hsa := some account}

structure HealthBill where
  deducted : Nat
  additional20Percent : Nat
  usTaxablePayment : Nat
  californiaEmployerAndInterest : Nat
  testingPeriodIncome : Nat
  testingPeriodTax : Nat
  usAGI : Int
  stateAGI : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving DecidableEq, Repr, ToJson

def hsaTaxes (r : AccountHolder) : Option HealthBill := do
  let inputs ← holderInput r
  let out ← (Personal.calculate inputs).toOption
  let s ← out.events.hsa
  let future := lastMonthCharge r.savings.contribution
  return ⟨s.deduction,s.additionalTax,s.includedDistributions,s.stateEarningsAndEmployer,
    future.1,future.2,out.federal.line.agi,out.california.worldAGI,
    out.federal.line.netTax,out.california.netTax,out.netTax⟩

def accountTaxRule (k : String) (q : AccountHolder) : Option (Resolution HealthBill) :=
  if k == "US:223" || k == "17215.4" then (hsaTaxes q).map fun r => .onlyWhen true r r else none
theorem accountTax_cases (k : String) (x : AccountHolder) (v : HealthBill) :
    resolve (accountTaxRule k) x = some v ↔ permits (accountTaxRule k) x v :=
  prescribed_effect _ _ _

def accountExample (disabled : Bool) : AccountHolder :=
  let r := Cases.baseline
  let h := r.base.household
  let owner := {r with base := {r.base with household := {h with head := {h.head with age := 55}}}}
  let q := decemberHsa
  let savings := {q with payment := {q.payment with afterDeathOr72m7Disability := disabled}}
  ⟨owner,savings,120,1400,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem insurance_reimbursement_and_disability :
    hsaTaxes (accountExample false) = some ⟨4800,120,600,620,4858,486,95800,100620,12651,5111,17762⟩ ∧
    hsaTaxes (accountExample true) = some ⟨4800,0,600,620,4858,486,95800,100620,12531,5111,17642⟩ := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
