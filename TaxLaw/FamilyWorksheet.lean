import TaxLaw.CreditReports
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual PersonalCredit

/-- Inputs for the amounts specifically allowed under §§24 and 32.
    Do not re-enter the disqualification, the counts, earned
    amounts for each credit, or the §32 amount for the §24 test. -/
structure Worksheet where
  filing : Filing
  period : Period
  possession : Possession
  head : Recipient
  spouse : Option Recipient
  members : List (Nat × ChildFacts)
  married7703a : Bool
  apart : Kin.LivingApart
  ageAndResidenceWithoutChild : Bool × Bool
  canBeClaimed : Bool
  childOfAnotherTaxpayer : Bool
  nra : Bool
  residentElection : Bool
  childHistory : Denied
  earnedHistory : Denied
  receipts : List Receipt
  investments : InvestmentIncome
  agi : Int
  exclusions911Then931Then933 : Nat × Nat × Nat
  section911 : Bool
  taxes : Taxes
  taxRoom : Nat
  factsAndEligibilityDependenciesResolved : Bool
  deriving Repr, FromJson, ToJson

def members (x : Worksheet) :=
  x.members.map fun (_,c) => roles c x.head.id (x.spouse.map Recipient.id)
def counted (rs : List Roles) (test : Roles → Bool) := (rs.filter test).length

def gateway (x : Worksheet) : Gate :=
  ⟨x.period,x.childOfAnotherTaxpayer,x.canBeClaimed,x.section911,x.nra,x.residentElection,
   x.married7703a,x.filing == .mfj,x.apart,counted (members x) (·.eligibleChild32),
   x.ageAndResidenceWithoutChild.1,x.ageAndResidenceWithoutChild.2,
   eitcFiler x.head.id (x.spouse.map Recipient.id),disallowed 2025 x.earnedHistory⟩

def qualifyingIncome (x : Worksheet) (f : ExcludedPay → Nat) : Int :=
  (x.receipts.map (taxablePay false)).sum + f x.head.pay + (x.spouse.map (fun s => f s.pay)).getD 0

def clearFor32 (x : Worksheet) :=
  filingEligible (gateway x) && disqualifying x.investments ≤ D.eicInvestmentLimit.toNat

def raw32 (x : Worksheet) := D.eicWorksheet (counted (members x) (·.countsInFederalTable))
    (x.filing == .mfj) (qualifyingIncome x ExcludedPay.eic) x.agi

def result32 (x : Worksheet) := if clearFor32 x then raw32 x else 0

def derive24 (x : Worksheet) : Calculation :=
  let people := members x
  let (a,b,c) := x.exclusions911Then931Then933
  ⟨x.filing,x.period,x.possession,disallowed 2025 x.childHistory,counted people (·.for24),
    counted people (·.forODC),x.agi,a,b,c,x.section911,x.taxRoom,
    qualifyingIncome x ExcludedPay.actc,x.taxes,(result32 x).toNat⟩

def coherent (x : Worksheet) :=
  x.factsAndEligibilityDependenciesResolved && validHistory x.childHistory && validHistory x.earnedHistory &&
  ((x.filing == .mfj) == x.spouse.isSome) &&
  (if x.filing == .mfj || x.filing == .mfs then x.married7703a
   else !x.married7703a || x.filing == .hoh) &&
  (!x.canBeClaimed || !x.members.any (fun (_,p) => p.dependent152)) &&
  (x.members.map Prod.fst).eraseDups.length == x.members.length &&
  x.members.all (fun (_,p) => (classify ⟨x.head.id,x.spouse.map Recipient.id,p⟩).toOption.isSome) &&
  !x.receipts.any (fun r => match r with | .taxableEmployee n s _ => s > n | _ => false)

structure FederalCredits where
  householdRoles : List Roles
  inEICDomain : Bool
  taxableAndElectedEarningsEICThen8812 : Int × Int
  investmentIncome : Nat
  refundableEIC : Int
  childAndOther : ChildLines
  deriving Repr, ToJson, DecidableEq

def evaluateCredits (x : Worksheet) : Except String FederalCredits := do
  if !coherent x then throw "Review dependency, sole claimant, status, workfare, disjoint amounts, identification, other eligibility and ordering"
  let c := derive24 x
  return ⟨members x,clearFor32 x,(qualifyingIncome x ExcludedPay.eic,c.earned8812),
    disqualifying x.investments,result32 x,←childTax c⟩

theorem worksheet_eligibility (x : Worksheet) :
    Rules.Clauses (filingEligible (gateway x)) (11950 < disqualifying x.investments)
      (some 0) (worksheetA (counted (members x) (·.countsInFederalTable))
        (x.filing == .mfj) (qualifyingIncome x ExcludedPay.eic) x.agi)
      (some 0) (some (result32 x)) := by
  have h : D.eicInvestmentLimit.toNat = 11950 := rfl
  rw [public_worksheet]
  simp [Rules.Clauses,result32,clearFor32,raw32,h]; grind

theorem once_only (x : Worksheet) :
    let c := derive24 x
    c.eitcAllowed = (result32 x).toNat ∧
      c.kidsCounted8812+c.othersCounted8812 ≤ x.members.length := by
  have counts (ps : List (Nat × ChildFacts)) :
      let rs := ps.map (fun (_,c) => roles c x.head.id (x.spouse.map Recipient.id))
      counted rs (·.for24)+counted rs (·.forODC) ≤ ps.length := by
    induction ps with
    | nil => simp [counted]
    | cons a ps ih =>
      obtain ⟨id,c⟩ := a
      have only := no_double_credit c x.head.id (x.spouse.map Recipient.id)
      dsimp only [counted] at *
      simp only [List.map_cons,List.length_cons,List.filter_cons]
      grind
  exact ⟨rfl,counts _⟩

def worksheetSample (proof : Bool) : Worksheet :=
  ⟨.hoh,.full,.none,⟨workId,{}⟩,none,[(1,(birthAndDeath proof).record)],
    false,.noException,(false,true),false,false,false,false,clear,clear,
    [.taxableEmployee 10000 0 true],⟨0,0,0,0,0,0,[]⟩,10000,(0,0,0),false,
    ⟨765,0,0,0,0,0⟩,0,true⟩

set_option maxRecDepth 100000 in
theorem reported_proof :
    (evaluateCredits (worksheetSample true)).toOption.map
      (fun r => (r.refundableEIC,r.childAndOther.refundableUnderCombinedUnusedCap)) = some (3409,1125) ∧
    (evaluateCredits (worksheetSample false)).toOption.map
      (fun r => (r.refundableEIC,r.childAndOther.refundableUnderCombinedUnusedCap)) = some (649,0) := by decide +kernel
end TaxLaw.FilingCredit
