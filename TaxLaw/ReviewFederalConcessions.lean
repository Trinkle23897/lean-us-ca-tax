import TaxLaw.ReviewFederalBasics
import TaxLaw.BelowMarketTransfers
import TaxLaw.IssueDiscount

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (LoanMarket loanToSibling actionableLoan testConcession)

/-- Here contract.exemptByRegulation records another listed §1.7872-5T(b)
    category before §1.7872-5T(a)(2) is tested. -/
structure LoanPositions where
  contract : LoanMarket
  borrowerApplied : Option Bool
  lenderApplied : Option Bool
  samePublicTerms : Bool
  customaryBusinessPractice : Bool
  structuredForTaxAvoidance : Bool
  deriving Repr, ToJson, FromJson

def publicTermsLoan (x : LoanPositions) :=
  let eligible := (x.samePublicTerms && x.customaryBusinessPractice) || x.contract.exemptByRegulation
  let avoidance := eligible && x.structuredForTaxAvoidance
  {x.contract with
    reason := if avoidance then .avoidance else x.contract.reason
    exemptByRegulation := !avoidance && eligible}

def consistentPositions (x : LoanPositions) : Findings :=
  let q := publicTermsLoan x
  withFact "Valid loan terms and origination date within the 2025 model" (testConcession q) fun v =>
    let applies := actionableLoan q false
    [test "§7872 applies for income tax on the supplied loan terms" applies,
     give (.units "Income-tax interest retransfer in 1/10000 dollars" v.incomeRetransferUnits)] ++
    withFact "Borrower's reported application of §7872" x.borrowerApplied fun b =>
    withFact "Lender's reported application of §7872" x.lenderApplied fun l =>
      [test "Parties agree on applicability" (b == l),
       test "Both positions agree with the calculation" (b == applies && l == applies)]

def siblingPositions : LoanPositions := ⟨loanToSibling 20000,some true,some true,false,false,false⟩

def loanConsistency : Rule :=
  rule (fun x : Option LoanPositions =>
    [give (.duty "Treasury prescribes necessary adjustments, consistent application by both parties and exemptions for classes with no significant federal tax effect")] ++
    withFact "Loan, any public offering and the two return positions" x consistentPositions)
    (some siblingPositions)

theorem public_offer_avoidance :
    let q := {siblingPositions with samePublicTerms := true,customaryBusinessPractice := true}
    actionableLoan (publicTermsLoan q) false = false ∧
    actionableLoan (publicTermsLoan {q with structuredForTaxAvoidance := true}) false = true :=
  by decide +kernel

theorem other_class_also_loses_exemption (q : LoanPositions)
    (h : q.contract.exemptByRegulation = true) (a : q.structuredForTaxAvoidance = true) :
    (publicTermsLoan q).exemptByRegulation = false ∧ (publicTermsLoan q).reason = .avoidance :=
  by simp [publicTermsLoan,h,a]

theorem both_positions_can_be_wrong :
    let x := {siblingPositions with borrowerApplied := some false, lenderApplied := some false}
    ((consistentPositions x).map judge)[2]? = some (.enacted (.finding "Parties agree on applicability" true)) ∧
    ((consistentPositions x).map judge)[3]? =
      some (.enacted (.finding "Both positions agree with the calculation" false)) :=
  by decide +kernel

/-- A split-dollar loan to an individual, originated and waived in 2025.
    Inputs cover the same period at the contractual and applicable rates. -/
structure SplitWaiver where
  made : Date
  waived : Date
  treatedAsDemandUnderParagraphH : Bool
  shortfallDeemedWaivedUnderH1iv : Bool
  statedInterestCents : Nat
  applicableFederalInterestCents : Nat
  paidInterestCents : Nat
  deriving Repr, ToJson, FromJson

def waivedBase (x : SplitWaiver) :=
  min x.statedInterestCents x.applicableFederalInterestCents - x.paidInterestCents

def charge2025 (x : SplitWaiver) :=
  if x.treatedAsDemandUnderParagraphH || x.shortfallDeemedWaivedUnderH1iv then 0
  else
    let days := civilDay x.waived - civilDay x.made
    let denominator := 36500 ^ days
    Markets.scaled (waivedBase x) (37 * (36507 ^ days - denominator)) (100 * denominator)

def waivedInterest (x : SplitWaiver) : Findings :=
  if !(x.made.valid2025 && x.waived.valid2025 && x.made.stamp ≤ x.waived.stamp) then
    [give (.missing "2025 individual split-dollar waiver dates, or rates and accruals for other years")]
  else
    let interest := waivedBase x
    let charge := charge2025 x
    [give (.date x.waived),give (.units "Deemed interest payment in cents" interest),
     give (.units "Deferral charge to nearest cent" charge),
     give (.units "Deemed retransfer to borrower in cents" (interest + charge))]

def interestWaiver : Rule :=
  rule (fun x : Option SplitWaiver =>
    [give (.duty "Treasury adjusts treatment as necessary where variable, conditional or waived interest, a transfer of interests, or other circumstances frustrate §7872"),
     give (.reference "26 CFR 1.7872-15(h) for a split-dollar waiver")] ++
    withFact "One individual's 2025 split-dollar loan and accrued interest waived or deemed waived" x waivedInterest)
    (some ⟨⟨2025,1,1⟩,⟨2025,4,1⟩,false,false,14000,11000,3000⟩)

theorem capped_waiver_and_exceptions (x : SplitWaiver) :
    waivedBase x ≤ x.applicableFederalInterestCents ∧
    waivedBase x ≤ x.statedInterestCents ∧
    charge2025 {x with treatedAsDemandUnderParagraphH := true} = 0 ∧
    charge2025 {x with shortfallDeemedWaivedUnderH1iv := true} = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold waivedBase
    omega
  · unfold waivedBase
    omega
  · simp [charge2025]
  · simp [charge2025]

end TaxLaw.ReviewFederal
