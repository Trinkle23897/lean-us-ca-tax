import TaxLaw.LoanRounding
import TaxLaw.TraditionalContributionYears
import TaxLaw.ShareLeasesAndFutureInterests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TaxCode.Individual (Filing)

structure Housing216 where
  -- Company amounts after removal of qualified governmental holdings.
  held : Dwelling.Stock
  relatesToBuilding : Bool := false
  relatesToLand : Bool := false
  allocatedAllUnitsAttributableCosts : Bool := false
  electionThisYear : Bool := false
  requestedRevocation : Bool := false
  consent : Bool := false
  excludedGovernmentShares : Nat := 0
  approvalRequired : Bool := false
  acquiredByLaw : Bool := false
  nonIndividual : Bool := false
  originalSeller : Bool := false
  fromCorporationWithinYear : Bool := false
  deriving Repr, ToJson, FromJson

def lines216 (p : Housing216) : List EstimateLine :=
  let s := p.held
  let elect := Dwelling.election p.electionThisYear s.electionInForce p.requestedRevocation p.consent
  let right := Dwelling.qualifyingRight s.company.everyStockholderHasDwellingRight p.approvalRequired
    p.acquiredByLaw p.nonIndividual (p.originalSeller && p.fromCorporationWithinYear)
  let interest := p.relatesToBuilding || p.relatesToLand
  let q := {s with
    company:={s.company with everyStockholderHasDwellingRight:=right}
    interest163Eligible:=if interest then s.interest163Eligible else 0
    separateInterest? := if interest then s.separateInterest? else none
    electionInForce:=elect && p.allocatedAllUnitsAttributableCosts}
  let c := q.company
  let decision := CompanyGroupLaw.housingAllocation q
  let v := decision.getD none
  let f := fun (h : Dwelling.Entitlement → Nat) => knownDollars (v.map h)
  let t := metTest
  let gross := c.gross>0 && 4*c.gross≤5*c.grossFromTenants
  let area := c.minimumResidentialOrAncillaryBpsAllYear≥8000
  let spent := c.spent>0 && 9*c.spent≤10*c.forTenantProperty
  [f (·.jointCeilingBeforeOtherLimits) ++ missingEstimate decision.isNone "Check payments and outstanding shares.",
   f (·.taxPortion),f (·.interestPortion),t p.relatesToBuilding,t p.relatesToLand,t v.isSome,
   t (Dwelling.tenantCorporation c),t (c.classes==1),t right,t c.onlyEarningsUntilLiquidation,
   t (gross || area || spent),t gross,t area,t spent,t (v.isSome && s.paidUpAccepted),
   rateAtRow v.isSome s.shares s.outstandingIncludingTreasury,t q.electionInForce,
   t (q.separateTax?.isSome || q.separateInterest?.isSome),t p.allocatedAllUnitsAttributableCosts,
   baseLine (v.isSome && q.electionInForce) ((Dwelling.stockEffect q.paidUpAccepted q).jointCeilingBeforeOtherLimits),
   t elect,numbers (p.excludedGovernmentShares>0) p.excludedGovernmentShares,t (right && p.approvalRequired),
   t p.acquiredByLaw,t p.nonIndividual,t (p.originalSeller && p.fromCorporationWithinYear),t p.originalSeller,
   f (·.depreciation),baseLine v.isSome s.basisAtCloseIncludingCapital,f (·.carryDepreciation),
   f (·.cannotExpenseIncreaseBasis),baseLine (v.any (·.dwellingExchangeNoRecognition)) 0]

def shareHousing216 : Housing216 :=
  {held:=CompanyGroupLaw.dwellingShares 8000,relatesToBuilding:=true}

structure StudentDebt where
  v : Adjustment.Interest
  attendanceCost : Nat
  excludedAssistance : Nat
  scholarshipAnd25g2 : Nat
  debtForThoseCosts : Nat
  refinanced : Bool := false
  deriving Repr, ToJson, FromJson

def costs221 (x : StudentDebt) := x.attendanceCost-x.excludedAssistance-x.scholarshipAnd25g2
def financed221 (x : StudentDebt) :=
  Adjustment.qualifying x.v && x.debtForThoseCosts>0 && x.debtForThoseCosts≤costs221 x

structure Borrower221 where
  year : Nat
  filing : Filing
  claimedByAnother : Bool
  after86and135and137and469Before219AndExpatExclusions : Int
  contributions : List Contribution219
  loans : List StudentDebt
  deriving Repr, ToJson, FromJson

def magiLoan (p : Borrower221) : Option Int := do
  if !p.contributions.all (fun d => d.year==p.year && d.filing==p.filing) then none else
    let amounts ← p.contributions.mapM Contribution219.deduction
    some (p.after86and135and137and469Before219AndExpatExclusions-(amounts.sum : Nat))

def annualEligibleLoanInterest (p : Borrower221) :=
  Adjustment.annualInterest ((p.loans.filter financed221).map (·.v))

def loanThreshold (p : Borrower221) : Nat :=
  if p.filing== .mfj then if p.year==2025 then 170000 else 175000 else 85000
def loanRange (p : Borrower221) : Nat := if p.filing== .mfj then 30000 else 15000
def interest221 (p : Borrower221) : Option Nat :=
  if p.year != 2025 && p.year != 2026 then none
  else if p.claimedByAnother || p.filing== .mfs then some 0
  else (magiLoan p).map fun v => (LoanRounding.amount
    (annualEligibleLoanInterest p) (loanThreshold p) (loanRange p) v).toNat

def lines221 (p : Borrower221) : List EstimateLine :=
  let n := interest221 p
  let ok := n.isSome && !p.claimedByAnother && p.filing != .mfs
  let magi := (magiLoan p).getD 0
  let threshold := loanThreshold p
  let spread := loanRange p
  let capped := min 2500 (annualEligibleLoanInterest p)
  let base := if p.filing== .mfj then 100000 else 50000
  let m := signedLine ok magi
  let money := baseLine ok
  let loans := p.loans
  let t := fun (k : StudentDebt → Bool) => metTest (loans.any k)
  let student := t (·.v.solelyForEligibleStudentAndSchool)
  let fam := t (·.v.selfSpouseOrDependentAtBorrowing)
  let eff := money threshold
  [knownDollars n ++ missingEstimate n.isNone "Check IRA contributions for this return.",
   money capped,money (capped-n.getD 0),rateAtRow ok (min spread (magi.toNat-threshold)) spread,
   money (magi.toNat-threshold),m,eff,money spread,m,
   taxLine ok "Exclude §§85(c),911,931,933 and this deduction from MAGI.",
   money (p.after86and135and137and469Before219AndExpatExclusions-magi).toNat,metTest p.claimedByAnother,
   t financed221,t financed221,fam,t (·.v.paidWithinReasonablePeriod),student,
   t (fun x => financed221 x && x.refinanced) ++ t (·.v.relatedPartyOrEmployerPlan),
   money (loans.map costs221).sum,money (loans.map (·.excludedAssistance)).sum,
   money (loans.map (·.scholarshipAnd25g2)).sum,student,student,fam,money (annualEligibleLoanInterest p),
   metTest (p.filing== .mfs),taxLine ok "Apply §7703 filing status.",eff,money base,money (threshold-base),eff]

def interestExample : Borrower221 :=
  ⟨2026,.single,false,86000,[activeIRA 86000],
    [⟨⟨true,true,true,true,false,2800,100,200⟩,40000,2000,1000,36000,false⟩]⟩

theorem ira_precedes_interest :
    magiLoan interestExample=some 81700 ∧ interest221 interestExample=some 2500 ∧
    interest221 {interestExample with contributions:=[]}=some 2333 := by decide +kernel

theorem accounts_and_expenses_aligned (h : Housing216) (c : Contribution219) (l : Borrower221) :
    (lines216 h).length=32 ∧ c.lines.length=95 ∧ (lines221 l).length=31 := ⟨rfl,rfl,rfl⟩

end TaxLaw.IncomeDeductionsLaw
