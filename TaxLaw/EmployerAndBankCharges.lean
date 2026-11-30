import TaxLaw.CompanyBusinessTests
import TaxLaw.CorporateTaxLedger
import TaxLaw.ClosingAssetsAndCompensation
import TaxLaw.RestrictedOutlays
import TaxLaw.WorthlessnessChoice

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open AnnualTaxLaw

def remunerationRows (x : Expense.Contract) : List Finding :=
  let q := writtenPay true x
  [instructionIf true "Use IRC §162 with the modifications of Part 11." ++
     amountIf true (x.compensation-q.2),
   instructionIf true "Read each §170 reference as §§24357 through 24359.1.",
   instructionIf true "Apply TCJA §13601(a)–(d). Disallowed remuneration follows." ++ amountIf true q.2,
   instructionIf q.1 "Apply the former §162(m) test to pay under this unmodified binding contract." ++
     dateIf true ⟨2019,3,31⟩]

def fdicRows (x : Assessment) : List Finding :=
  let q := fdicAssessment true x
  [instructionIf x.is1817bPremium "Under §162(r), disallowed portion and dollars of premium." ++
     ratioIf x.is1817bPremium q.over10bnCappedAt40bn 40000000000 ++
     amountIf x.is1817bPremium q.disallowedWholeDollars,
   instructionIf q.excludesArticle9 "Exclude Part 11 Chapter 2 Article 9. Use consolidated assets at year end."]

def clubRows (company : Bool) (x : Expense.Club) : List Finding :=
  let bar := x.clubDivision9OtherThan23425 && x.limitsMembershipOrServiceForAncestryOrNonGenetic11135
  let q := clubServices x
  [instructionIf true "Administer for tax equity and nondiscrimination.",
   instructionIf bar (if company then "Deny under §24343." else "Deny the IRC §162(a) deduction.") ++ amountIf bar q.1,
   instructionIf q.2.isSome "Print the statutory notice on every receipt.",
   instructionIf q.2.isSome printedStatement,
   instructionIf true "Test both club status and expense. Genetic information alone is excluded.",
   amountIf bar x.otherwiseDeductible162 ++
     instructionIf bar "Count otherwise deductible dues, food, services, reimbursements and pay adjustments.",
   instructionIf x.clubDivision9OtherThan23425 "Division 9 club outside Business and Professions Code §23425."]

def restrictedClubBill : Expense.Club := ⟨true,true,true,450⟩

structure DiscountIssuer where
  bond : Discount
  issuerClaims163e : Bool
  qualifies7202c2AcquisitionDerivativeRefinancingOrPlan : Bool
  deriving Repr, FromJson, ToJson

def issuerDiscountRows (x : DiscountIssuer) : List Finding :=
  let p := x.bond
  let q := matchDebt p
  let issuer := x.issuerClaims163e
  let exitYear := issuer && p.issued > 19841231 &&
    p.periodBegins == p.retiredSoldOrDisposedInPeriodBeginning
  let covered := p.issued > 19890710 && !x.qualifies7202c2AcquisitionDerivativeRefinancingOrPlan
  [instructionIf issuer "Take the §163(e) issuer deduction. Federal current amount is net of applicable high-yield limits.",
   optionalAmount (if issuer then q.1 else none),
   balanceIf exitYear q.2,
   instructionIf (issuer && covered) "Test high-yield treatment under PL 101-239 §7202." ++
     instructionIf (issuer && !covered) "Predates the July 10, 1989 cutoff or meets a §7202(c)(2) exception."]

def retiringBondCA : DiscountIssuer := ⟨bondYears 20250101,true,false⟩

structure CompanyLevy where
  payment : CompanyGroupLaw.AnnualTaxCost
  federalOrForeign : Bool
  onDividendEliminated25106 : Bool
  deriving Repr, FromJson, ToJson

def chargeRouting (c : DebtCost.TaxCost) (active : Bool) : Finding :=
  let result : String × Option Nat := match c with
    | .deduct n => ("Current deduction.", some n)
    | .increaseCost n => ("Add to acquired property cost.", some n)
    | .reduceProceeds n => ("Reduce amount realized.", some n)
    | .reviewTradeDeduction => ("Test the federal stamp cost under §24343.", none)
    | .reviewCredit => ("Apply the §23612.2 credit exception before adjusting property cost or proceeds.", none)
  instructionIf (active && result.2.isSome) result.1 ++ reviewIf (active && result.2.isNone) result.1 ++
    optionalAmount (if active then result.2 else none)

def companyLevyRows (x : CompanyLevy) : List Finding :=
  let p := x.payment
  let q := if x.onDividendEliminated25106 then {p with item := .incomeOrProfitOrEliminatedDividend} else p
  let income := q.paidOrAccruedInYear && (match q.item with | .incomeOrProfitOrEliminatedDividend => true | _ => false)
  let route := chargeRouting (CompanyGroupLaw.taxCost q)
  let localCharge := match q.item with | .localBenefit _ => true | _ => false
  [route true,
   amountIf (match p.item with | .part11 => true | _ => false) 0,
   amountIf income 0,
   instructionIf (income && x.federalOrForeign) "Disallow national or foreign income and profits tax.",
   instructionIf (income && !x.federalOrForeign) "Disallow state, territorial and subdivision income and profits taxes.",
   instructionIf localCharge "Limit local benefits to maintenance and interest, except general water district bond assessments." ++ route localCharge,
   route (match q.item with | .federalStamp => true | _ => false),
   route (match q.item with | .salesUse _ _ _ => true | _ => false),
   amountIf (income && x.onDividendEliminated25106) 0]

def machineLevy : CompanyLevy := ⟨⟨true,.salesUse true false (some true),4800,false⟩,false,false⟩

structure SoldParcelTax where
  startYear : Nat
  first : Date
  sold : Date
  last : Date
  levy : Nat
  allowedSellerPre1961 : Nat
  corporationBought : Bool
  buyerLiableUnderLocalLaw : Option Bool
  buyerOwnedAtLienDate : Bool
  cashMethod : Bool
  elected24681b : Bool
  barredUnderAccrualAllYears : Nat
  deriving Repr, FromJson, ToJson

def allocableParcel (p : SoldParcelTax) : DebtCost.Sale :=
  let other := (p.buyerLiableUnderLocalLaw.getD p.buyerOwnedAtLienDate) != p.corporationBought
  ⟨p.first,p.sold,p.last,p.levy-p.allowedSellerPre1961,p.corporationBought,p.cashMethod && other,
   !p.cashMethod && !p.elected24681b && p.barredUnderAccrualAllYears>0⟩

def splitParcelRows (p : SoldParcelTax) : List Finding :=
  let valid := p.first.valid && p.sold.valid && p.last.valid && p.first.stamp ≤ p.sold.stamp &&
    p.sold.stamp ≤ p.last.stamp && p.allowedSellerPre1961 ≤ p.levy
  let dated := p.startYear > 1960 && p.sold.year > 1960
  let ok := dated && valid
  let q := allocableParcel p
  let parts := DebtCost.allocate q
  let own := if p.corporationBought then parts.2 else parts.1
  let cash := ok && q.cashMethodOtherPartyLiable
  let earns := ok && !p.cashMethod && !p.elected24681b
  let lost := min own p.barredUnderAccrualAllYears
  [reviewIf (!valid) "Check property tax period, sale and prior seller allowance." ++ amountIf ok q.levy,
   amountIf ok parts.1, amountIf ok parts.2,
   instructionIf cash "Impute payment for §24345(a).",
   instructionIf (ok && p.cashMethod) "Corporation deducts only when paid.",
   instructionIf cash "Other party liable, using ownership at lien if neither party liable.",
   amountIf cash own ++ dateIf cash p.sold,
   instructionIf dated "Both sale and return year after 1960.",
   amountIf ok p.allowedSellerPre1961,
   instructionIf earns "Apply accrual exception absent the §24681(b) election.",
   amountIf earns own,amountIf earns lost,
   dateIf (earns && lost>0) p.sold ++ amountIf earns lost]

def transferOnJulyFirst : SoldParcelTax :=
  ⟨2025,⟨2025,1,1⟩,⟨2025,7,1⟩,⟨2025,12,31⟩,3650,0,true,none,false,true,false,0⟩

theorem sale_allocates_only_once (p : SoldParcelTax) :
    (DebtCost.allocate (allocableParcel p)).1 + (DebtCost.allocate (allocableParcel p)).2 =
    p.levy-p.allowedSellerPre1961 :=
  DebtCost.real_conserved _

theorem binding_pay_and_lien_owner :
    (writtenPay false contractEnd).2 = 950000 ∧ (writtenPay true contractEnd).2 = 0 ∧
    (writtenPay true {contractEnd with materiallyChangedSinceCutoff := true}).2 = 950000 ∧
    (allocableParcel transferOnJulyFirst).cashMethodOtherPartyLiable = true ∧
    DebtCost.allocate (allocableParcel transferOnJulyFirst) = (1810,1840) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
