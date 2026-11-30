import TaxLaw.ExpensesOfInsurerGroup
import TaxLaw.DomesticDividendRates
import TaxLaw.DividendsReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Common voting stock and §1504(a)(4) preferred, owned directly.
-- Both enter §24410. The latter is excluded in the federal stake.
structure EarningsOfInsurer where
  parentBeforeDividendAndExpenses : Corp.Corporation2025
  receipt : InsurerReceipt
  affiliation : AffiliateEarnings
  window : DividendWindow
  expenses : InsurerExpenses
  commonThenExcludedPreferredAllDirect : Bool
  -- Separate domestic C returns. One otherwise fully deductible
  -- expense slice and a normal dividend without other differences.
  -- Includes §163(j), §246A, §1059, §24455 and Schedule P review.
  dividendCostsAndRelatedGroupVerified : Bool
  deriving Repr, FromJson, ToJson

def insurerDomesticLot (x : EarningsOfInsurer) : Option ReceivedLot := do
  let p := x.receipt
  let [(held,votes),_] := p.directOrIndirectEachClass | none
  guard (votes > 0 && held ≤ votes && 2*held > votes && x.commonThenExcludedPreferredAllDirect &&
    (!x.affiliation.same1504aGroupIgnoringB2AndCAtReceiptClose || held*5 ≥ votes*4))
  let others := votes-held
  let blocks := [commonBlock 1 held held [[]],commonBlock 2 others others []]
  let eligible := ShareRegister.mk (blocks.filter (·.value > 0)) true true
  let stake := shareStake eligible .direct .value243
  return ⟨p.received,.normal,p.amount,true,false,some x.affiliation,eligible,
    {part := .us243,grossDividend := p.amount,period := x.window,limits := {income := 0}},
    ⟨stake,false,0,0,0⟩⟩

structure InsuranceDeductionTotals where
  californiaDRD : Nat
  disallowedExpense : Nat
  federalDRD : Nat
  taxes : CompanyTaxes
  deriving Repr, DecidableEq, ToJson

def insurerOnBothBooks (x : EarningsOfInsurer) : Option InsuranceDeductionTotals := do
  let c := x.parentBeforeDividendAndExpenses
  let r := x.receipt
  guard (x.dividendCostsAndRelatedGroupVerified && r.insurerXIII28 && r.corporation &&
    r.books.first.stamp == 20250101 && r.books.last.stamp == 20251231 &&
    Payout.commonC c && Imposition.ordinaryCorp c.us.liability && c.us.losses.isEmpty &&
    x.window.exDay.valid2025 && x.expenses.lender.articleXIII28EvenIfOutsideState &&
    x.expenses.lender.same25105Group)
  let ca ← statePaymentFromBooks r
  let drd ← allowanceDollars ca r.amount
  let (n,d) ← deniedInsurerExpense x.expenses r.books
  let cost := insurerExpenseTotals x.expenses
  guard (d > 0 && n ≥ 0 && n.toNat ≤ cost*d)
  let denied := (n.toNat+d/2)/d
  let lot ← insurerDomesticLot x
  let pay ← facts243 lot
  let nominal := DRD.domestic pay
  let withDividend := {c with operatingProfit := c.operatingProfit + r.amount}
  let eligible := Interest.deductCompany withDividend cost (cost-denied+drd)
  let computed ← (Corp.calculate eligible).toOption
  let us := if pay.qualifyingAffiliated243b then nominal.available else
    (DRD.ordinaryLimit computed.federal.beforeLoss pay nominal).2
  let result ← (Corp.calculate (Interest.deductCompany eligible us 0)).toOption
  return ⟨drd,denied,us,companyTaxLines result⟩
def insurerOnBothBooksRule (k : String) (x : EarningsOfInsurer) : Option (Resolution InsuranceDeductionTotals) :=
  if ["US:11","US:243","US:246","24410","24425"].contains k then
    (insurerOnBothBooks x).map (fun r => .onlyWhen true r r) else none
theorem insurerOnBothBooks_cases (k : String) (q : EarningsOfInsurer) (v : InsuranceDeductionTotals) :
    resolve (insurerOnBothBooksRule k) q = some v ↔ permits (insurerOnBothBooksRule k) q v :=
  prescribed_effect _ _ _

def groupLedger (year annual : Nat) : InsuranceLedger :=
  let prior : AnnualStatement :=
    {premiums := [⟨⟨.ordinary,annual+4000,4000,8000⟩,.unrelated⟩],
     reservesGroupAndTotal := none,portfolio := ⟨102000-(annual : Int),1000,6000,3000,0,0⟩}
  let current : AnnualStatement := {
    premiums := [⟨⟨.ordinary,750000,0,0⟩,.unrelated⟩,⟨⟨.ordinary,90000,0,0⟩,.groupRisk⟩,
      ⟨⟨.ordinary,0,60000,0⟩,.outsideRiskCededByAffiliate⟩],
    reservesGroupAndTotal := some (.casualty 200,.casualty 1000),portfolio := ⟨65000,0,0,0,0,0⟩}
  ⟨⟨year,1,1⟩,⟨year,12,31⟩,[⟨17,2,[(year-2,prior),(year-1,prior)],true,true⟩],17,current,true,true⟩

def policyPayout (annual preferred : Nat) : InsurerReceipt :=
  {books := groupLedger 2025 annual,received := ⟨2025,2,28⟩,insurerXIII28 := true,
   corporation := true,directOrIndirectEachClass := [(9,10),(preferred,10000)],amount := 100000}
def notesWithInsurer (held : Nat) : InsurerExpenses :=
  let insurer := BondLaw.Counterparty.mk true true true
  ⟨insurer,⟨true,true,held,10000000⟩,false,false,true,8000,⟨insurer,false,false,0⟩,0,0⟩
def policyReturn (preferred held : Nat) : EarningsOfInsurer :=
  let past : AffiliateEarnings :=
    ⟨true,⟨2024,12,31⟩,true,false,false,false,false,false,
      [memberChoice 1 false false,memberChoice 2 false false],true⟩
  let days : DividendWindow := {acquired := ⟨2023,1,1⟩,exDay := ⟨2025,2,1⟩,through := ⟨2025,12,31⟩}
  ⟨Cases.company,policyPayout 35000 preferred,past,days,notesWithInsurer held,true,true⟩
def historicalElection (day : Nat) :=
  let x := {policyPayout 35000 8000 with
    books := groupLedger 2003 35000,received := ⟨2003,2,28⟩,assessmentOrRefundOpen := true}
  {x with historicalReturns := [⟨historicalInsurerYear x,day,true⟩]}

def policyLines (preferred held : Nat) :=
  (insurerOnBothBooks (policyReturn preferred held)).map fun r =>
    (r.californiaDRD,r.disallowedExpense,r.federalDRD,r.taxes.californiaTax,r.taxes.federalTax)

set_option maxRecDepth 60000 in
theorem ownership_and_marketable_debt_on_two_forms :
    policyLines 8000 999999 = some (34000,4000,100000,14321,16313) ∧
    policyLines 7999 999999 = some (0,4000,100000,17326,15682) ∧
    policyLines 8000 1000000 = some (34000,8000,100000,14674,16238) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 60000 in
theorem premiums_and_election_cutoffs :
    amountsFromInsurer (policyPayout 10000 8000) = some (0,1) ∧
    amountsFromInsurer (policyPayout 70000 8000) = some (68000,1) ∧
    amountsFromInsurer (historicalElection 180) = some (112000,3) ∧
    amountsFromInsurer (historicalElection 181) = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def guarantyLedger (premium investments : Nat) : InsuranceLedger :=
  let statement : AnnualStatement := {
    premiums := [⟨⟨.guaranty (7*investments) (3*premium),premium,0,0⟩,.unrelated⟩],
    reservesGroupAndTotal := none,portfolio := ⟨investments,0,0,0,0,0⟩}
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,[⟨1,1,[(2024,statement)],true,true⟩],1,statement,true,true⟩
def guarantyDividend :=
  {policyPayout 70000 8000 with books := guarantyLedger 70000 60000}
theorem pure_guaranty_reaches_target_or_cap :
    guarantySufficiency 2025 (guarantyLedger 70000 60000).group = some (2,1) ∧
    amountsFromInsurer guarantyDividend = some (85000,1) ∧
    guarantySufficiency 2025 (guarantyLedger 10000 60000).group = some (23,10) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
