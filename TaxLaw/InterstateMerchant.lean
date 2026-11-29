import TaxLaw.WorksheetCases
import TaxLaw.CompanyContact
import TaxLaw.RelatedLoss
namespace TaxLaw.PurchaseTax
open Lean
open California California.Enterprise Retail

-- Ordinary 2025 remote C corporation. One possible related seller,
-- an individual under §267(b)(2), after applicable attribution.
-- All counted sales are tangible goods shipped into CA. There is
-- no platform, independent physical presence or intervening sale.
structure Remote where
  company : Corp.Corporation2025
  individualShareOfCorporateStockValue : Factor
  individualPriorSales : Nat
  individualBeforeFirst : Nat
  companyPriorSales : Nat
  companyBeforeFirst : Nat
  firstPrice : Nat
  secondPrice : Nat
  location : Sales.Location
  whenFirst : Date
  whenSecond : Date
  verifiedSeparateCompaniesLastTwoOrdersOnlyRemoteNexusAndSourcing : Bool
  deriving Repr, ToJson, FromJson

def individual (x : Remote) (n : Nat) :=
  if Related.covered false (.personOrTrustToCorp x.individualShareOfCorporateStockValue) then n else 0

theorem count_related (x : Remote) (n : Nat)
    (h : x.individualShareOfCorporateStockValue.here ≤ x.individualShareOfCorporateStockValue.total) :
    individual x n =
      if x.individualShareOfCorporateStockValue.total < 2*x.individualShareOfCorporateStockValue.here
      then n else 0 := by simp [individual,Related.covered,Related.majority,h]

def delivered (x : Remote) (afterFirst : Bool) : Retail.Years :=
  ⟨⟨100*x.companyPriorSales,100*individual x x.individualPriorSales,0⟩,
   ⟨100*(x.companyBeforeFirst+if afterFirst then x.firstPrice else 0),
     100*individual x x.individualBeforeFirst,0⟩⟩

theorem adjacent (x : Remote) :
    reaches (delivered x false) (100*x.firstPrice) = reaches (delivered x true) := by
  simp [reaches,delivered,Volume.sum,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def shipping (x : Remote) (next : Bool) : Transaction2025 :=
  let y := delivered x next
  let nexus := Nexus.mk y y false .none false false true false
  let cents := 100*(if next then x.secondPrice else x.firstPrice)
  let d := if next then x.whenSecond else x.whenFirst
  ⟨d,x.location,.purchasedOutsideUsedHere,{money := cents},.ordinary,nexus,none,cents,cents,0,0⟩

theorem must_collect (x : Remote) (next : Bool) (bill : Sales.Receipt) :
    let y := delivered x next
    let duty := duties bill (shipping x next)
    duty.retailerSalesLiability = 0 ∧ duty.requiredUseCollection =
      if y.prior.sum > 50000000 ∨ y.beforeThisSale.sum > 50000000 then bill.netCents else 0 := by
  simp [duties,shipping,stateNexus,representative,districtDuty,reaches,Sales.economicNexusCents,collect]
  split <;> omega

def consistent (x : Remote) :=
  let v := x.individualShareOfCorporateStockValue
  let a := x.company.state.activities
  x.verifiedSeparateCompaniesLastTwoOrdersOnlyRemoteNexusAndSourcing && v.here ≤ v.total && 0 < v.total &&
    0 < x.firstPrice && 0 < x.secondPrice && x.whenFirst.stamp ≤ x.whenSecond.stamp &&
    !x.company.state.bankOrFinancial && !a.activeForProfit && !a.incorporatedHere &&
    !a.commerciallyDomiciledHere && a.property.here == 0 && a.payroll.here == 0 &&
    a.daysInYear == 365 && a.sales.here == x.companyBeforeFirst+x.firstPrice+x.secondPrice

structure Merchant where
  first : Duty
  second : Duty
  mustCollectForStateCents : Nat
  company : Corp.Both
  deriving Repr, ToJson

def remote (x : Remote) : Except String Merchant :=
  if !consistent x then .error "Reconcile both deliveries with the complete 2025 separately sourced company sales and independent physical presence tests"
  else match Corp.calculate x.company,Retail.calculate (shipping x false),Retail.calculate (shipping x true) with
    | .ok c,.ok a,.ok b => .ok ⟨a,b,a.requiredUseCollection+b.requiredUseCollection,c⟩
    | .error e,_,_ | _,.error e,_ | _,_,.error e => .error e

theorem distinct_returns (x : Remote) (r : Merchant) (ok : remote x = .ok r) :
    Corp.calculate x.company = .ok r.company ∧
    r.mustCollectForStateCents = r.first.requiredUseCollection+r.second.requiredUseCollection ∧
    x.company.state.activities.sales.here = x.companyBeforeFirst+x.firstPrice+x.secondPrice := by
  unfold remote at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok; grind [consistent]

def parcel (total stockValue : Nat) : Remote :=
  let c := { Cases.interstate with state :=
               { Cases.interstate.state with activities :=
                   {Cases.interstate.state.activities with sales := ⟨501300,total⟩} }}
  ⟨c,⟨stockValue,100⟩,0,501,0,499500,900,900,
    .verifiedCity "Los Angeles" "Los Angeles",⟨2025,8,1⟩,⟨2025,8,2⟩,true⟩

set_option maxRecDepth 100000 in
theorem two_duties :
    let read := fun t u => (remote (parcel t u)).toOption.map
      (fun r => (r.first.requiredUseCollection,r.second.requiredUseCollection,r.company.netTax))
    read 2005200 50 = some (0,8775,21000) ∧
    read 2005200 51 = some (8775,8775,21000) ∧
    read 2005199 50 = some (0,8775,21632) := by decide +kernel
end TaxLaw.PurchaseTax
