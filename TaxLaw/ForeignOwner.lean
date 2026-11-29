import TaxLaw.CorporateElectionUS
namespace TaxLaw.Overseas
open Lean SourceReading Markets

-- One 100%-owned, calendar-year CFC. Avoid apportioning §951A
-- back across multiple entities. Do not infer §959 facts from §951 alone.
structure SoleOwner where
  person : Personal.Input
  fullyOwnedAllYearSimpleBothEPNo962 : Bool
  usEP : Subpart
  testedAfterExclusions : Tested
  openingUS : Pools
  openingCAAvailable : Nat
  yearCAEP : Nat
  costUS : Nat
  costCA : Nat
  cashDividendOrdinary : Nat
  propertyQuarterEnds : List Nat
  consistent8960Election : Bool
  deriving Repr, ToJson, FromJson
structure ForeignReturn where
  subpart : InclusionAccount
  gilti : Nat
  flow : Moved
  additions : Four Entry
  closingCAEP : Nat
  costUS : Nat
  costCA : Nat
  change8960 : Int
  owner : Personal.Output
  deriving Repr, ToJson
def controlledTax (i : SoleOwner) : Except String ForeignReturn := do
  let s := i.usEP
  let free := i.yearCAEP+i.openingCAAvailable
  if !i.fullyOwnedAllYearSimpleBothEPNo962 || i.propertyQuarterEnds.length != 4 ||
     free < i.cashDividendOrdinary || s.ep.distributionBarredByForeignLaw != 0 ||
     !s.items.all (fun p => p.allocableDeductions ≤ p.gross) then
    throw "Confirm sole US shareholder, resident of California, single foreign calendar CFC, post-2013 profits only, four §956 quarters, verified EP / tested income, §952 and 954 exclusions, matching AMT, all distributions otherwise nonqualified dividends. No §962, treaty, special FTC, participation or other elections."
  let f := subpartAccount s
  let g := low2025 (aggregate [i.testedAfterExclusions])
  let v := f.current + f.restored + g
  if v > s.ep.earnings || i.cashDividendOrdinary > i.openingUS.total+s.ep.earnings then
    throw "Use positive distributable E&P sufficient for all inclusions and distributions."
  let p := i.openingUS
  let book := orders ⟨p.first,p.second+v,p.normal+(s.ep.earnings-v)⟩
               i.cashDividendOrdinary i.propertyQuarterEnds
  let included := v+book.new951BAmount
  let cost := lastBasis i.costUS included book.distributionExempt none
  if cost.2 != 0 then throw "Excess basis distribution requires separate NIIT bases and classification."
  let u : Entry := {ordinary := included+book.taxableDividend}
  let c : Entry := {ordinary := i.cashDividendOrdinary}
  let shift := if i.consistent8960Election then 0 else (book.distributionExempt:Int)-included
  let books := dual u c
  let a ← withBooks i.person books (u.ordinary+shift) shift
  return ⟨f,g,book,books,free-i.cashDividendOrdinary,cost.1,i.costCA,shift,a⟩
theorem default_niit_cash (p : Pools) (cash : Nat) (q : List Nat) (incl : Nat) :
    let z := orders p cash q
    (incl:Int)+z.taxableDividend+((z.distributionExempt:Int)-incl) = cash := by
  simp only [orders]; omega

def closeCompany (cash : Nat) (usProperty := 0) (elected := false) : SoleOwner :=
  ⟨pay 190000,true,
    ⟨[⟨.passive true true,24000,4000,false,0,0⟩,⟨.other,90000,10000,false,0,0⟩],
       0,⟨100000,0,false⟩,0⟩,⟨80000,300000,0,0,0⟩,
    ⟨0,0,0⟩,0,100000,140000,140000,cash,List.replicate 4 usProperty,elected⟩

structure ShareCase where
  stock : OwnedCFC
  profit : Subpart
  preApportionTestedPositive : Nat
  deriving Repr, ToJson, FromJson
structure ShareReport where
  applicable : Bool
  grossMode : Range
  ep : InclusionAccount
  dividendPool : Nat
  subpart : Nat
  tested : Nat
  deriving DecidableEq, Repr, ToJson
def allocate2025 (q : ShareCase) : Except String ShareReport := do
  let p := q.stock
  if !correctOwner p || !q.profit.items.all (fun x => x.allocableDeductions ≤ x.gross) then
     throw "Supply valid pro rata information on one 2025 class, common dates and nonnegative baskets."
  let a := subpartAccount q.profit
  let f := a.current+a.restored
  let t := q.preApportionTestedPositive
  return ⟨subjectOwner p,mode q.profit.items,a,dividendsAllowed p,assigned p f t,assigned p t f⟩
def shareExample (byJune : Bool) (taxable := 0) (directOwnership := true) : ShareCase :=
  let duty := if byJune then 178 else 179
  ⟨⟨365,true,percentOwned 60,⟨if directOwnership then 60 else 0,100⟩,duty,byJune,
    [⟨⟨2025,5,15⟩,20000,taxable⟩]⟩,(closeCompany 0).usEP,80000⟩
end TaxLaw.Overseas
