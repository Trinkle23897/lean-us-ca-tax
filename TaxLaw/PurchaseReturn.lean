import TaxLaw.EmployeePurchase
import TaxLaw.Households
namespace TaxLaw.EmployeeStock
open Lean
open California (Date Residence)

structure SaleReturn where
  inputExcludingSale : Personal.Input
  lot : Lot
  sourceIf540NR : Option OptionSource.Facts
  employeeIsHeadNoResidenceOverridesAndOtherIncomeChecked : Bool
  deriving Repr, ToJson, FromJson

def sourcePortion (s : OptionSource.Facts) (on : Date) (comp : Nat) (gain : Int) : OptionSource.Contribution :=
  ⟨OptionSource.earned s on comp,OptionSource.capital s on gain,0⟩

def soldHere (r : Residence) (on : Date) (p : Option OptionSource.Facts) (wage : Nat) (gain : Int) :
    Except String (Residence × OptionSource.Contribution) := do
  if let some s := p then
    if !OptionSource.validRange r s || !s.verifiedWorkdayMethodAndNoBusinessSitus ||
        s.grantToExercise.total == 0 || s.grantToExercise.here > s.grantToExercise.total || gain < 0 then
      throw "Establish grant-to-exercise days, resident period and no business situs. Source capital losses separately."
    let a := sourcePortion s on wage gain
    match r with
    | .resident => throw "Full-year residents use worldwide income."
    | .nonresident q => return (.nonresident (OptionSource.adjust q a),a)
    | .partYear q => return (.partYear (OptionSource.adjust q a),a)
  else
    if r.source?.isSome then throw "Supply California service allocation and part-year dates."
    return (r,⟨wage,gain,0⟩)

theorem source_on_disposition (r : OptionSource.Facts) (d : Date) (w : Nat) (g : Int) :
    (OptionSource.inside r d → sourcePortion r d w g = ⟨w,g,0⟩) ∧
    (OptionSource.inside r d = false → (sourcePortion r d w g).capital = 0) := by
  simp [sourcePortion,OptionSource.earned,OptionSource.capital]; grind

structure Split where
  federalAndWorldwide : LotIncome
  californiaSource : OptionSource.Contribution
  owner : Personal.Output
  deriving Repr, ToJson
def saleStatement (x : SaleReturn) : Except String Split := do
  let q := x.inputExcludingSale
  let h := q.base.household
  let c := q.base.california
  if !coveredShares x.lot || !x.employeeIsHeadNoResidenceOverridesAndOtherIncomeChecked ||
    q.wageBases.isNone || q.investment.isSome || q.foreignHead.isSome ||
    x.lot.certificateOfDivestiture1043 ||
    (x.sourceIf540NR.isSome && (h.shortTermGains < 0 || h.longTermGains < 0)) then
    throw "Check eligible §423 plan and holding dates, single accrual year and unrestricted shares. Supply separate W-2 FICA bases. Resolve §1043 deferral, 540NR loss netting and overrides separately."
  let z := splitting x.lot
  let w := (z.compensationCents+50)/100
  let g := if z.capitalCents < 0 then -((-z.capitalCents+50)/100) else (z.capitalCents+50)/100
  let (r,a) ← soldHere c.residence x.lot.sale x.sourceIf540NR w g
  let adj := {h with wages := h.wages+w,
                     longTermGains := h.longTermGains+(if z.longTerm then g else 0),
                     shortTermGains := h.shortTermGains+(if z.longTerm then 0 else g)}
  let parent ← Personal.calculate {q with base := {q.base with household := adj, california := {c with residence := r}}}
  return ⟨z,a,parent⟩

-- Reproduce IRS Pub. 525 examples 10 and 11. Artificial eligibility,
-- calendar, W-2 wages and separate residence facts are supplied.
def willow (early : Bool) (salePrice := 30) (nonresident := false) : SaleReturn :=
  let u : Ownership := ⟨300,80,110,9⟩
  let q := if nonresident then California.Examples.nonresidentCase else California.Examples.owner
  let empl : Personal.Input := {base := q, wageBases := some ⟨⟨100000,100000⟩,⟨0,0⟩⟩}
  let whenBought := Date.mk 2024 8 15
  let p : Plan :=
    ⟨true,true,[(u,u)],[⟨36,1200,12,false⟩],true,
     ⟨2022,10,1⟩,⟨2022,11,2⟩,⟨2023,2,15⟩,⟨2025,5,15⟩,true,whenBought,
     false,true,2000,2200,220000,false,true,false⟩
  let sale := Date.mk 2025 (if early then 2 else 10) 15
  let lot := Lot.mk p whenBought 2300 2000 100 sale (10000*salePrice) false true
  ⟨empl,lot,if nonresident then some ⟨none,⟨180,360⟩,true⟩ else none,true⟩
def movedStock (insideOnSale : Bool) : SaleReturn :=
  let x := willow true 30 true
  let base := x.inputExcludingSale
  let c := {base.base.california with residence := .partYear ⟨40000,0⟩}
  let first := Date.mk 2025 2 (if insideOnSale then 15 else 16)
  {x with
    inputExcludingSale := {base with base := {base.base with california := c}},
    sourceIf540NR := some ⟨some (first,⟨2025,12,31⟩),⟨180,360⟩,true⟩}

set_option maxRecDepth 10000 in
theorem willow_examples :
    let good := splitting (willow false).lot
    let early := splitting (willow true).lot
    good.compensationCents = 20000 ∧ good.capitalCents = 80000 ∧
    early.compensationCents = 30000 ∧ early.capitalCents = 70000 := by decide +kernel
end TaxLaw.EmployeeStock
