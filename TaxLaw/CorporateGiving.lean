import TaxLaw.Conservation
import TaxLaw.CompanyChecks

namespace TaxLaw.Charity
open Lean

def corporateRoom (modifiedBase : Int) (ordinary special : Nat) : Nat × Nat :=
  let ten := pct modifiedBase.toNat 1
  let used := min ordinary ten
  (used,min (modifiedBase.toNat - used) special)

theorem ten_percent (b : Int) (general special : Nat) :
    let (ordinary,exceptional) := corporateRoom b general special
    ordinary ≤ pct b.toNat 1 ∧ ordinary+exceptional ≤ b.toNat ∧
      (b ≤ 0 → ordinary = 0 ∧ exceptional = 0) := by
  simp only [corporateRoom,pct]; omega

structure CorporateVintage where
  year : Nat
  remaining : Nat
  deriving Repr, ToJson, FromJson

def generic (c : CorporateVintage) : Vintage := ⟨c.year,{usual := c.remaining}⟩

def companyAmounts (base : Int) (n : Nat) (prior : List CorporateVintage) : Annual :=
  let all := Vintage.mk 2025 {usual := n} :: oldest (prior.map generic)
  let claim := pool all
  let used := (corporateRoom base claim.usual 0).1
  let groups := {usual := used}
  ⟨claim,groups,used,allocate groups all⟩

structure CompanyGift where
  taxpayer : Corp.Corporation2025
  contributions : List Gift
  us : PropertySchedule
  ca : PropertySchedule
  ordinaryNonPersonalNotCloselyHeld : Bool
  priorFederal : List CorporateVintage
  priorState : List CorporateVintage
  /-- All-California, books before this charitable deduction, no QCC,
    COGS enhancement, dividend deductions, capital/NOL carrybacks or
    other interactions. Payments in 2025. -/
  ordinaryClaimsPaidThisYear : Bool
  deriving Repr, ToJson, FromJson

structure CompanyReceipt where
  contributions : ReturnYear
  federalBase : Int
  stateBase : Int
  corporation : Corp.Both
  deriving Repr, ToJson

def applyCompany (x : Corp.Corporation2025) (us ca : Annual) :=
  {x with federalAdjustment := x.federalAdjustment - us.beforeItemization,
          stateAdjustmentBeforeSourcing := x.stateAdjustmentBeforeSourcing - ca.beforeItemization}

def company (p : CompanyGift) : Except String CompanyReceipt := do
  let f := p.taxpayer
  let .allHere := f.state.apportionment | throw "Review Schedule R"
  if !p.ordinaryClaimsPaidThisYear || !clean p.contributions ||
      f.nonbusinessHere != 0 || f.nonbusinessElsewhere != 0 || !f.us.losses.isEmpty ||
      f.state.ordinaryNOL + f.state.eligibleAMTNOL + f.state.eligibleDisaster != 0 ||
      f.us.retained.isSome || f.state.solicitation.isSome ||
      p.us.reducesAllCapital || p.ca.reducesAllCapital ||
      p.contributions.any (fun g => match g.item with | .conservation .. => true | _ => false) then
    throw "Need verified ordinary current-year corporate gifts, no NOL, retained earnings or exceptional cases"
  let compatible := fun state method (past : List CorporateVintage) =>
    validPrior state (past.map generic) &&
      checkedGroup state true p.ordinaryNonPersonalNotCloselyHeld method p.contributions
  if !compatible false p.us p.priorFederal || !compatible true p.ca p.priorState then
    throw "Review corporate carryovers, appraisal and reporting"
  let gross := fun ca e => (p.contributions.map (counted ca true e)).sum
  let localBase := f.operatingProfit + f.stateAdjustmentBeforeSourcing
  let stateAnswer := companyAmounts localBase (gross true p.ca) p.priorState
  let before ← Corp.calculate (applyCompany f (companyAmounts 0 0 []) stateAnswer)
  let base := f.operatingProfit + f.federalAdjustment - before.caTaxDeductibleFederally
  let regular := companyAmounts base (gross false p.us) p.priorFederal
  let tax ← Corp.calculate (applyCompany f regular stateAnswer)
  return ⟨⟨regular,stateAnswer,rejected false true p.contributions,rejected true true p.contributions⟩,
    base,localBase,tax⟩

theorem corporate_value (e : Bool) (p : Gift) :
    value true true e p = stateCorporationProperty (fair p.item) (basis true p.item) := by
  rfl

def companySample (appreciatedStock : Bool) : CompanyGift :=
  let shares := Asset.shares ⟨2016,4,14⟩ 12000 3000 3000 true 0 0
  let asset := if appreciatedStock then shares else .cash 12000
  ⟨Cases.company,[sampleGift 1 asset],cited,cited,false,[],[],true⟩

end TaxLaw.Charity
