import TaxLaw.DebtRelief
import TaxLaw.PersonalChecks
import TaxLaw.CompanyChecks

namespace TaxLaw.Cancellation
open Lean TaxCode.Individual

structure Book where
  attributes : Attributes
  basis : BasisFacts
  deriving Repr, FromJson, ToJson

structure Cancellation where
  debt : Facts
  us : Book
  ca : Book
  /-- Actual debt relief (separate from any sale). Do not treat an
      entire nonrecourse foreclosure as cancellation income. -/
  netDischargeAndYearEndBalancesConfirmed : Bool
  deriving Repr, FromJson, ToJson

structure Impact where
  finding : Outcome
  homeReduction : Nat
  sellerAdjustment : Nat
  ledger : Ledger
  creditReductions? : Option Allocation
  deriving Repr, ToJson, DecidableEq

def retainedBasis (d : Facts) : Except String Nat :=
  match d.purpose with
    | .residence r => do
      if d.cCorporation || d.cancellation > r.principalBefore ||
          r.acquisitionSecuredBefore > r.principalBefore ||
          (r.electInsolvencyInstead && insolvency d == 0) then
        throw "Check personal mortgage balance, acquisition indebtedness and choice of exclusion"
      pure r.basisRetainedHome
    | .student s => do
      if d.cCorporation || s.disallowedForServicesToSchoolOrPrivateLender || s.disallowedService108f3 then
        throw "Review loan and wages for services"
      pure 0
    | .ordinary | .purchaseMoneySellerReduction => pure 0
    | _ => throw "Business and farm accounts require separate reductions and sourcing"

def impact (x : Cancellation) (state : Bool) : Except String Impact := do
  let d := x.debt
  if !x.netDischargeAndYearEndBalancesConfirmed || !d.personalObligationOrSubjectProperty ||
      d.year != 2025 || d.deductibleIfPaid > d.cancellation ||
      d.cancellation > d.liabilitiesImmediatelyBefore then
    throw "Review the obligation, timing, value of the assets and any disposition before computing COD"
  let retained ← retainedBasis d
  let r := determine state d
  let b := if state then x.ca else x.us
  if !established r.reducing b.attributes b.basis (if court d then .bankruptcy else .insolvency) ||
    (state && b.attributes.foreign != 0) then
    throw "Review section 1017 basis limitations, simultaneous passive attributes and state credit classes"
  let record := reduce state r.reducing b.attributes
  let debits := if state then some (proRata (creditUsed record) b.attributes.business) else none
  let price := match d.purpose with
    | .purchaseMoneySellerReduction => other state d - d.deductibleIfPaid
    | _ => 0
  return ⟨r,min retained r.qualifiedHome,price,record,debits⟩

structure Request where
  personal : Personal.Input
  ledger : Cancellation
  deriving Repr,FromJson,ToJson

structure Total where
  federal : Impact
  state : Impact
  owner : Personal.Output
  deriving Repr,ToJson

def complete (x : Request) : Except String Total := do
  let r := x.personal
  let s := r.base.california
  let h := r.base.household
  if x.ledger.debt.cCorporation || (h.filing == .mfs) != x.ledger.debt.separate ||
      h.otherIncome != 0 || r.prior2024?.isSome || r.child.isSome || Personal.has2555 r ||
      s.residence.source?.isSome || s.adjustments.otherSubtractions + s.adjustments.otherAdditions != 0 then
    throw "Use one personal discharge by a resident. Review prior credits, other income and duplicated adjustments"
  let u ← impact x.ledger false
  let c ← impact x.ledger true
  let delta := (c.finding.taxable:Int) - u.finding.taxable
  let base := {r.base with
    household := {h with otherIncome := u.finding.taxable},
    california := {s with adjustments := Personal.supportAdjustment s.adjustments delta}}
  let y ← Personal.calculate {r with base}
  return ⟨u,c,y⟩

def shortSale (bankruptcy : Bool) : Request :=
  let d := Facts.mk 2025 true bankruptcy bankruptcy 745000 900000 115000 0 false false
    (.residence ⟨735000,625000,true,false,false,0⟩)
  let b : Book := ⟨{eligibleBasisAfterElection := 50000},⟨60000,10000,0,60000⟩⟩
  ⟨Cases.baseline,⟨d,b,b,true⟩⟩

def limited (q : Nat) : Request :=
  let d := Facts.mk 2025 true false false 16000 (16000-q) 8000 0 false false .ordinary
  let b : Book := ⟨{business := [100,900]},⟨1000,8000,0,1000⟩⟩
  ⟨Cases.baseline,⟨d,b,b,true⟩⟩

def forgiveness (eligible : Bool) : Request :=
  let b := limited 0
  let kind := if eligible then Loan.privateEducation140 true else .other
  {b with ledger := {b.ledger with debt := {b.ledger.debt with purpose := .student {lender := kind}}}}

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem short_sale_order :
    let f := fun b => (complete (shortSale b)).toOption.map
      (fun d => (d.federal.finding.qualifiedHome,d.owner.federal.line.agi,d.owner.california.worldAGI))
    f false = some (5000,210000,215000) ∧ f true = some (0,100000,100000) := by decide +kernel

theorem before_tax_attributes :
    (complete (limited 3000)).toOption.map (fun d =>
      (d.owner.federal.line.agi,d.federal.finding.insolvent,d.state.finding.taxable,
       d.state.creditReductions?)) =
        some (105000,3000,5000,some ⟨1000000,[33300000,299700000]⟩) := by decide +kernel

theorem student_relief :
    (complete (forgiveness true)).toOption.map (·.owner.california.worldAGI) = some 100000 ∧
    (complete (forgiveness false)).toOption.map (·.owner.california.worldAGI) = some 108000 :=
    by decide +kernel

end TaxLaw.Cancellation
