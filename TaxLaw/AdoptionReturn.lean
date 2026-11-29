import TaxLaw.Adoption
import TaxLaw.KinChecks

namespace TaxLaw.PersonalCredit
open Lean TaxCode.Individual

-- Worksheet B reserves the NONREFUNDABLE floor of the child
-- credit. Spending the whole child credit first would strand part of
-- the adoption credit and suppress a refundable child credit.
structure Waterfall where
  roomForChildAndAdoption : Nat
  protectedChildBefore8839 : Nat
  adoptionNonrefundableUsed : Nat
  childNonrefundableUsed : Nat
  left : Nat
  deriving DecidableEq, Repr, ToJson

def order (room child potentialRefund adoption : Nat) : Waterfall :=
  let reserved := child-potentialRefund
  let useAdopt := min adoption (room-reserved)
  let useChild := min child (room-useAdopt)
  ⟨room,reserved,useAdopt,useChild,room-useAdopt-useChild⟩

theorem no_overlap (room child refundable adopt : Nat) :
    let w := order room child refundable adopt
    w.left + w.adoptionNonrefundableUsed + w.childNonrefundableUsed = room ∧
    min room (child-refundable) ≤ w.childNonrefundableUsed ∧
    w.adoptionNonrefundableUsed ≤ adopt := by simp only [order]; omega

structure Request where
  income : Personal.Input
  noEmployerProgramsOtherOverlapsOrUnlistedCredits : Bool
  cases : List Adoption
  priorFederal2020Through2024 : List Nat
  priorState : Nat
  deriving Repr, ToJson, FromJson

structure Application where
  usByChild : List FederalChild
  caByChild : List Nat
  used : Waterfall
  adoptionRefundable : Nat
  usCarry2021Through2025 : List Nat
  expired2020 : Nat
  caUsed : Nat
  caToCarry : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def validate (b : Request) : Except String Unit := do
  let x := b.income
  let s := x.base.california.claims
  let keys := b.cases.map Adoption.key
  if b.priorFederal2020Through2024.length != 5 || keys.eraseDups.length != keys.length then
    throw "Consolidate all attempts per child and supply one unused carry-in per year for 2020 through 2024"
  if b.cases.any (fun a => a.usedExpensesPreviousYears > 17280 ||
        a.finalYear.any (· > 2025) ||
        (a.californiaPublicCustodyAndDecree8612 && (!a.domestic || a.finalYear != some 2025)) ||
        a.costs.any (fun c => c.year > 2025 || c.reimbursedOrFunded > c.amount)) then
    throw "Check child, year, agency and reimbursements"
  if !b.noEmployerProgramsOtherOverlapsOrUnlistedCredits || Personal.has2555 x ||
    x.prior2024?.isSome || x.credits.priorAMTAvailable8801Line21 > 0 ||
    x.base.federalItemize.isNone || x.base.californiaItemize.isNone ||
    x.base.california.residence.source?.isSome ||
    x.base.household.seIncome != 0 || x.selfEmployment?.isSome ||
    s.priorAMT > 0 || !s.adoptionCosts.isEmpty || s.otherB > 0 || !s.otherState.isEmpty ||
    s.businessA > 0 || s.businessB > 0 || s.pte > 0 || s.unusedSolarAgainstAMT > 0 then
    throw "Require both deduction elections, full-year residents, adjusted deductions, no prior AMT, SE, foreign income or competing carryovers/credits"

def applyAdoption (b : Request) : Except String Application := do
  validate b
  let x := b.income
  let r ← Personal.calculate x
  let p ← Personal.prepare x
  let u := r.federal.line
  let h := p.h
  let count := Personal.counts x h r.events.kin
  let f := h.filing
  let fClaims := b.cases.map (adoption23 u.agi.toNat)
  let current := (fClaims.map FederalChild.nonrefundable).sum
  let vintages := b.priorFederal2020Through2024 ++ [current]
  let refundable := (fClaims.map FederalChild.refundable).sum
  let c := D.ctcAfterPhaseout f u.agi count
  let fica := (x.wageBases.map Wages.estimatedFICA).getD (ficaEmployee x.base.household)
  let earned := h.wages + Personal.extraCreditPay x FilingCredit.ExcludedPay.actc
  let potential := min (D.actcPerChildCap*count.children) (D.actcEarnedAmount count earned fica u.eitc)
  let room := (u.incomeTaxAfterCredits+u.ctc+u.odc).toNat
  let w := order room c.toNat potential.toNat vintages.sum
  let childRoom : Int := (room : Int)-w.adoptionNonrefundableUsed
  let actc : Personal.RefundComparison :=
    ⟨D.actcStatute f u.agi count childRoom earned fica u.eitc,
      D.actcForm f u.agi count childRoom earned fica u.eitc⟩
  if !actc.resolved x.elections.childPolicy then
    throw "Resolve the ACTC statute vs Schedule 8812 difference after Worksheet B"
  let child := min (w.childNonrefundableUsed:Int) (max 0 (D.ctcPerChild*count.children-D.ctcReduction f u.agi))
  let additional := actc.selected x.elections.childPolicy
  let credits := u.refundableCredits-u.actc+additional+refundable
  let total := u.totalTax-u.incomeTaxAfterCredits+w.left
  let l := {u with ctc := child,odc := (w.childNonrefundableUsed:Int)-child,actc := additional,
                    nonrefundableCredits := u.taxBeforeCredits-w.left,incomeTaxAfterCredits := w.left,
                    refundableCredits := credits,totalTax := total,netTax := total-credits}
  let fed : Personal.Federal := ⟨l,{r.federal.audit with actcComparison := actc}⟩
  let caClaims := b.cases.map adoptionCA
  let state := {p.state with claims := {p.state.claims with
    adoptionCosts := b.cases.map stateCost,otherB := b.priorState}}
  let t := Personal.finish x {p with state} fed
  let stateUsed := r.california.netTax-t.california.netTax
  let avail := b.priorState+caClaims.sum
  if stateUsed < 0 || stateUsed > avail then throw "State adoption credits do not reconcile"
  let unused := unspent w.adoptionNonrefundableUsed vintages
  return ⟨fClaims,caClaims,w,refundable,unused.tail,unused.headD 0,stateUsed.toNat,
    avail-stateUsed.toNat,t⟩

def fileAdoption (tribal : Bool) : Request :=
  let base := Cases.derived .hoh (Cases.familyFacts Cases.daughter)
  let e := {base.base with
              household := {base.base.household with wages := 80000},
              california := {base.base.california with claims := {}},
              federalItemize := some false,californiaItemize := some false}
  let a : Adoption := ⟨1,true,some 2025,false,true,tribal,if tribal then .indianTribe else .noFinding,
    tribal,0,true,true,[⟨2025,5000,0,true,true,false,.requiredLicensedOrDSS⟩]⟩
  ⟨{base with base := e},true,[a],[0,0,0,0,0],0⟩

def olderCredits := {fileAdoption true with priorFederal2020Through2024 := [8000,1000,0,0,0],priorState := 400}

set_option maxRecDepth 100000 in
theorem child_reallocation :
    (applyAdoption (fileAdoption false)).toOption.map (fun q => (q.owner.federal.line.actc,q.adoptionRefundable)) =
      some (0,5000) ∧
    (applyAdoption (fileAdoption true)).toOption.map (fun q => (q.owner.federal.line.actc,q.adoptionRefundable)) =
      some (1700,5000) := by decide +kernel

end TaxLaw.PersonalCredit
