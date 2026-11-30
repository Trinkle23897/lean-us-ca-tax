import TaxLaw.PrincipalResidenceCertificates
import TaxLaw.BusinessCreditReturns

namespace TaxLaw.BusinessCreditsLaw
open Lean TaxCode.Individual
open PersonalCredit (MortgageUsed Adoption)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Prior deductions, AMT adjustments and claims in income precede
    §163(g). Form 5695 amounts are for separate items in one home
    after QMID, joint occupancy, subsidy and business-use tests. -/
structure HomeCreditsReturn where
  income : Personal.Input
  certificate : Option QualifiedMortgageIssue
  carried : EarlierMortgage := {}
  renovations : List PersonalCredit.Retrofit := []
  projects : List PersonalCredit.EnergyProject := []
  energyCarry : Nat := 0
  adoptions : List Adoption := []
  usAdoptionCarry : List Nat := [0,0,0,0,0]
  caAdoptionCarry : Nat := 0
  allOtherItemsAndOverlapChecked : Bool
  payments : Option Payments.Prepaid := none
  deriving ToJson, FromJson, Repr

def hasPlacement (x : HomeCreditsReturn) :=
  !x.adoptions.isEmpty || x.usAdoptionCarry.sum > 0 || x.caAdoptionCarry > 0

def homeClaimSetup (x : HomeCreditsReturn) : Option (Nat × Personal.Prepared) := do
  guard (x.allOtherItemsAndOverlapChecked && x.usAdoptionCarry.length == 5 &&
    x.renovations.all (fun p => p.inService.valid && p.nonbusinessBps ≤ 10000) &&
    x.projects.all (fun p => p.paid.valid && p.installationDone.valid &&
      (PersonalCredit.spendDate p).valid &&
      p.installationDone.stamp ≤ (PersonalCredit.spendDate p).stamp && p.nonbusinessBps ≤ 10000))
  if hasPlacement x then
    let s : PersonalCredit.Request := ⟨x.income,true,x.adoptions,x.usAdoptionCarry,x.caAdoptionCarry⟩
    let _ ← (PersonalCredit.validate s).toOption
  let current ← (x.certificate.mapM mortgageAward)
  let c := current.getD 0
  let p ← (Personal.prepare x.income).toOption
  let reduction := min c p.h.mortgageInterest.toNat
  let items := {p.state.items with mortgageDifference := p.state.items.mortgageDifference+reduction}
  let h := {p.h with mortgageInterest := p.h.mortgageInterest-reduction}
  -- §163(g) operates on deductible interest in each computation.
  let loan := p.events.homeLoan?.map fun t =>
    {t with federal := ⟨t.federal.regular-c,t.federal.minimum-c⟩}
  return (c,{p with h,state := {p.state with items},events := {p.events with homeLoan? := loan}})

structure HomeCreditAllocation where
  efficiencyApplied : Nat
  efficiencyExpired : Nat
  childReserved : Nat
  limit8396 : Nat
  mortgage : MortgageUsed
  adoptionUsed : Nat
  adoptionRefund : Nat
  adoptionExpired : Nat
  adoptionCarry : List Nat
  energyApplied : Nat
  energyCarry : Nat
  deriving DecidableEq, Repr, ToJson

/-- Forms 5695 II, 8396, 8839, 5695 I and 8812 Worksheet B.
    Child credit capable of being refunded can release tax room. -/
def allocateHomeCredits (x : HomeCreditsReturn) (magi room protectedChild certificate : Nat)
    : HomeCreditAllocation :=
  let improvements := PersonalCredit.retrofit x.renovations
  let efficiency := improvements.within1200+improvements.within2000
  let initial := PersonalCredit.spend5695 room efficiency 0
  let limit := initial.remainingRoom-protectedChild
  let m := applyMortgageRoom certificate x.carried limit
  let children := x.adoptions.map (PersonalCredit.adoption23 magi)
  let vintages := x.usAdoptionCarry ++ [(children.map (·.nonrefundable)).sum]
  let spend := min vintages.sum (limit-m.uses)
  let left := PersonalCredit.unspent spend vintages
  let finalUse := PersonalCredit.spend5695 (limit-m.uses-spend) 0 (PersonalCredit.renewable x.projects+x.energyCarry)
  ⟨initial.efficiencyAllowed,initial.efficiencyExpired,protectedChild,limit,m,spend,
   (children.map (·.refundable)).sum,left.headD 0,left.tail,
   finalUse.residentialAllowed,finalUse.residentialCarry⟩

def homeCreditsBeforeChild (q : HomeCreditAllocation) :=
  q.efficiencyApplied+q.mortgage.uses+q.adoptionUsed+q.energyApplied

def homeCreditsFederal (x : HomeCreditsReturn) (p : Personal.Prepared) (current : Nat) (itemize : Bool)
    : Personal.Federal × HomeCreditAllocation :=
  let r := Personal.federal x.income p itemize
  let l := r.line
  let h := p.h
  let f := h.filing
  let magi := l.agi+p.events.excludedWages
  let half := (p.events.selfEmployment?.map SE.adjustment).getD (A.halfSeTax h)
  let fica := (x.income.wageBases.map Wages.estimatedFICA).getD (ficaEmployee x.income.base.household)+half
  let earned := h.wages+h.seIncome-A.halfSeTax h+Personal.extraCreditPay x.income FilingCredit.ExcludedPay.actc
  let count := Personal.counts x.income h p.events.kin
  let child := D.ctcAfterPhaseout f magi count
  let foreign := Personal.has2555 x.income
  let potential := if foreign then 0 else
    min (D.actcPerChildCap*count.children) (D.actcEarnedAmount count earned fica l.eitc)
  let room := (l.incomeTaxAfterCredits+l.ctc+l.odc+r.audit.minimumCredit).toNat
  let reserve := (PersonalCredit.order room child.toNat potential.toNat 0).protectedChildBefore8839
  let spent := allocateHomeCredits x magi.toNat room reserve current
  let total := homeCreditsBeforeChild spent
  let after : Int := room-total
  let used := min child after
  let part := min used (max 0 (D.ctcPerChild*count.children-D.ctcReduction f magi))
  let comparison : Personal.RefundComparison :=
    ⟨D.actcStatute f magi count after earned fica l.eitc foreign,
      if foreign then 0 else D.actcForm f magi count after earned fica l.eitc⟩
  let refund := comparison.selected x.income.elections.childPolicy
  let extra := refund-l.actc+spent.adoptionRefund
  let t := postOwnerCredit r (total+used-l.ctc-l.odc).toNat
  let line := {t.line with
    ctc := part,odc := used-part,actc := refund,
    refundableCredits := t.line.refundableCredits+extra,netTax := t.line.netTax-extra}
  (⟨line,{t.audit with actcComparison := comparison}⟩,spent)

structure HomeownerAccount where
  mortgageUSBeforeItemization : Nat
  mortgageCABeforeItemization : Nat
  allocated : HomeCreditAllocation
  caAdoptionUsed : Nat
  caAdoptionCarry : Nat
  taxes : FamilyClaimAccount
  deriving Repr, ToJson, DecidableEq

def fileHomeCredits (x : HomeCreditsReturn) : Option HomeownerAccount := do
  let (current,p) ← homeClaimSetup x
  let election := homeCreditsFederal x p current
  let base := Personal.combineElections x.income p (fun it => (election it).1)
  let applied := (election base.federal.audit.itemizing).2
  let placed := if !hasPlacement x then p else
    let claims := {p.state.claims with adoptionCosts := x.adoptions.map PersonalCredit.stateCost,otherB := x.caAdoptionCarry}
    {p with state := {p.state with claims}}
  let out ← (Personal.checkOutput x.income placed (Personal.finish x.income placed base.federal)).toOption
  let stateUse := base.california.netTax-out.california.netTax
  let eligible := x.caAdoptionCarry+(x.adoptions.map PersonalCredit.adoptionCA).sum
  guard (stateUse ≥ 0 && stateUse ≤ eligible)
  let paid ← x.payments.mapM (fun w => (Payments.reconcile x.income out w).toOption)
  let taxes ← personalClaimAccount out paid
  let interest := p.h.mortgageInterest
  return ⟨interest.toNat,(interest+p.state.items.mortgageDifference).toNat,applied,
    stateUse.toNat,eligible-stateUse.toNat,taxes⟩

def residentialCreditRule (k : String) (x : HomeCreditsReturn) : Option (Resolution HomeownerAccount) := do
  guard (k == "US:25")
  let a ← fileHomeCredits x
  return .onlyWhen true a a

theorem residentialCredit_exact (k : String) (x : HomeCreditsReturn) (v : HomeownerAccount) :
    resolve (residentialCreditRule k) x = some v ↔ permits (residentialCreditRule k) x v :=
  prescribed_effect _ _ _

def homeWithPanels : HomeCreditsReturn :=
  let a := PersonalCredit.olderCredits
  let h := {a.income.base.household with mortgageInterest := 7500}
  let e := PersonalCredit.panels true
  {income := {a.income with base := {a.income.base with household := h}},
   certificate := some (residenceMCC 2000),carried := ⟨100,200,300⟩,
   renovations := e.renovations,projects := e.projects,adoptions := a.cases,
   usAdoptionCarry := a.priorFederal2020Through2024,caAdoptionCarry := a.priorState,
   allOtherItemsAndOverlapChecked := true,payments := some (familyPayments 4000 1000)}

def ownershipExample (rate : Nat) : HomeCreditsReturn :=
  let q := FinancingLaw.offerReturn false rate
  let x := PersonalCredit.wageOnly q.wages
  let facts := {x.base with
    household := {x.base.household with mortgageInterest := q.interestDuringCoveredPeriod},
    federalItemize := none,californiaItemize := none}
  let v : FinancingLaw.CappedProgram := ⟨2000000,[(600000,rate)],true,false,false,2025,none⟩
  let n := FinancingLaw.weightedCertificates v
  let claim := {residenceMCC rate with
    volume := v,mix := ⟨n,n,n,0,false⟩,totalPrincipal := 600000,certified := 600000,
    shareOfInterest := q.interestDuringCoveredPeriod}
  {income := {x with base := facts},certificate := some claim,allOtherItemsAndOverlapChecked := true}

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem residential_credits_in_order :
    (fileHomeCredits homeWithPanels).map (fun z =>
      (z.allocated.efficiencyApplied,z.allocated.mortgage.uses,z.allocated.energyCarry,
        z.taxes.additionalChild,z.taxes.balanceDueLessRefund.map Prod.fst)) =
      some (3200,1800,9000,1700,some (-10700)) ∧
    (fileHomeCredits (ownershipExample 2000)).map
      (fun z => (z.mortgageUSBeforeItemization,z.mortgageCABeforeItemization,z.allocated.mortgage.uses)) =
      some (16000,20000,4000) ∧
    (fileHomeCredits (ownershipExample 2001)).map
      (fun z => (z.mortgageUSBeforeItemization,z.mortgageCABeforeItemization,z.allocated.mortgage.uses)) =
      some (18000,20000,2000) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
