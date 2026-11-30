import TaxLaw.GroceriesByEdition

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Levy
open California (Date)
namespace RetailFormats
deriving instance Repr, ToJson, FromJson for Item, Levy.Period
end RetailFormats

structure MarkingSale where
  elected : Poll
  contracted : Date
  effective : Date
  repeal : Date
  sold : Date
  localRetailSale : Bool
  product : Item
  quantity : Nat
  ordinanceCents : Nat
  boardReimbursement : Nat
  localRevenue : Nat
  usesRestricted : Bool
  period : Levy.Period
  requestedRefundOn : Option Date
  approvedOn : Date
  waiverEnds : Option Date
  deriving Repr, ToJson, FromJson

namespace MarkingSale
def advance (m : MarkingSale) := m.contracted.valid && m.effective.valid && m.contracted.stamp<m.effective.stamp
def finite (m : MarkingSale) :=
  m.repeal.valid && m.effective.stamp<m.repeal.stamp && m.repeal.stamp≤(ISO.afterMonths m.effective 60).stamp
def ordinance (m : MarkingSale) := m.advance && m.finite && superVote m.elected
def charged (m : MarkingSale) :=
  m.ordinance && m.localRetailSale && m.sold.valid && m.effective.stamp≤m.sold.stamp &&
  m.sold.stamp<m.repeal.stamp && m.ordinanceCents≤maximumCents m.product
def amount (m : MarkingSale) := if m.charged then m.quantity*m.ordinanceCents else 0
def within (m : MarkingSale) :=
  let last := (markingRefund m.period).stamp
  m.approvedOn.valid && (m.approvedOn.stamp≤last ||
    m.requestedRefundOn.any fun d=>d.valid && d.stamp≤min last m.approvedOn.stamp)
def byWaiver (m : MarkingSale) := m.approvedOn.valid && m.waiverEnds.any (fun w=>w.valid &&
  m.requestedRefundOn.any (fun d=>d.valid && d.stamp<w.stamp && d.stamp≤m.approvedOn.stamp))
def rate (m : MarkingSale) : List EstimateLine :=
  let item := m.product
  [installmentLine true m.amount,metTest (match item with | .paintCan=>true | _=>false),
   metTest (match item with | .marker ..=>true | _=>false),
   metTest (match item with | .otherInstrument | .otherSubstance=>true | _=>false)]
def years (m : MarkingSale) : List EstimateLine :=
  [metTest m.ordinance,metTest m.advance,metTest m.finite]
def earmark (m : MarkingSale) : List EstimateLine :=
  [installmentLine true m.localRevenue,installmentLine true (min m.localRevenue m.boardReimbursement),
   installmentLine true (m.localRevenue-m.boardReimbursement) ++ quarterDate true ⟨m.period.year+1,3,15⟩,
   metTest m.usesRestricted]
def claim (m : MarkingSale) : List EstimateLine :=
  let p := m.period
  let last := markingNotice p
  [quarterDate true (dueMark p.year),numbers true 15,quarterDate last.isSome (last.getD (dueMark p.year)) ++
    taxLine p.fraudOrIntent "No ordinary assessment limit.",
   quarterDate true (markingRefund p) ++ metTest (m.within || m.byWaiver) ++
     taxLine m.waiverEnds.isSome "Credit may be approved for a waived period.",
   metTest m.byWaiver,taxLine true "Adjust conflicting due dates under Part 1."]
end MarkingSale

def shopMarkers (width : Nat) : MarkingSale :=
  ⟨⟨6,9⟩,⟨2024,12,31⟩,⟨2025,1,1⟩,⟨2030,1,1⟩,⟨2025,12,2⟩,true,.marker true width,200,5,101,1000,true,
   ⟨2025,none,false,⟨2026,2,15⟩,none⟩,some ⟨2029,2,17⟩,⟨2029,3,3⟩,some ⟨2029,2,20⟩⟩

theorem materials_and_waiver :
    (shopMarkers 499).amount=0 ∧ (shopMarkers 500).amount=1000 ∧
    (shopMarkers 500).within=false ∧ (shopMarkers 500).byWaiver=true := by decide +kernel

structure DistrictPlan where
  plan : Education
  countyIntent : Bool
  districts : Poll
  schoolSelectionConfirmed : Bool
  supervisors : Nat
  specialElection : Date
  costCents : Nat
  projectedFirstYearCents : List Nat
  oneAgency : Nat
  deriving Repr, ToJson, FromJson

namespace DistrictPlan
def formed (p : DistrictPlan) := p.countyIntent || majority p.districts
def directorsReady (p : DistrictPlan) :=
  p.formed && p.schoolSelectionConfirmed && p.supervisors==5 &&
  representation p.plan.districtSeatsIncludingCountyOfficeAndCollege
def input (p : DistrictPlan) :=
  {p.plan with countyFormationAndFiveSupervisorsConfirmed:=p.directorsReady}
def result (p : DistrictPlan) := advanceCalendar p.input
def validPoll (p : DistrictPlan) :=
  let v := p.specialElection
  let x := p.result
  p.plan.adopted.valid && p.plan.certification.valid && v.valid &&
  p.plan.adopted.stamp≤v.stamp && v.stamp≤p.plan.certification.stamp &&
  x.requestedElectionFirst.all (fun d=>d.stamp≤v.stamp) && x.requestedElectionLast.all (fun d=>v.stamp≤d.stamp)
def first (p : DistrictPlan) : Option Date := do
  guard (p.validPoll && p.plan.cease6051And6201Point5.valid)
  p.result.earliestQuarterFromCertificationAndCessation
def agencyCost (p : DistrictPlan) : Option Nat := do
  guard (p.validPoll && p.directorsReady && matched p.input && validCount p.input.voters)
  if superVote p.input.voters then return 0
  let n ← p.projectedFirstYearCents[p.oneAgency]?
  let total := p.projectedFirstYearCents.sum
  guard (total>0 && (n*p.costCents)%total==0)
  return n*p.costCents/total
def charter (p : DistrictPlan) : List EstimateLine :=
  [metTest p.formed,metTest p.countyIntent,metTest (majority p.districts)]
def members (p : DistrictPlan) : List EstimateLine :=
  let xs := p.plan.districtSeatsIncludingCountyOfficeAndCollege
  [metTest p.directorsReady,numbers p.formed p.supervisors,numbers p.formed xs.sum,metTest p.schoolSelectionConfirmed,
   metTest (xs.length≥5 && xs.all (·≤1)),metTest (xs.length<5 && xs.all (·>0)),numbers p.formed xs.length]
def vote (p : DistrictPlan) : List EstimateLine :=
  [rateAtRow p.first.isSome p.plan.ratePPM 1000000,metTest p.plan.allocationPlanAndConformity,
   metTest (matched p.input),metTest (superVote p.input.voters)]
def window (p : DistrictPlan) : List EstimateLine :=
  let date := fun (d : Option Date)=>quarterDate d.isSome (d.getD p.specialElection)
  [numbers p.formed 7251,date p.result.requestedElectionFirst ++ date p.result.requestedElectionLast ++ metTest p.validPoll,
   installmentLine p.validPoll p.costCents ++ installmentLine p.agencyCost.isSome (p.agencyCost.getD 0) ++
     missingEstimate p.agencyCost.isNone "Check election and projected first-year amounts or allocation rounding.",
   date p.first]
def floor (p : DistrictPlan) : List EstimateLine :=
  let d := p.plan.cease6051And6201Point5
  [quarterDate d.valid (floorYear d),quarterDate true ⟨1993,1,1⟩,quarterDate d.valid d]
end DistrictPlan

def schoolPlan (yes : Nat) : DistrictPlan :=
  ⟨{representationTest 3 4 with voters:=⟨yes,1800⟩},false,⟨3,5⟩,true,5,⟨2025,5,15⟩,100000,[300,700],0⟩

set_option maxRecDepth 5000 in
theorem district_cost_if_election_fails :
    (schoolPlan 1199).agencyCost=some 30000 ∧ (schoolPlan 1200).agencyCost=some 0 ∧
    (schoolPlan 1199).first=none ∧ (schoolPlan 1200).first=some ⟨2025,10,1⟩ := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
