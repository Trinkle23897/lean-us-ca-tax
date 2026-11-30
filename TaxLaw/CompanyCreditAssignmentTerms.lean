import TaxLaw.CreditAssignments
import TaxLaw.MilestonesAndLabor
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

structure AppliedAssignment where
  election : AssignmentYear
  assignmentDate : California.Date
  assigneeYearEnd : California.Date
  withinRemainingUsePeriod : Bool
  assigneeCurrentCapacity : Nat
  consideration : Nat
  deriving Repr, ToJson, FromJson

def affiliateCanUse (x : AppliedAssignment) : Option Nat := do
  let e := x.election
  guard (x.assignmentDate.valid && x.assigneeYearEnd.valid && e.assignmentYearBegan.stamp ≤ x.assignmentDate.stamp &&
     e.assigneeYearBegan.stamp ≤ x.assigneeYearEnd.stamp)
  let v ← transferYear e
  return if v.applicationYearReached && x.assignmentDate.stamp ≤ x.assigneeYearEnd.stamp && x.withinRemainingUsePeriod
         then min x.assigneeCurrentCapacity v.heldByAffiliate else 0

def affiliateCreditRows (q : AppliedAssignment) : List Finding :=
  let p := q.election
  let a := p.amount
  let v := transferYear p
  let used := affiliateCanUse q
  let yes := used.isSome
  let old := a.earnedTaxYear.stamp < 20080701
  let payment := yes && q.consideration > 0
  let confirmed := fun (n : Bool) => instructionIf (yes && n) "Required common control and combined inclusion satisfied."
  [amountIf yes a.face ++ reviewIf (!yes) "Check original election, dates, original unused balance and required combined participation.",
   optionalAmount used,
   instructionIf yes "Treat holder as original earner except as specified.",
   instructionIf yes "Use statutory eligibility definitions.",
   confirmed a.affiliateOriginalUnassigned,amountIf yes a.available,
   dateIf (yes && !old) a.earnedTaxYear,
   dateIf (yes && old && a.validOnFirstYearAfterCutoff) a.earnedTaxYear,
   confirmed true,confirmed old,confirmed (old && a.combinedJune2008),confirmed (old && a.combinedEndAssignmentYear),
   confirmed (!old),confirmed (!old && a.combinedEndFirstAllowedYear),confirmed (!old && a.combinedEndAssignmentYear),
   instructionIf yes "Irrevocable assignment by original return.",
   optionalAmount ((v.filter (fun _ => yes)).map (·.remaining)),
   optionalAmount used ++ instructionIf yes "Apply only in or after the assignment year, within the original carry period and §23036 limits.",
   instructionIf yes "No sale, onward transfer or reassignment.",
   instructionIf yes "Payment is optional.",
   amountIf payment q.consideration,
   instructionIf payment "No assignee deduction.",instructionIf payment "No assignor gross income.",
   instructionIf true "FTB prescribes form and manner.",
   instructionIf yes "Assignor reports prescribed information.",
   instructionIf true "Procedure and reporting guidance exempt from APA.",
   instructionIf true "FTB may address invalid assignments by regulation.",
   instructionIf yes "Joint and several tax, addition and penalty exposure on disallowance.",
   instructionIf yes "FTB may audit either taxpayer.",
   dateIf true ⟨2013,6,30⟩ ++ instructionIf true "Report to budget committee, analyst and policy committees.",
   instructionIf true "Estimate 2010 and 2011 credit use.",
   instructionIf true "Analyze effect on expansion.",
   instructionIf true "Estimate revenue loss.",
   instructionIf true "Cover all credits with focus on research, economic areas and low-income housing."]

def oppositeYearAssignment (yr : Nat) : AppliedAssignment :=
  ⟨{affiliated yr with assignmentYearBegan := ⟨2025,1,1⟩},⟨2025,1,1⟩,⟨yr,12,31⟩,true,8000,15000⟩

theorem assignment_cannot_be_used_before_transfer :
    affiliateCanUse (oppositeYearAssignment 2024) = some 0 ∧
    affiliateCanUse (oppositeYearAssignment 2025) = some 8000 := by decide +kernel

structure AnnualLaborAllocation where
  bid : LaborBid
  qualifiedAnnualFTE : Incentives.FT
  availableTax : Nat
  deriving Repr, ToJson, FromJson

def allocatedLaborRows (t : AnnualLaborAllocation) : List Finding :=
  let x := t.bid
  let fte := t.qualifiedAnnualFTE
  let hours := (fte.hourly.map (min 2000)).sum
  let weeks := fte.salaried.sum
  let units := 26000*fte.whole + 13*hours + 500*weeks
  let xYear := x.yearBeginning
  let inPeriod := xYear ≥ 2016 && xYear ≤ 2030
  let single := laborCandidate x
  let joint := (laborQueue x).filter (fun _ => units ≤ x.combinedAnnualFTE26000)
  let a := joint.getD (0,1)
  let ok := inPeriod && joint.isSome
  let credit := DRD.ratio 1 a.2 a.1
  let limit := Incentives.bidLimit xYear
  let count := fun (w : LaborCost → Bool) => countIf inPeriod ((x.costs.filter w).length)
  [amountIf inPeriod single ++ reviewIf (inPeriod && !ok) "Check share, statewide FTE limits and earlier and same-day claims.",
   instructionIf inPeriod "Apply annual payroll measures.",
   ratioIf ok units 26000,ratioIf ok hours 2000,ratioIf ok weeks 52,
   count (fun w => directAmount w > 0),
   count (fun w => w.californiaServices && 8000 ≤ w.relatedBP),
   count (fun w => w.salaried515 || 2100 ≤ w.weeklyMinutes),
   count (fun w => 2100 ≤ w.weeklyMinutes),count (·.salaried515),
   instructionIf (inPeriod && x.primaryOrFirstTier && x.initialPrimeShareBP ≥ 3500)
     "Prime contractor or qualified first-tier contractor.",
   amountIf ok (x.costs.map directAmount).sum,
   instructionIf x.programAndSuccessfulBidReduction "Statutorily eligible procurement.",
   instructionIf x.programAndSuccessfulBidReduction "Covered program.",
   ratioIf ok units 26000,amountIf inPeriod limit,
   amountIf (inPeriod && xYear < 2021) limit,amountIf (2021 ≤ xYear && xYear ≤ 2025) limit,
   amountIf (inPeriod && xYear ≥ 2026) limit,ratioIf ok x.combinedAnnualFTE26000 26000,
   shareIf ok a.1 a.2 ++ instructionIf ok "Receipt order, proportionately for same-day excess.",
   instructionIf inPeriod "FTB receipt and timeliness determination unreviewable.",
   instructionIf (ok && credit < single) "Assess disallowed credit as §19051 mathematical error.",
   instructionIf x.timelyOriginalAndNoOverlappingCredits "Timely original return.",
   awardUse (if ok then some (post (Incentives.grant credit (some 8)) t.availableTax 0) else none) (some 8),
   instructionIf x.programAndSuccessfulBidReduction "Successful bid reflects a good-faith credit reduction.",
   instructionIf (inPeriod && single > 0) "Provide credit and reduction support on request.",
   instructionIf (ok && credit > 0) "Exclude overlapping wage credits.",
   instructionIf true "FTB may regulate.",instructionIf true "Other guidance outside APA.",dateIf true ⟨2031,12,1⟩]

def creditForContractor (y : Nat) : AnnualLaborAllocation := ⟨laborBid y,⟨0,[2080],[]⟩,5000⟩

theorem pool_prorates_same_day_claims :
    ((laborQueue (laborBid 2025)).map fun z => z.1/z.2) = some 7000 ∧
    ((laborQueue (laborBid 2026)).map fun z => z.1/z.2) = some 14000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
