import TaxLaw.IncrementAndCountyCash
import TaxLaw.FundChange

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
deriving instance Repr, ToJson, FromJson for Allot.SecondClass

structure NegativeCounty where
  former9775Negative : Bool
  year : Nat
  reduction2010 : Nat
  calculated2011 : Nat
  calculated2012 : Nat
  fromPriorApplied : Nat
  deriving Repr, ToJson, FromJson

def priorNegativeSum (q : NegativeCounty) : List Finding :=
  let ok := q.former9775Negative
  let first := ok && q.year == 2011
  let next := ok && q.year == 2012
  let smaller := min q.reduction2010 q.calculated2011
  [instructionIf ok "Former section 97.75 negative sum as of September 19, 1983.",
   amountIf first smaller,
   amountIf first q.reduction2010,
   amountIf first q.calculated2011,
   amountIf next (min smaller q.calculated2012),
   amountIf next smaller,
   amountIf next q.calculated2012,
   amountIf (ok && (q.year == 2013 || q.year == 2014)) q.fromPriorApplied,
   amountIf (ok && q.year >= 2015) 0]

def successorDistrictAmount (q : Bool × Bool × Nat × Nat) : List Finding :=
  let ok := q.1 && q.2.1
  [amountIf ok (q.2.2.1+q.2.2.2) ++ instructionIf ok "Qualifying city under section 98 or 98.02 succeeds by section 57087.3 merger.",
   instructionIf ok "Confirm auditor's duty to transfer merged subsidiary district allocation."]

def orangePlanAdjustment (q : Nat × Bool × Bool × Bool) : List Finding :=
  let ready := q.2.1 && (q.2.2.1 || q.2.2.2)
  let initial := ready && q.1 == 1996
  [amountIf initial 4000000 ++ amountIf initial 8000000 ++
     instructionIf initial "Decrease flood control and harbors, beaches and parks each by first amount. Add combined amount to Orange County." ++
     instructionIf (ready && 1997 <= q.1 && q.1 <= 2015) "Retain adjustments.",
   instructionIf (ready && q.1 >= 2016) "Recompute as if prior-year transfer had never applied.",
   instructionIf ready "Confirmed bankruptcy adjustment plan SA-94-22272-JR or appointed statutory trustee."]

def courtInvalidation (q : Allot.SecondClass) : List Finding :=
  let ok := q.secondClassCounty && !q.affectsSantaAnaAdversely
  let applies := ok && Allot.operative q q.fiscal
  [instructionIf applies "Redetermine deemed allocations for second-class county.",
   instructionIf applies "Disregard chapter 745 of 1995.",
   amountIf applies 4000000 ++ instructionIf applies "Reduce 1995–96 flood control and harbor fund allocations individually.",
   amountIf applies 8000000,
   instructionIf (ok && !applies && Allot.operative q (q.fiscal-1)) "First year after sunset restore prior series without adjustments.",
   instructionIf q.affectsSantaAnaAdversely "Forbid adverse action against Santa Ana River flood control.",
   instructionIf applies "Year begins after appellate invalidation through Finance determination of matching cumulative unrepaid and replacement transfers."]

structure LibraryShift where
  year : Nat
  sanDiego : Bool
  entireBoardMajorityOperative : Bool
  amountOrProcedureAndCapSpecified : Bool
  orderedByYear : Nat
  priorShifts : Nat
  deriving Repr, ToJson, FromJson

def libraryTransfer (q : LibraryShift) : Option Nat := do
  guard (q.sanDiego && q.entireBoardMajorityOperative && q.amountOrProcedureAndCapSpecified &&
    q.year >= 1999 && q.year <= 2001 && q.orderedByYear <= 3000000 && q.priorShifts+q.orderedByYear <= 9000000)
  return q.orderedByYear

def sanDiegoLibrary (q : LibraryShift) : List Finding :=
  let transfer := libraryTransfer q
  let adopted := q.sanDiego && q.entireBoardMajorityOperative && q.amountOrProcedureAndCapSpecified
  [instructionIf (adopted && q.year >= 1999 && q.year <= 2001) "Adjust prior amounts for section 96.1." ++ reviewIf (adopted && q.year >= 1999 && q.year <= 2001 && transfer.isNone) "Verify annual and aggregate ceilings.",
   optionalAmount transfer ++ instructionIf transfer.isSome "Subtract from county.",
   optionalAmount transfer ++ instructionIf transfer.isSome "Add to county free library.",
   instructionIf transfer.isSome "Exclude shifts from increments in these years." ++ instructionIf (adopted && q.year >= 2002) "Reflect prior shifts fully in later increments.",
   instructionIf adopted "Majority of entire San Diego board makes provision operative.",
   instructionIf adopted "Enactment specifies yearly amounts or method.",
   amountIf adopted (9000000 - q.priorShifts) ++ instructionIf adopted "Remaining aggregate ceiling."]

structure LocalRebalance where
  targetCounty : Bool
  year : Nat
  initialBeneficiaryBase : Nat
  currentUnadjustedBeneficiary : Nat
  countyGeneralFund : Bool
  donorInStatutoryList : Bool
  initialDonorRevenue : Nat
  listedDonorsRevenue : Nat
  currentAreaIncrements : List Int
  currentOtherAgencyWeight : Nat
  totalOtherLocalAgencyWeight : Nat
  deriving Repr, ToJson, FromJson

def suisunDebits (q : LocalRebalance) : Nat × Nat :=
  if q.countyGeneralFund then (90000,1)
  else if q.donorInStatutoryList then (173000*q.initialDonorRevenue,q.listedDonorsRevenue)
  else (0,1)

def suisunPayment (q : LocalRebalance) : List Finding :=
  let start := q.targetCounty && q.year == 1987
  let later := q.targetCounty && q.year >= 1988
  let other := start && !q.countyGeneralFund && q.donorInStatutoryList
  let (p,d) := suisunDebits q
  [instructionIf start "Initial Solano County transfer.",
   amountIf start 263000 ++ instructionIf start "Add to Suisun.",
   amountIf start 90000 ++ instructionIf start "Subtract from county general fund.",
   shareIf other p d ++ instructionIf other "Reduce listed Solano district, fund or Benicia, Dixon, Fairfield, Vacaville, Rio Vista or Vallejo pro rata.",
   shareIf later (263000*q.currentUnadjustedBeneficiary) q.initialBeneficiaryBase ++ instructionIf later "Increase Suisun by original percentage.",
   instructionIf later "Reduce each initial source by original contribution share.",
   ratioIf later p (263000*d),
   shareIf later (p*q.currentUnadjustedBeneficiary) (d*q.initialBeneficiaryBase)]

def zoologicalRevenue (q : Nat × Nat × Bool) : List Finding :=
  let received := q.2.1 > 0
  let first := q.1 == 1988 && received
  [instructionIf first "Adjust 1988–89 apportionment.",
   shareIf first q.2.1 5,
   shareIf (first && q.2.2) q.2.1 5 ++ instructionIf (first && q.2.2) "Debit agency with Public Resources Code 5541.1 vehicular recreation authority.",
   instructionIf first "Make corresponding change to city and agency annual increments.",
   instructionIf (received && q.1 >= 1989) "Include prior transfer in recurring section 96.1 bases.",
   amountIf received q.2.1 ++ instructionIf received "Eligible additional assistance under section 95(h)(2).",
   instructionIf (received && q.1 >= 1988) "Spend city allocation for zoo purposes only."]

def northSanJuanShares (q : LocalRebalance) : List Finding :=
  let first := q.targetCounty && q.year == 1993
  let later := q.targetCounty && q.year >= 1994
  let num := q.currentAreaIncrements.sum * 256
  [instructionIf first "Initial Nevada County redistribution.",
   amountIf first 56684 ++ instructionIf first "Increase North San Juan Fire Protection District receipts.",
   amountIf first 31783 ++ instructionIf first "Debit county general fund.",
   shareIf (first && q.donorInStatutoryList && !q.countyGeneralFund) (24901*q.initialDonorRevenue) q.listedDonorsRevenue,
   amountIf (later && q.year == 1994) 56684 ++ instructionIf (later && q.year == 1994) "Include initial award in prior-year district base.",
   signedShare later num 10000 ++ instructionIf later "Offset district growth by proportionate reductions to affected local agencies." ++ signedShare later (-num*q.currentOtherAgencyWeight) (10000*q.totalOtherLocalAgencyWeight)]

structure RedevelopmentRevenue where
  year : Nat
  projectMember : Bool
  assessedNow : Nat
  lastPreOrdinanceRoll : Nat
  jurisdictionRateBps : Nat
  incrementDue33670 : Bool
  stanislausAndWouldExceed : Bool
  apportionmentBeforeAmendment : Bool
  beforeJanuary2003 : Bool
  paidOffValidated33608 : Bool
  arrears2006Through2014 : Nat
  unpaidBalanceYearDollarsSince2006 : Nat
  paymentsAlreadyMade : Nat
  costsBilledToCity : Nat
  deriving Repr, ToJson, FromJson

def recoveredSchoolArrears (q : RedevelopmentRevenue) :=
  (q.arrears2006Through2014*100 + q.unpaidBalanceYearDollarsSince2006*7) - q.paymentsAlreadyMade*100

def redevelopmentExcess (q : RedevelopmentRevenue) :=
  (q.assessedNow-q.lastPreOrdinanceRoll)*q.jurisdictionRateBps

def schoolHalfUntilPaid (q : RedevelopmentRevenue) :=
  min (redevelopmentExcess q) (recoveredSchoolArrears q*200)

def restoreSchoolDebts (q : RedevelopmentRevenue) : List Finding :=
  let ok := q.projectMember && q.paidOffValidated33608
  let excess := redevelopmentExcess q
  let half := schoolHalfUntilPaid q
  [instructionIf ok "After all validated project debts paid, allocate specified city excess.",
   centsIf ok (recoveredSchoolArrears q) ++ shareIf ok half 20000 ++ instructionIf ok "School arrears for 2006–14 plus seven percent simple interest on unpaid balances from January 1, 2006.",
   shareIf ok (2*excess-half) 20000,
   shareIf ok excess 10000,
   instructionIf ok "Attribute school payment to city in other allocations.",
   amountIf ok q.costsBilledToCity ++ instructionIf ok "Auditor may charge actual reallocation costs. City must pay."]

def withholdForProject (q : RedevelopmentRevenue) : List Finding :=
  let ok := q.projectMember && q.incrementDue33670
  let alternate := ok && q.year >= 2001 && q.stanislausAndWouldExceed
  [shareIf ok (redevelopmentExcess q) 10000 ++ amountIf (!q.projectMember) 0 ++ instructionIf ok "Withdraw section 96.5 share of project increment. May allocate before jurisdiction distribution.",
   instructionIf q.apportionmentBeforeAmendment "Deem earlier apportionment correct. Amendment declares existing law.",
   instructionIf alternate "Stanislaus may determine and withdraw by rate area to avoid excess over no redevelopment.",
   instructionIf q.beforeJanuary2003 "Treat prior apportionment inconsistent with subdivision (c) as correct."]

def voluntaryLocalRate (x : Date × Nat × Nat × Nat × Bool) : List Finding :=
  let (d,waived,localValue,securedValue,isSchool) := x
  let valid := d.valid && d.year >= 1982 && d.stamp <= (Date.mk d.year 8 1).stamp && securedValue > 0
  [ratioIf valid (waived*100) securedValue ++ shareIf valid (waived*localValue) securedValue ++ instructionIf valid "Reduce section 2237(b) tax. Label jurisdiction on bill. Apply to next unsecured roll.",
   instructionIf (valid && isSchool) "No state backfill.",
   instructionIf valid "Disregard reduction in chapter allocations." ++ ratioIf (d.year == 1981) 1 4 ++ instructionIf (d.year == 1981) "Apply fraction of prior-year rate to unsecured roll."]

def rebalanceFacts (year : Nat) : LocalRebalance :=
  ⟨true,year,1000000,3000000,false,true,500000,5000000,[510000,-30000,20000],120,500⟩

def projectPayment (remaining : Nat) : RedevelopmentRevenue :=
  ⟨2025,true,20000000,10000000,20,true,false,false,false,true,remaining,10000,0,200⟩

theorem school_arrears_with_interest_cap_half :
    schoolHalfUntilPaid (projectPayment 2000) / 20000 = 2700 ∧
    schoolHalfUntilPaid (projectPayment 12000) / 20000 = 10000 := by decide +kernel

theorem library_has_separate_year_and_total_caps :
    libraryTransfer ⟨2001,true,true,true,3000000,6000000⟩ = some 3000000 ∧
    libraryTransfer ⟨2001,true,true,true,3000001,5500000⟩ = none ∧
    libraryTransfer ⟨2001,true,true,true,3000000,6000001⟩ = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
