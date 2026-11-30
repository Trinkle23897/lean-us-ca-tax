import TaxLaw.CountyServiceOffsets

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure LibraryBase where
  fiscalStart : Nat
  countyFree : Bool
  independentLibraryDistrict : Bool
  adjustment19116 : Bool
  otherwiseShiftToERAF : Nat
  unshiftedJanuary1996 : Bool
  ownRate1975To77 : Bool
  entitled1978Or79 : Bool
  receivedStateAssistance : Bool
  jointPowers1977 : Bool
  separate1977Rate : Bool
  noActualAllocationThisPart : Bool
  deriving Repr, ToJson, FromJson

def exemptLibraryShift (q : LibraryBase) :=
  !q.adjustment19116 && q.countyFree && q.unshiftedJanuary1996 &&
    (q.jointPowers1977 || (!q.ownRate1975To77 && !q.entitled1978Or79 && !q.receivedStateAssistance))

def libraryProtection (q : LibraryBase) : List Finding :=
  let covered := (q.countyFree || q.independentLibraryDistrict) && !q.adjustment19116
  let keep := covered && q.fiscalStart >= 1994
  let old := covered && q.countyFree && q.unshiftedJanuary1996
  let untouched := !q.ownRate1975To77 && !q.entitled1978Or79 && !q.receivedStateAssistance
  let excluded := old && (q.fiscalStart == 1992 || q.fiscalStart == 1993) && q.noActualAllocationThisPart
  [instructionIf keep "Protect prior free or independent library allocation from diversion to another jurisdiction.",
   amountIf covered (if exemptLibraryShift q || excluded then 0 else q.otherwiseShiftToERAF) ++ instructionIf covered "Required sections 97.2 and 97.3 shifts preserved subject to subdivision (c).",
   instructionIf q.adjustment19116 "Education Code section 19116 adjustment controls.",
   instructionIf old "County free library unshifted on January 1, 1996.",
   amountIf (old && untouched) 0 ++ instructionIf (old && untouched) "No 1975–78 separate levy, 1978–80 entitlement or listed state assistance.",
   amountIf (old && q.jointPowers1977) 0 ++ instructionIf (old && q.jointPowers1977) "Exempt 1977–78 joint powers library.",
   instructionIf (old && q.separate1977Rate && !excluded) "Section 19100 library treated as special district." ++ instructionIf excluded "Exclude from special-district status during unallocated portion.",
   instructionIf old "Declare existing law."]

def protectClaraFire (q : Nat × String × Nat × Nat) : List Finding :=
  let listed := ["Los Altos County","Santa Clara County Central","Saratoga","South Santa Clara County"].contains q.2.1
  let protect := listed && q.1 <= 1996
  [amountIf protect q.2.2.1 ++ instructionIf protect "Deem prior Santa Clara ERAF shift for listed district correct.",
   instructionIf protect "Bar correction for calculation error." ++ amountIf (listed && !protect) q.2.2.2 ++
     instructionIf (listed && !protect) "Reflect full hypothetical prior correction in later allocation."]

structure ProjectEducationTransfer where
  year : Nat
  countyMethodMatchesMaterially : Bool
  redevelopmentIncrement : Bool
  unreducedDeposit : Nat
  otherwiseDue : Nat
  areaLocalReduction : Nat
  allAffectedAreaReductions : Nat
  oldMethodAlreadyFinal : Bool
  deriving Repr, ToJson, FromJson

def projectEducationAllocation (q : ProjectEducationTransfer) : List Finding :=
  let active := q.year >= 1992 && q.redevelopmentIncrement
  let useIt := active && !(q.year == 1992 && q.oldMethodAlreadyFinal)
  [instructionIf q.countyMethodMatchesMaterially "May use countywide method reflecting growth without material area differences.",
   amountIf useIt q.unreducedDeposit ++
     instructionIf useIt "Compute ERAF as if no redevelopment diversion. Restrict deposit to education entities.",
   shareIf useIt ((q.unreducedDeposit-q.otherwiseDue)*q.areaLocalReduction) q.allAffectedAreaReductions ++
     instructionIf useIt "Deduct supplemental shift only from affected local agencies. Preserve redevelopment entitlement.",
   instructionIf (active && q.oldMethodAlreadyFinal) "Preserve actual 1992 apportionment. Reconstruct compliant 1992 base for later years."]

structure PoliceAugmentation where
  year : Nat
  formedUnderServiceAreaLaw : Date
  supervisorsGovern : Bool
  report1989Police : Bool
  solelyPolice : Bool
  policeRevenue1992 : Nat
  deriving Repr, ToJson, FromJson

def serviceRelief (q : PoliceAugmentation) : List Finding :=
  let early := q.formedUnderServiceAreaLaw.valid && q.formedUnderServiceAreaLaw.stamp < 19940701
  let board := q.supervisorsGovern && q.report1989Police
  let active := early && (board || q.solelyPolice) && q.year >= 1995
  let times := min 3 (q.year-1994)
  [shareIf active (times*q.policeRevenue1992) 3 ++ instructionIf active "Reconstruct allocations as if section 97.3(c) reduction decreased by this fraction of 1992 police augmentation.",
   ratioIf active times 3,
   ratioIf (active && q.year == 1995) 1 3,
   ratioIf (active && q.year == 1996) 2 3,
   ratioIf (active && q.year >= 1997) 1 1,
   instructionIf early "County service area formed before July 1994.",
   instructionIf (early && board) "Supervisor-governed, 1989 police protection and public safety report.",
   instructionIf (early && q.solelyPolice) "Exclusive police protection purpose."]

def assessedAndUtilityExchange (q : Bool × Nat × Nat × Nat) : List Finding :=
  let (sanLuis,year,localValue,stateValue) := q
  let yes := sanLuis && year >= 1995
  [instructionIf yes "San Luis Obispo County and ERAF exchange adjustments.",
   amountIf yes localValue ++ instructionIf yes "ERAF transfers current amount attributable to county-assessed 3750000 dollar 1993 revenue.",
   amountIf yes stateValue ++ instructionIf yes "County transfers current amount attributable to corresponding state-assessed revenue.",
   balanceIf yes ((localValue:Int)-stateValue) ++ instructionIf yes "Modify ordinary allocations by net county change."]

abbrev SchoolDepositTransfer := Bool × Bool × Nat × Nat × Nat

def schoolDepositShares (conditional : Bool) (q : SchoolDepositTransfer) : List Finding :=
  let (deposited,sb1045,pool,office,college) := q
  let yes := deposited && (!conditional || sb1045)
  let more := (office+college)*185185
  let ok := yes && more ≤ pool*100000
  [instructionIf yes "Override ordinary ERAF split for Health and Safety Code 33681.9 deposit." ++
     reviewIf (yes && !ok) "Check ordinary base shares and deposit.",
   shareIf ok (office*185185) 100000, shareIf ok (college*185185) 100000,
   shareIf ok (pool*100000-more) 100000]

def preexistingFreeLibrary (priorShift : Bool) : LibraryBase :=
  ⟨2025,true,false,false,88000,!priorShift,false,false,false,false,false,false⟩

theorem library_exception_requires_no_earlier_shift :
    exemptLibraryShift (preexistingFreeLibrary false) = true ∧
    exemptLibraryShift (preexistingFreeLibrary true) = false := by decide +kernel

theorem enacted_education_deposits_agree (payer : Bool) (p o c : Nat) :
    schoolDepositShares true (payer,true,p,o,c) = schoolDepositShares false (payer,true,p,o,c) := by
  simp [schoolDepositShares]
end TaxLaw.CorporateEarningsLaw
