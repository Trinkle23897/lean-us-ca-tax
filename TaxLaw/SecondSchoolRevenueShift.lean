import TaxLaw.CountyServiceOffsets
import TaxLaw.IncrementAndCountyCash

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure CountyCut93 where
  mayRevisionTransfer : Nat
  allMayTransfers : Nat
  taxableSales1991 : Nat
  allSales1991 : Nat
  teeterFirst1993 : Bool
  countyClass16 : Bool
  increasedQualifyingAid : Nat
  increaseOnHistoricalBasis : Nat
  cityRevenueFrom1979Aid : Nat
  totalCityRevenueFromAid : Nat
  cityPopulationJanuary : Nat
  cityFireAdjustment : Nat
  countyFireAdjustment : Nat
  countyProgram : CountyFireBudget
  deriving Repr, ToJson, FromJson

def rawCountyTransfer (q : CountyCut93) : Nat × Nat :=
  (1998000000*1000*(q.mayRevisionTransfer*q.allSales1991+q.taxableSales1991*q.allMayTransfers),
    q.allMayTransfers*q.allSales1991*2076)

def teeter1993 (q : CountyCut93) :=
  if !q.teeterFirst1993 then 0
  else if q.countyClass16 then q.increaseOnHistoricalBasis else q.increasedQualifyingAid

def transferWithCountyOffsets (q : CountyCut93) :=
  let (raw,d) := rawCountyTransfer q
  let (fire,f) := cappedFireGrant q.countyProgram
  let misc := teeter1993 q + namedFireReduction q.countyProgram.county + q.countyFireAdjustment
  ((raw-d*misc)*f-d*fire,d*f)

def cityCutBound (q : CountyCut93) :=
  let d := q.totalCityRevenueFromAid
  min (100*382500000*q.cityRevenueFrom1979Aid) (1931*q.cityPopulationJanuary*d) -
    100*d*q.cityFireAdjustment

def countyAndCity93 (q : CountyCut93) : List Finding :=
  let ok := q.allMayTransfers > 0 && q.allSales1991 > 0 && q.mayRevisionTransfer <= q.allMayTransfers &&
    q.taxableSales1991 <= q.allSales1991
  let v := rawCountyTransfer q
  let net := transferWithCountyOffsets q
  let exempt := min v.1 (teeter1993 q*v.2)
  let city := 0 < q.totalCityRevenueFromAid && q.cityRevenueFrom1979Aid <= q.totalCityRevenueFromAid
  let rule := instructionIf true
  [rule "Modify section 96.1 for 1993–94 after 1992–93 adjustments.",
   shareIf ok net.1 net.2 ++ reviewIf (!ok) "Verify county shares and denominators.",
   amountIf true 1998000000,
   rule "Finance computes county reduction.",
   ratioIf ok q.mayRevisionTransfer q.allMayTransfers ++ rule "Use LAO June 1, 1993 estimate under May revision.",
   ratioIf ok q.taxableSales1991 q.allSales1991,
   shareIf ok (1998000000*q.mayRevisionTransfer) q.allMayTransfers,
   shareIf ok (1998000000*q.taxableSales1991) q.allSales1991,
   shareIf ok v.1 v.2 ++ rule "Average components and divide by 1.038 before offsets.",
   dateIf ok ⟨1993,7,15⟩ ++ rule "Finance reports to Joint Legislative Budget Committee.",
   dateIf ok ⟨1993,8,15⟩ ++ rule "Notify county auditors.",
   shareIf (ok && q.teeterFirst1993 && !q.countyClass16) exempt v.2 ++ instructionIf q.teeterFirst1993 "Only extra non-excess school and ERAF revenue attributable to first alternative distribution.",
   shareIf (ok && q.teeterFirst1993 && q.countyClass16) exempt v.2 ++ instructionIf q.countyClass16 "Use historical accounting method.",
   instructionIf city "Reduce presumed city receipts." ++ reviewIf (!city) "Verify all-city and local attributable revenues.",
   amountIf city 288000000,
   rule "Finance determines individual city reductions.",
   amountIf city q.cityRevenueFrom1979Aid,
   ratioIf city q.cityRevenueFrom1979Aid q.totalCityRevenueFromAid,
   shareIf city (382500000*q.cityRevenueFrom1979Aid) q.totalCityRevenueFromAid,
   centsIf city (1931*q.cityPopulationJanuary),
   shareIf city (cityCutBound q) (100*q.totalCityRevenueFromAid) ++ rule "Apply cap and certified disaster adjustment.",
   dateIf city ⟨1993,7,15⟩ ++ rule "Report city amounts to legislative committee.",
   dateIf city ⟨1993,8,15⟩ ++ rule "Notify county auditors."]

structure DistrictCut93 where
  basis : Allot.Shift
  regularAllocationAdjusted : Nat
  restored13950 : Nat
  former986Numerator : Nat
  former986Denominator : Nat
  specialCountyOrSuccessor : Bool
  certifiedAttributableAfterBaseExclusions : Nat
  sacramento : Bool
  subsidiary16271 : Bool
  countyBoardGoverned : Bool
  specialFormer9865To68 : Bool
  inCountyFireReportOnly : Bool
  secondClass : Bool
  fireAugmentationPaid : Nat
  fireAugmentationDesignated : Nat
  oldReduction1992 : Nat
  deriving Repr, ToJson, FromJson

def districtBeforeRestoration (x : DistrictCut93) (year : Nat) : Nat × Nat :=
  if !Allot.shiftable93 x.basis.district then (0,1) else
  let after := x.regularAllocationAdjusted + x.restored13950 - x.basis.certified13950 - Allot.offset93 x.basis
  let (original,d) := if x.specialCountyOrSuccessor || (x.sacramento && year >= 1994)
    then (x.certifiedAttributableAfterBaseExclusions,1)
    else (after*x.former986Numerator,x.former986Denominator)
  if x.subsidiary16271 && x.basis.district.cityCouncilBoard then (38*original,d*100) else (original,d)

def fireCredit93 (x : DistrictCut93) (gross d : Nat) :=
  if !x.basis.district.fire || !Allot.shiftable93 x.basis.district then 0
  else if x.specialFormer9865To68 then gross
  else
    let paid := if x.secondClass then x.fireAugmentationDesignated else x.fireAugmentationPaid
    paid*d + (if x.countyBoardGoverned then 0 else gross-x.oldReduction1992*d)

def cutAfterFireAndPolice (x : DistrictCut93) (year : Nat) : Int × Nat :=
  let (gross,d) := districtBeforeRestoration x year
  let debit := (gross:Int)-fireCredit93 x gross d
  let police := x.basis.district.communityDistrict && x.basis.district.successorPoliceSameAreaSupervisorsRequested
  if police && debit > 0 then (max 0 (debit-104000*d),d) else (debit,d)

def specialAreaShift (x : DistrictCut93) (year : Nat) : List Finding :=
  let b := x.basis.district
  let active := year == 1993 || (year >= 1994 && x.sacramento)
  let q := active && x.basis.matchedDefinitionsAndBases && Allot.shiftable93 b
  let police := q && b.communityDistrict && b.successorPoliceSameAreaSupervisorsRequested
  let fire := q && b.fire
  let (n,d) := districtBeforeRestoration x year
  let (net,den) := cutAfterFireAndPolice x year
  [amountIf active 244000000 ++ instructionIf active "Statewide intended net special-district shift.",
   amountIf (active && !Allot.shiftable93 b) 0 ++ instructionIf (active && b.memorial1170) "Exclude section 97.32 memorial district.",
   instructionIf (active && b.hospital) "Exclude hospital district.",
   instructionIf (active && b.wholesaleWater && !b.primarilyFloodControl) "Exclude nonretail water unless flood control predominates by revenue.",
   instructionIf (active && b.transit) "Exclude transit.",
   instructionIf (active && b.police20000) "Exclude statutory police district.",
   instructionIf (active && b.multicountyJuly1979) "Exclude multicounty district as of July 1, 1979.",
   amountIf police 104000 ++ instructionIf police "Exempt first portion of reduction.",
   instructionIf police "Government Code 61000 community services formation.",
   instructionIf police "Successor of dissolved police protection district.",
   instructionIf police "Police service continues over substantially same territory.",
   instructionIf police "Supervisors requested activation by Finance.",
   dateIf (q && year == 1993) ⟨1993,9,15⟩ ++ shareIf (q && year == 1993) n d ++ instructionIf q "Use adjusted former section 98.6 share or certified school-shift attribution for named statutes or reorganization. Subsidiary of city council uses 38 percent.",
   shareIf (q && year >= 1994 && x.sacramento) n d ++ instructionIf (q && year >= 1994 && x.sacramento) "Sacramento uses certified 1994 contribution including section 100.6.",
   amountIf fire (if x.secondClass then x.fireAugmentationDesignated else x.fireAugmentationPaid) ++ instructionIf fire "Use qualifying reported fire activity and 1992 augmentation by September 15.",
   shareIf fire (fireCredit93 x n d) d ++ instructionIf fire "Independent district adds increase over prior cut. Specified former-section counties restore full paragraph (3) amount.",
   instructionIf (fire && x.inCountyFireReportOnly) "Include fire activity in county report when omitted from district report.",
   signedShare q net den ++ instructionIf q "Sum net reductions across districts for ERAF deposit.",
   dateIf (q && year == 1993) ⟨1993,9,30⟩ ++ instructionIf (q && year == 1993) "Auditor informs Finance of net result."]

structure SecondEducationShift where
  countyData : CountyCut93
  districtData : DistrictCut93
  fund : SchoolReceiptPlan
  deriving Repr, ToJson, FromJson

def addedEducationTransfer (q : SecondEducationShift) :=
  let y := q.fund.fiscalStart
  List.flatten [whenPlanApplies (y == 1993) (countyAndCity93 q.countyData),
    specialAreaShift q.districtData y,whenPlanApplies (y >= 1993) (secondEducationFund q.fund)]

def areaShift1993 (year : Nat) : SecondEducationShift :=
  let c : CountyCut93 := ⟨24,1000,62,1800,true,false,2500000,1800000,
    35000,5000000,55000,0,0,highFireSpending 1993 3200000⟩
  let p := Allot.small 2000000
  let d : DistrictCut93 := ⟨p,750000,0,15,100,false,0,false,false,false,
     false,false,true,7500,9200,45000⟩
  ⟨c,d,{smallSchoolFund 105 2 with fiscalStart := year, county := "Madera"}⟩

theorem district_independent_fire_retains_designated_augmentation :
    cutAfterFireAndPolice (areaShift1993 1993).districtData 1993 = (3580000,100) ∧
    cutAfterFireAndPolice {(areaShift1993 1993).districtData with specialFormer9865To68 := true}
     1993 = (0,100) := by decide +kernel

theorem city_transfer_within_pop_limit (q : CountyCut93) :
    cityCutBound q ≤ 1931*q.cityPopulationJanuary*q.totalCityRevenueFromAid := by
  unfold cityCutBound
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)
end TaxLaw.CorporateEarningsLaw
