import TaxLaw.BusinessCreditEffects

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- §45N. Check credit origination year separately from a 2025 §39 carryover.
    Months refer to eligibility during the taxable year. -/
structure RescueMember where
  fullTimeMiner : Bool
  eligibleMoreThanSixMonths : Bool
  prescribedInitialHours : Nat
  qualifyingRefresherHours : Nat
  trainingWithoutWages : Nat
  attendanceWages3306bUncapped : Nat
  deriving Repr, ToJson, FromJson

def rescueQualifies (m : RescueMember) :=
  m.fullTimeMiner && m.eligibleMoreThanSixMonths &&
    (m.prescribedInitialHours ≥ 20 || m.qualifyingRefresherHours ≥ 40)
def rescueBase (m : RescueMember) :=
  if rescueQualifies m then m.trainingWithoutWages+m.attendanceWages3306bUncapped else 0
def rescueFifths (m : RescueMember) := min 50000 (rescueBase m)
def rescuePeriod (year : Nat) := 2006 ≤ year && year ≤ 2021

structure MineEmployer where
  originationYearBegan : Nat
  employsUndergroundMinersInUS : Bool
  membersOnceEach : List RescueMember
  deriving Repr, ToJson, FromJson

def rescueCredit (s : MineEmployer) :=
  if rescuePeriod s.originationYearBegan && s.employsUndergroundMinersInUS then
    (s.membersOnceEach.map rescueFifths).sum else 0

theorem no_mining_credit_2025 (s : MineEmployer) :
    rescueCredit {s with originationYearBegan := 2025} = 0 := by
  simp [rescueCredit,rescuePeriod]

def mineRows (x : MineEmployer) : CreditRows :=
  let period := rescuePeriod x.originationYearBegan
  let allow := period && x.employsUndergroundMinersInUS
  let rows := x.membersOnceEach.filter rescueQualifies
  [[clause x.employsUndergroundMinersInUS (¬period) (.fractionalDollars (rescueCredit x) 5)],
   [fractional allow (rows.map rescueBase).sum 5],
   [money allow 10000,note allow "Cap each eligible miner separately."],
   [clause allow False (.count rows.length)],
   [note (allow && rows.any (·.prescribedInitialHours ≥ 20))
       "Full-time miner eligible more than six months through the prescribed initial course."],
   [note (allow && rows.any (·.qualifyingRefresherHours ≥ 40))
       "Full-time miner eligible more than six months through refresher training."],
   [note allow "Employer of underground miners in the United States."],
   [money allow (rows.map RescueMember.attendanceWages3306bUncapped).sum],
   [money (x.originationYearBegan > 2021) 0]]

def team (year : Nat) : MineEmployer := ⟨year,true,[⟨true,true,20,0,46000,14000⟩,⟨true,true,0,40,6000,4000⟩]⟩
theorem per_miner_cap :
    rescueCredit (team 2021) = 5 * 12000 ∧ rescueCredit (team 2022) = 0 := by decide +kernel

inductive SecurityCategory where
  | employeeChecks | access | safeguards | perimeter | monitoring
  | computerProtection | assessment | sitePlan | specifiedByRule | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ProductCategory where
  | fertilizerEPCRA | fertilizer49CFR | fertilizer33CFR
  | coveredPesticideOrIngredient | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ProtectionOutlay where
  paidOrIncurred : Date
  product : ProductCategory
  category : SecurityCategory
  dollarsForProtectionOnly : Nat
  deriving Repr, ToJson, FromJson

def coveredOutlay (e : ProtectionOutlay) :=
  e.category != .other && e.product != .other && e.paidOrIncurred.valid &&
    20080618 < e.paidOrIncurred.stamp && e.paidOrIncurred.stamp ≤ 20121231

structure ProtectedFacility where
  expenses : List ProtectionOutlay
  fivePriorYearCreditsTenths : Nat
  deriving Repr, ToJson, FromJson

def protectionPayments (f : ProtectedFacility) :=
  ((f.expenses.filter coveredOutlay).map ProtectionOutlay.dollarsForProtectionOnly).sum
def facilityRoom (f : ProtectedFacility) := 100000*10 - f.fivePriorYearCreditsTenths
def protectionTenths (f : ProtectedFacility) :=
  min (facilityRoom f) (3 * protectionPayments f)

theorem five_year_facility_limit (f : ProtectedFacility) :
    protectionTenths f + min (100000*10) f.fivePriorYearCreditsTenths ≤ 100000*10 := by
  unfold protectionTenths facilityRoom
  omega

structure FarmBusiness where
  retailPredominantlyToFarmersRanchersIncludingSpecifiedProducts : Bool
  qualifiedProductionDistributionOrApplication : Bool
  singleClaimYearAndRelatedPropertiesCombined : Bool
  facilities : List ProtectedFacility
  deriving Repr, ToJson, FromJson

def protectionCredit (b : FarmBusiness) := min (2000000*10) (b.facilities.map protectionTenths).sum

def farmRows (b : FarmBusiness) : CreditRows :=
  let xs := (b.facilities.map ProtectedFacility.expenses).flatten
  let known := b.singleClaimYearAndRelatedPropertiesCombined && xs.all (·.paidOrIncurred.valid)
  let ok := known && (b.retailPredominantlyToFarmersRanchersIncludingSpecifiedProducts ||
    b.qualifiedProductionDistributionOrApplication)
  let items := xs.filter coveredOutlay
  let expired := !xs.isEmpty && xs.all (·.paidOrIncurred.stamp > 20121231)
  let subtotal := fun (which : ProtectionOutlay → Bool) =>
    [money ok (((items.filter which).map ProtectionOutlay.dollarsForProtectionOnly).sum)]
  let cost := fun category => subtotal (fun e => e.category == category)
  let product := fun kind => subtotal (fun e => e.product == kind)
  [[clause ok expired (.fractionalDollars (protectionCredit b) 10),
    clause (¬known) False (.review "Check dates, common ownership, facility grouping and original-year allocation.")],
   [fractional ok (b.facilities.map protectionTenths).sum 10],
   [money ok 100000],
   [note ok "Subtract the same facility's credits from the five preceding years."],
   [money ok 2000000],
   [money ok (b.facilities.map protectionPayments).sum],
   cost .employeeChecks, cost .access, cost .safeguards, cost .perimeter,
   cost .monitoring, cost .computerProtection, cost .assessment, cost .sitePlan, cost .specifiedByRule,
   [note ok "Include only the portion attributable to protection of qualifying agricultural products."],
   [note ok "Eligible agricultural business."],
   [note b.retailPredominantlyToFarmersRanchersIncludingSpecifiedProducts "Qualifying retail business."],
   [note b.qualifiedProductionDistributionOrApplication "Qualifying product-related business."],
   [note ok "Require a listed common agricultural fertilizer or qualifying crop pesticide."],
   subtotal (fun e => e.product != .coveredPesticideOrIngredient),
   product .fertilizerEPCRA, product .fertilizer49CFR, product .fertilizer33CFR,
   product .coveredPesticideOrIngredient,
   [note known "Apply aggregation rules analogous to §41(f)(1) and (2)."],
   [note true "Treasury may issue implementing regulations."],
   [note true "Regulations may allocate expenditures with multiple purposes."],
   [note true "Related properties may constitute one facility."],
   [money expired 0,note (xs.any (·.paidOrIncurred.stamp > 20121231))
       "Exclude all amounts paid or incurred after December 2012."]]

def protectedLocation (year : Nat) : FarmBusiness :=
  ⟨true,false,true,[⟨[⟨⟨year,12,31⟩,.coveredPesticideOrIngredient,.employeeChecks,6000⟩],990000⟩]⟩

theorem expenditure_date_matters :
    protectionCredit (protectedLocation 2012) = 1000*10 ∧
    protectionCredit (protectedLocation 2025) = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
