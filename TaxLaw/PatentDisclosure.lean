import TaxLaw.DoneeInformation
import TaxLaw.WeeklyYear
namespace TaxLaw.Sections
open Lean
open Charity California
structure IncomeSlice where
  posted : Date
  netDollars : Int
  deriving Repr,ToJson,FromJson

structure Patent where
  donated : Date
  expires : Date
  qualifiesPropertyReducedGiftAndContemporaneousNotice : Bool
  periodOpen : Date
  periodClose : Date
  initialDeduction : Nat
  earlierWeightedNetIncome : Nat
  receipts : List IncomeSlice
  netReportedByDonee : Nat
  calendarsAndProperAllocationVerified : Bool
  deriving Repr,ToJson,FromJson

def tenEnds (p : Patent) := (ISO.afterMonths p.donated 120).stamp
def properDate (p : Patent) (entry : IncomeSlice) :=
  p.periodOpen.stamp ≤ entry.posted.stamp && entry.posted.stamp ≤ p.periodClose.stamp &&
  p.donated.stamp ≤ entry.posted.stamp && entry.posted.stamp < tenEnds p &&
    entry.posted.stamp ≤ p.expires.stamp

def reportable (p : Patent) :=
   ((p.receipts.filter (properDate p)).map IncomeSlice.netDollars).sum.toNat
def inTime (p : Patent) :=
   ipYear p.periodOpen.stamp p.periodClose.stamp p.donated.stamp (tenEnds p) &&
   p.periodOpen.stamp ≤ p.expires.stamp
def donorYear (p : Patent) := p.periodClose.year+1-p.donated.year
def increase (p : Patent) :=
  creditIP p.qualifiesPropertyReducedGiftAndContemporaneousNotice (inTime p)
    (donorYear p) (reportable p) p.netReportedByDonee
theorem time_and_reporting (p : Patent) (n : Nat) (x : IncomeSlice)
    (expired : tenEnds p ≤ x.posted.stamp ∨ p.expires.stamp < x.posted.stamp) :
    reportable {p with receipts := x::p.receipts} = reportable p ∧
    reportable {p with netReportedByDonee := n} = reportable p ∧
    increase {p with netReportedByDonee := 0} = 0 := by
  have e : properDate p x = false := by simp [properDate]; grind
  constructor
  · change (((x::p.receipts).filter (properDate p)).map IncomeSlice.netDollars).sum.toNat = _
    simp [e,reportable]
  · exact ⟨rfl,(ip_information p.qualifiesPropertyReducedGiftAndContemporaneousNotice (inTime p) (reportable p) 0 (donorYear p)).2⟩
theorem weighted_schedule (index : Nat) :
    ([100,100,90,80,70,60,50,40,30,20,10,10].getD index 0 : Nat) = 10*ipcTenths (index+1) := by
  by_cases t : index < 12
  · have h : ∀ i : Fin 12, ([100,100,90,80,70,60,50,40,30,20,10,10].getD i.val 0 : Nat)
        = 10*ipcTenths (i.val+1) := by decide +kernel
    exact h ⟨index,t⟩
  · have h : ([100,100,90,80,70,60,50,40,30,20,10,10] : List Nat)[index]? = none :=
       List.getElem?_eq_none (by simp;omega)
    simp [ipcTenths,show index+1 > 12 by omega,List.getD,h]

structure Statement8899 where
  netDuringYear : Nat
  netFromEligibleDates : Nat
  formRequired : Bool
  fields : List ListedField
  copyToDonorAndIRSNominalDate : Option Date
  donorYearIndex : Nat
  percentage : Nat
  currentWeighted : Nat
  additionalBeforeLimits : Nat
  deriving Repr,ToJson
def patentStatement (p : Patent) : Except String Statement8899 := do
  let last := p.periodClose
  if !p.calendarsAndProperAllocationVerified || !p.donated.valid || !p.expires.valid ||
     !p.periodOpen.valid || !last.valid2025 || p.donated.stamp > p.expires.stamp ||
     p.donated.stamp > last.stamp || p.periodOpen.stamp > last.stamp ||
     (p.donated.month == 2 && p.donated.day == 29) ||
     p.receipts.any (fun e => !e.posted.valid || e.posted.stamp < max p.periodOpen.stamp p.donated.stamp ||
                                e.posted.stamp > last.stamp) then
    throw "Calendar-year donor, ordinary donee year ending in 2025, legal life and recognized income required"
  let net := reportable p
  let allYear := (p.receipts.map IncomeSlice.netDollars).sum.toNat
  -- §1.6050L-2(a) tests the *year*. Subsection (b)(5)
  -- separately applies §170(m)(5),(6) to the amount reported.
  if (allYear == 0) != (net == 0) && inTime p then
    throw "Review duty to file where period limit changes whether net income is positive"
  let need := return8899 p.qualifiesPropertyReducedGiftAndContemporaneousNotice (inTime p) allYear
  let due := ISO.afterMonths {last with day := 1} 1
  let next := AccountingYear.monthEnd due.year due.month
  let weighted := increase p
  return ⟨allYear,net,need,if need then disclosure true false else [],
    if need then some next else none,donorYear p,10*ipcTenths (donorYear p),weighted,
    extraIP p.initialDeduction p.earlierWeightedNetIncome weighted⟩

def patentSample (day reported : Nat) : Patent :=
  ⟨⟨2015,9,15⟩,⟨2032,1,13⟩,true,⟨2024,10,1⟩,⟨2025,9,30⟩,5000,4200,
    [⟨⟨2025,9,5⟩,2000⟩,⟨⟨2025,9,day⟩,18000⟩],reported,true⟩
end TaxLaw.Sections
