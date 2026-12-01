import TaxLaw.CheckCaliforniaRecentBenefits
import TaxLaw.CheckStateEnterprise
import TaxLaw.OneCreditForTwoTenants
import TaxLaw.TransferredFromACCompany

namespace TaxLaw.AmountRecheck
open StatutoryCheck StateCreditLaw CheckCalifornia.Recent
open California (Date)

-- RTC §17053.5(j)(3)–(4) and the October 2025 FTB CPI announcement.
def lower : Nat := (52421 * 103 + 50) / 100
theorem indexed :
    adjustedTenantLimits ⟨2025,52421,300⟩ = some (lower,2*lower,20250801) ∧
    2*lower = 107988 ∧ (104842*103+50)/100 = 107987 := by decide +kernel

-- Full year, ordinary filing unit. Screen each exclusion against the
-- remaining days in the year; use the decrease in net tax as the credit.
def fullYear (x : Renter) : Outcome Nat :=
  let units := if x.jointHeadOrSurviving then 2 else 1
  if !x.fullYearResident || !x.unmarriedOrQualifiedJointUnit ||
      x.caAGI > (units*lower : Nat) ||
      x.mainHomeRentedDays < 365-x.mainHomeRentedDays ||
      x.daysWithPersonClaimingRenter > 365-x.daysWithPersonClaimingRenter ||
      (x.exemptPremisesDays > 365-x.exemptPremisesDays && !x.possessoryTaxOrEquivalentPaid) ||
      x.eitherSpouseHomeownersExemption then .outside
  else .ordinary (x.remainingTax - (x.remainingTax - 60*units))

theorem rent_credit (x : Renter) : rent.run x = fullYear x := by
  change rentRun x = fullYear x
  cases hi : x.jointHeadOrSurviving <;>
    simp [rentRun, CheckCalifornia.ordinaryWhen, fullYear, lower, hi] <;> grind

-- RTC §17053.5(a)(2),(b),(e). The declared allocation is separately verified.
theorem months (x : TenantYear) (hx : eligibleTenant x.tenant)
    (agi : x.californiaAGIFromAllSources ≤
      (if California.narrow x.filing then lower else 2*lower : Nat)) :
    rental2025 x = x.tenant.occupancy.fullResidentMonths *
      (match x.electedShare with
       | .noClaim => 0
       | .ordinary => if California.narrow x.filing then 5 else 10
       | .jointHalf => if x.filing = .mfj then 5 else 0
       | .separateFull => if x.filing = .mfs then 10 else 0) := by
  have occupied : PersonalCredit.renterEligible x.tenant.occupancy := by
    simp [eligibleTenant] at hx
    exact hx.2
  simp only [rental2025, hx, PersonalCredit.rentGiven, occupied, ↓reduceIte,
    PersonalCredit.monthly, California.renter]
  cases h : x.filing <;> cases x.electedShare <;> simp [h, California.narrow, lower] at agi ⊢ <;>
    simp [show ¬_ < _ from Int.not_lt.mpr agi] <;> omega

theorem only_one_dollar (agi : Int) :
    (agi ≤ (2*lower : Nat) ∧ ¬ agi ≤ 107987) ↔ agi = 107988 := by
  simp [lower]; omega

private def tenant : Renter := ⟨true,true,false,30000,365,0,false,0,false,300⟩

-- Claimed (statute) versus claimable (Q4–5). Only the exclusion fact varies.
theorem competing_rental_readings :
    rentRun tenant = .ordinary 60 ∧
    rentRun {tenant with daysWithPersonClaimingRenter := 183} = .outside ∧
    rentRun {tenant with jointHeadOrSurviving := true, caAGI := 107988} = .ordinary 120 ∧
    rentRun {tenant with jointHeadOrSurviving := true, caAGI := 107988, remainingTax := 37} = .ordinary 37 ∧
    rental2025 ⟨lease 9,.single,30000,.ordinary⟩ = 45 ∧
    rental2025 ⟨lease 6,.single,30000,.ordinary⟩ = 30 ∧
    twoShares (bothRent false) = some (60,45) ∧
    twoShares {bothRent true with choice := .first} = some (120,0) := by decide +kernel

open SmallFirm CheckStateEnterprise

-- §1374(d)(7) and RTC §23809(e), expressed by a direct calendar anniversary.
def inWindow (ca : Bool) (q : Limit) : Bool :=
  let endYear := q.start.year + (if ca then 10 else 5)
  let anniversary := Date.mk endYear q.start.month q.start.day
  q.formerlyCOrTransferredCBasis && !(q.sold.stamp < q.start.stamp) &&
    (q.sold.stamp < anniversary.stamp || q.special593)

theorem window (ca : Bool) (q : Limit) (h : q.start.valid) :
    period ca q = inWindow ca q := by
  simp only [Date.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have a : ISO.afterMonths q.start (if ca then 120 else 60) =
      Date.mk (q.start.year + (if ca then 10 else 5)) q.start.month q.start.day := by
    cases ca <;> simp [ISO.afterMonths] <;> omega
  by_cases start : q.sold.stamp < q.start.stamp <;> simp [period, inWindow, a, Bool.or_comm, start] <;> grind

-- 1120-S Schedule D 16–23 / 100S Schedule D 7–12. Whole-dollar rounding.
-- Before §1.1374-10(a) the excess alone does not settle transition eligibility.
def formD (ca financial : Bool) (q : Limit) : Special :=
  let active := inWindow ca q
  let gross := if active then q.builtInGainsWithCarry-q.recognizedBuiltInLoss else 0
  let taken := min q.unrecognizedBalance (min q.taxableLimit gross)
  let offset := min q.usableCLoss taken
  let base := taken-offset
  let carry := if 19941227 ≤ q.start.stamp ∧ q.unrecognizedBalance < q.taxableLimit
               then 0 else gross-q.taxableLimit
  let due := if ca then ((if financial then 271 else 221)*base + 1250)/2500
             else (21*base+50)/100 - q.federalPermittedCredits
  ⟨active, taken, offset, base, carry, due⟩

theorem scheduleD (ca financial : Bool) (x : Limit) (h : x.start.valid) :
    gains ca financial x = formD ca financial x := by
  simp only [gains, formD, window ca x h]
  generalize (if inWindow ca x then x.builtInGainsWithCarry - x.recognizedBuiltInLoss else 0) = n
  have a : min (min n x.unrecognizedBalance) x.taxableLimit =
      min x.unrecognizedBalance (min x.taxableLimit n) := by omega
  rw [a]
  have b : ∀ u : Nat, u - min x.usableCLoss u = u - x.usableCLoss := by intro u; omega
  simp only [b]
  congr 1
  · omega
  · split <;> split <;> omega
  · cases ca <;> cases financial <;> simp [cRate, DRD.ratio] <;> omega

theorem state_entry (p : Profit) (hp : dated (basis p)) :
    corporation.run p = .ordinary (formD true p.financialCorporation (basis p)) := by
  change taxable p = Outcome.ordinary (formD true p.financialCorporation (basis p))
  have hs : (basis p).start.valid := by simp [dated] at hp; exact hp.1.2
  simp [taxable, hp, scheduleD _ _ _ hs]

theorem previous_entry (ca : Bool) (p : SubSLaw.SpecialPool) (hp : SubSLaw.checkedPool ca p) :
    SubSLaw.corporateGains ca p = some (formD ca p.financial (SubSLaw.lastC ca p)) := by
  have hs : (SubSLaw.lastC ca p).start.valid := by
    simp only [SubSLaw.checkedPool, Bool.and_eq_true] at hp
    exact hp.1.1.1.2
  simp [SubSLaw.corporateGains,hp,scheduleD _ _ _ hs]

private def anniversary (startYear : Nat) (lastDay : Bool) : Limit :=
  {seventhYear.limits with
    start := ⟨startYear,3,1⟩
    sold := if lastDay then ⟨2025,2,28⟩ else ⟨2025,3,1⟩
    federalPermittedCredits := 0}

theorem expires_on_anniversary :
    (gains false false (anniversary 2020 true)).imposed = 4200 ∧
    (gains false false (anniversary 2020 false)).imposed = 0 ∧
    (gains true false (anniversary 2015 true)).imposed = 1768 ∧
    (gains true true (anniversary 2015 true)).imposed = 2168 ∧
    (gains true false (anniversary 2015 false)).imposed = 0 ∧
    (gains true false {anniversary 2015 false with special593 := true}).imposed = 1768 ∧
    (gains true false {anniversary 2015 true with formerlyCOrTransferredCBasis := false}).imposed = 0 := by
  decide +kernel

-- The aggregate deferral recorded for a modern pool can exceed what a later
-- year can use, especially when the two ceilings tie.
theorem modern_carry (ca fin : Bool) (x : Limit) (h : 19941227 ≤ x.start.stamp) :
    (gains ca fin x).deferredByIncomeLimit > 0 ↔
      period ca x ∧ x.taxableLimit ≤ x.unrecognizedBalance ∧
        x.recognizedBuiltInLoss + x.taxableLimit < x.builtInGainsWithCarry := by
  simp [gains, show ¬ x.start.stamp < 19941227 by omega]; grind

end TaxLaw.AmountRecheck

namespace TaxLaw.CheckWorksheetFirm
open Lean StatutoryCheck SmallFirm SubSLaw AmountRecheck
open California (Date)

-- One 2025 calendar-year asset group. Character limitations, successor
-- attribution and apportionment of taxable income precede this calculation.
inductive Item where
  | sale (entry : EntryProof) (recognizedGainOrLoss : Int)
  | beforeConversion (incomeLessDeduction : Int)
  | distribution593e (income : Nat)
  deriving Repr, ToJson, FromJson

structure Line where
  day : Date
  item : Item
  deriving Repr, ToJson, FromJson

structure Pool where
  latestSElectionMade : Date
  latestFirstSYear : Date
  formerlyCIncludingPredecessor : Bool
  acquiredWithCBasis : Option Date
  values : EntryValues
  entries : List Line
  earlierCarryTo2025 : Nat
  taxableLimitOfGroup : Nat
  usableCLoss : Nat
  allowed34 : Nat
  allowedCYear39 : Nat
  installmentSoldOn : Option Date
  deriving Repr, ToJson, FromJson

def opening (q : Pool) := q.acquiredWithCBasis.getD q.latestFirstSYear
def firstIn2025 (q : Pool) : Date :=
  if (opening q).year = 2025 then opening q else ⟨2025,1,1⟩
def priorC (q : Pool) := q.formerlyCIncludingPredecessor || q.acquiredWithCBasis.isSome
def modern (q : Pool) :=
  (q.acquiredWithCBasis.getD q.latestSElectionMade).stamp ≥ 19941227 &&
    (opening q).stamp ≥ 19941227
def valid (q : Pool) :=
  (opening q).valid && q.latestFirstSYear.valid && q.latestSElectionMade.valid &&
    (opening q).year ≤ 2025 && q.latestFirstSYear.stamp ≤ (opening q).stamp &&
    (ISO.afterMonths (opening q) 60).valid && q.entries.all (fun e => e.day.valid2025) &&
    ((opening q).year < 2025 || (q.earlierCarryTo2025 == 0 && q.values.netRecognizedEarlier == 0))

def thrift : Item → Bool
  | .distribution593e amount => amount > 0
  | _ => false

def exceptional (q : Pool) :=
  q.entries.any (fun e => thrift e.item && (opening q).stamp ≤ e.day.stamp)

def limits (q : Pool) (day : Date) (unlimited : Bool) (net : Int) : Limit :=
  ⟨opening q, day, unlimited, priorC q, ceiling q.values, net.toNat, 0,
    q.taxableLimitOfGroup, q.usableCLoss, q.allowed34 + q.allowedCYear39⟩

def lineValue (q : Pool) (e : Line) : Option Int :=
  if !period false (limits q e.day (thrift e.item) 0) then some 0
  else match e.item with
    | .sale p amount => SubSLaw.recognized ⟨p, amount, 0, true⟩
    | .beforeConversion amount => some amount
    | .distribution593e n => some n

-- The statutory asymmetric burden is a signed interval restriction.
def statutoryValue (q : Pool) (e : Line) : Option Int :=
  if inWindow false (limits q e.day (thrift e.item) 0) then
    match e.item with
    | .beforeConversion amount => some amount
    | .distribution593e n => some n
    | .sale proof amount =>
      match proof with
      | .uncertain => none
      | .notPresent => some 0
      | .notEstablished => some (max amount 0)
      | .presentWithValues market basis | .substitutedFor market basis =>
        let delta := (market : Int) - basis
        some (max (min 0 delta) (min amount (max 0 delta)))
  else some 0

theorem entry_values (q : Pool) (e : Line) (h : (opening q).valid) :
    lineValue q e = statutoryValue q e := by
  have w := window false (limits q e.day (thrift e.item) 0) h
  unfold lineValue statutoryValue
  rw [w]
  cases inWindow false (limits q e.day (thrift e.item) 0) <;> simp
  cases e.item with
  | beforeConversion _ => rfl
  | distribution593e _ => rfl
  | sale proof amount =>
    cases proof <;> simp [SubSLaw.recognized, fromEntry] <;> omega

def annual (q : Pool) (net : Int) :=
  limits q (firstIn2025 q) (exceptional q) net

def classify (q : Pool) (z : Special) : Outcome Special :=
  if q.acquiredWithCBasis.isSome || exceptional q then .special z else .ordinary z

private def checkDates : Outcome Special := .needs "Check election, 2025 recognition days and prior amounts for a new group."
private def checkSale : Outcome Special := .needs "Apply sale-year law and §1.1374-4(h) to §453 payments."
private def checkHistory : Outcome Special := .needs "Check transition rules for the election or transfer."
private def checkEntry : Outcome Special := .needs "Resolve disputed opening ownership and basis evidence."

def federal (q : Pool) : Outcome Special :=
  if !priorC q then .outside
  else if q.installmentSoldOn.isSome then checkSale
  else if !valid q then checkDates
  else if !period false (annual q 0) then .outside
  else if !modern q then checkHistory
  else match q.entries.mapM (lineValue q) with
    | none => checkEntry
    | some amounts =>
      let old := if period false (limits q (firstIn2025 q) false 0) then q.earlierCarryTo2025 else 0
      classify q (gains false false (annual q (amounts.sum + old)))

def federalLaw (q : Pool) (y : Outcome Special) : Prop :=
  if ¬priorC q then y = .outside
  else if q.installmentSoldOn.isSome then y = checkSale
  else if ¬valid q then y = checkDates
  else if ¬inWindow false (annual q 0) then y = .outside
  else if ¬modern q then y = checkHistory
  else match q.entries.mapM (statutoryValue q) with
    | none => y = checkEntry
    | some amounts =>
      let carry := if inWindow false (limits q (firstIn2025 q) false 0) then q.earlierCarryTo2025 else 0
      let balance := ((q.values.totalEntryFMV : Int)-q.values.totalBasisAtEntry +
                      q.values.adjustmentsOldAccrualItems - q.values.netRecognizedEarlier).toNat
      let group := {annual q (carry + amounts.sum) with unrecognizedBalance := balance}
      y = classify q (formD false false group)

theorem federal_agrees (q : Pool) (y : Outcome Special) : federal q = y ↔ federalLaw q y := by
  unfold federal federalLaw
  by_cases c : priorC q <;> simp [c]
  · by_cases i : q.installmentSoldOn.isSome <;> simp [i]
    · exact eq_comm
    by_cases d : valid q <;> simp [d]
    · have hv : (opening q).valid := by simp [valid] at d; grind
      have w := window false (annual q 0) hv
      rw [w]
      by_cases active : inWindow false (annual q 0) <;> simp [active]
      · by_cases newPeriod : modern q <;> simp [newPeriod]
        · have same : lineValue q = statutoryValue q := funext (fun e => entry_values q e hv)
          rw [same]
          cases q.entries.mapM (statutoryValue q) with
          | none => exact eq_comm
          | some entries =>
            have start := window false (limits q (firstIn2025 q) false 0) hv
            have amount (n : Int) := scheduleD false false (annual q n) hv
            have ceiling_eq : ceiling q.values = ((q.values.totalEntryFMV : Int) -
                q.values.totalBasisAtEntry + q.values.adjustmentsOldAccrualItems).toNat -
                q.values.netRecognizedEarlier := by unfold ceiling; omega
            simp only [start, amount, ←ceiling_eq, Int.add_comm entries.sum]
            exact eq_comm
        · exact eq_comm
      · exact eq_comm
    · exact eq_comm
  · exact eq_comm

def examplePool : Pool :=
  ⟨⟨2020,12,15⟩, ⟨2021,1,1⟩, true, none, ⟨120000,20000,0,0⟩,
   [⟨⟨2025,5,1⟩, .sale (.presentWithValues 30000 10000) 44000⟩],
   0, 50000, 3000, 0, 170, none⟩
def federalGains := rule federalLaw federal federal_agrees examplePool

private def balanceCase (amount : Nat) : Pool :=
  {examplePool with
    values := ⟨120000,20000,0,100000-amount⟩
    taxableLimitOfGroup := 10000
    usableCLoss := 0
    allowedCYear39 := 0}

theorem income_and_unrealized_ceilings :
    federal (balanceCase 5000) = .ordinary ⟨true,5000,0,5000,0,1050⟩ ∧
    federal (balanceCase 10000) = .ordinary ⟨true,10000,0,10000,10000,2100⟩ ∧
    federal (balanceCase 15000) = .ordinary ⟨true,10000,0,10000,10000,2100⟩ := by
  decide +kernel

theorem taxable_entry_and_unknowns :
    federal examplePool = .ordinary ⟨true,20000,3000,17000,0,3400⟩ ∧
    federal {examplePool with usableCLoss := 0} = .ordinary ⟨true,20000,0,20000,0,4030⟩ ∧
    federal {examplePool with formerlyCIncludingPredecessor := false} = .outside ∧
    federal {examplePool with installmentSoldOn := some ⟨2023,2,3⟩} = checkSale ∧
    federal {examplePool with entries := [⟨⟨2025,5,1⟩,.sale .uncertain 44000⟩]} = checkEntry := by
  decide +kernel

private def elapsed : Pool :=
  {examplePool with latestSElectionMade := ⟨2018,11,1⟩, latestFirstSYear := ⟨2019,1,1⟩,
                    usableCLoss := 0, allowedCYear39 := 0}

theorem new_group_and_thrift_exception :
    federal elapsed = .outside ∧
    federal {elapsed with
      formerlyCIncludingPredecessor := false, acquiredWithCBasis := some ⟨2024,10,1⟩} =
        .special ⟨true,20000,0,20000,0,4200⟩ ∧
    federal {elapsed with entries := ⟨⟨2025,5,1⟩, .distribution593e 1000⟩ :: elapsed.entries} =
        .special ⟨true,1000,0,1000,0,210⟩ := by decide +kernel

theorem in_year_close_and_substitution :
    federal {elapsed with
      acquiredWithCBasis := some ⟨2020,7,4⟩
      entries := [⟨⟨2025,7,3⟩, .sale (.presentWithValues 40000 10000) 25000⟩,
                  ⟨⟨2025,7,3⟩, .sale (.substitutedFor 5000 10000) (-8000)⟩,
                  ⟨⟨2025,7,4⟩, .sale .uncertain 30000⟩]} =
      .special ⟨true,20000,0,20000,0,4200⟩ := by decide +kernel

end TaxLaw.CheckWorksheetFirm
