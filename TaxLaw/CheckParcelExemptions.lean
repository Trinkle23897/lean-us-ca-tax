import TaxLaw.CheckAlternatives
import TaxLaw.ExemptFiscalPeriod
import TaxLaw.CommittedHousing
import TaxLaw.MedianIncomes

namespace TaxLaw.CheckParcelExemptions
open Lean StatutoryCheck IncomeDeductionsLaw
open California (Date)

inductive NewBenefit where
  | veteranLien | tribalLien | tribalDeed
  deriving DecidableEq

def triggeringDate (b : NewBenefit) (d : Date) :=
  d.valid && (b == .tribalDeed || (d.month == 1 && d.day == 1))

def inWindow (b : NewBenefit) (d : Date) :=
  match b with
  | .veteranLien => 2027 ≤ d.year && d.year < 2032
  | .tribalLien => 2026 ≤ d.year && d.year < 2032
  | .tribalDeed => 20260210 ≤ d.stamp && d.stamp < 20310101

def permittedDates (b : NewBenefit) (d : Date) : Prop :=
  match b with
  | .veteranLien => 2027 ≤ d.year ∧ d.year ≤ 2031
  | .tribalLien => 2026 ≤ d.year ∧ d.year ≤ 2031
  | .tribalDeed => 20260210 ≤ d.stamp ∧ d.stamp ≤ 20301231

private def checkDate : Outcome Unit :=
  .needs "Use a valid deed date or January 1 property tax lien date."

private def laterClaim : Outcome Unit :=
  .needs "The date is in the later window. Check the applicable claimant, property and procedure."

def window (b : NewBenefit) (d : Date) : Outcome Unit :=
  if !triggeringDate b d then checkDate
  else if inWindow b d then laterClaim else .outside

def windowLaw (b : NewBenefit) (d : Date) (y : Outcome Unit) : Prop :=
  (¬triggeringDate b d ∧ y = checkDate) ∨ (triggeringDate b d ∧
    ((permittedDates b d ∧ y = laterClaim) ∨ (¬permittedDates b d ∧ y = .outside)))

theorem begins_later (b : NewBenefit) (d : Date) (y : Outcome Unit) :
    window b d = y ↔ windowLaw b d y := by
  by_cases ok : triggeringDate b d
  · have h : d.valid := by simp [triggeringDate] at ok; grind
    have endDate : d.stamp < 20310101 ↔ d.stamp ≤ 20301231 := by
      simp [Date.valid] at h
      simp [Date.stamp]
      grind
    cases b <;> simp [windowLaw, window, permittedDates, inWindow, ok, endDate] <;> grind
  · simp [windowLaw, window, ok]
    exact eq_comm

theorem no_2025_trigger (b : NewBenefit) (d : Date) (valid : triggeringDate b d)
    (yr : d.year = 2025) : window b d = .outside := by
  have h : d.valid := by simp [triggeringDate] at valid; grind
  have before : d.stamp < 20260210 := by
    simp [Date.valid] at h
    simp [Date.stamp, yr]
    grind
  cases b <;> simp [window, inWindow, valid, yr, Nat.not_le.mpr before]

def starts (b : NewBenefit) := rule (windowLaw b) (window b) (begins_later b) ⟨2025,1,1⟩

/-- Only the change-of-ownership procedure under §75.21(f) takes into
    account other property already on the current or forthcoming roll. -/
structure ExemptTransfer where
  transferred : Date
  exemption : ExemptEntityKind
  previouslyExempt : Bool
  buyerUsesOtherPropertyExemptOnCurrentOrNextRoll : Bool
  sameUse : Bool
  deriving Repr, ToJson, FromJson

inductive ClaimEffect where
  | additionalClaim (required : Bool)
  | endAndEscape (on : Date) (newClaimUnder271 : Bool)
  deriving Repr, DecidableEq, ToJson

def onList (supplemental : Bool) (q : ExemptTransfer) : Bool :=
  let k := q.exemption
  let both := acquisitionClass false q.transferred k
  if supplemental then
    (both && k != .tribal) || k == .freeLibrary || k == .freeMuseum
  else both

def listedClass (s : Bool) (q : ExemptTransfer) : Prop :=
  let k := q.exemption
  k ∈ [ExemptEntityKind.college, .cemetery, .church, .religious, .exhibition, .veteransOrganization, .welfare] ∨
  (k = .publicSchool ∧ 2026 ≤ q.transferred.year) ∨ (k = .tribal ∧ ¬s) ∨
  ((k = .freeLibrary ∨ k = .freeMuseum) ∧ s)

theorem separate_lists (s : Bool) (q : ExemptTransfer) :
    onList s q = true ↔ listedClass s q := by
  cases s <;> cases h : q.exemption <;> simp [onList, acquisitionClass, listedClass, h]

def transferDate (q : ExemptTransfer) :=
  q.transferred.valid && (q.transferred.year == 2025 || q.transferred.year == 2026)

private def checkTransfer : Outcome ClaimEffect := .needs "Use a 2025 or 2026 transfer date."

def transfer (s : Bool) (q : ExemptTransfer) : Outcome ClaimEffect :=
  if !transferDate q then checkTransfer
  else if s then
    if onList true q && q.buyerUsesOtherPropertyExemptOnCurrentOrNextRoll && q.sameUse then
      .special (.additionalClaim false)
    else .ordinary (.additionalClaim true)
  else if q.previouslyExempt && onList false q then .ordinary (.endAndEscape q.transferred true)
  else .outside

def transferLaw (s : Bool) (q : ExemptTransfer) (v : Outcome ClaimEffect) : Prop :=
  (¬transferDate q ∧ v = checkTransfer) ∨ (transferDate q ∧
   if s then
     let carry := q.sameUse ∧ listedClass true q ∧ q.buyerUsesOtherPropertyExemptOnCurrentOrNextRoll
     (carry ∧ v = .special (.additionalClaim false)) ∨ (¬carry ∧ v = .ordinary (.additionalClaim true))
   else
     let endGrant := listedClass false q ∧ q.previouslyExempt
     (endGrant ∧ v = .ordinary (.endAndEscape q.transferred true)) ∨ (¬endGrant ∧ v = .outside))

theorem exempt_transfer (s : Bool) (q : ExemptTransfer) (v : Outcome ClaimEffect) :
    transfer s q = v ↔ transferLaw s q v := by
  cases s <;> simp [transfer, transferLaw, ← separate_lists] <;> grind

def school (y : Nat) : ExemptTransfer := ⟨⟨y,1,1⟩,.publicSchool,true,true,true⟩

theorem change_in_lists :
    transfer true (school 2025) = .ordinary (.additionalClaim true) ∧
    transfer true (school 2026) = .special (.additionalClaim false) ∧
    transfer false (school 2025) = .outside ∧
    transfer false (school 2026) = .ordinary (.endAndEscape ⟨2026,1,1⟩ true) := by decide +kernel

def reassessment (s : Bool) := rule (transferLaw s) (transfer s) (exempt_transfer s) (school 2025)

/-- The applicable roll is 2025–26. A 2026 acquisition inside the
    fiscal year is possible. The annual and irrevocable-dedication
    procedures have different filing periods. -/
def qualifyingPeriod (q : ExemptRollPeriod) : Option (Date × Nat) := do
  let (reason,due,days) ← q.period false
  if due.valid && (reason != 0 || q.claim.filed.stamp > due.stamp) then
    some (due,days) else none

def refund (q : ExemptRollPeriod) (p : Date × Nat) : Outcome ParcelClaims.RollCorrection :=
  if p.1.stamp < q.claim.filed.stamp then .special (ParcelClaims.remedy q.claim (some p.1) p.2 15)
  else .ordinary (ParcelClaims.remedy q.claim (some p.1) p.2 0)

def correction (q : ExemptRollPeriod) : Outcome ParcelClaims.RollCorrection :=
  inYear q.fiscalStartYear (liftAnswer (qualifyingPeriod q) (refund q) .outside)

def correctionLaw (q : ExemptRollPeriod) (v : Outcome ParcelClaims.RollCorrection) : Prop :=
  thisYear q.fiscalStartYear (fun y => liftLaw
    (fun p => ∃ reason, q.period false = some (reason,p.1,p.2) ∧ p.1.valid ∧
      (reason = 0 → p.1.stamp < q.claim.filed.stamp)) (refund q) .outside y) v

theorem fiscal_correction (q : ExemptRollPeriod) (v : Outcome ParcelClaims.RollCorrection) :
    correction q = v ↔ correctionLaw q v := by
  unfold correction correctionLaw
  apply year_agrees
  apply lift_agrees
  rintro ⟨d,n⟩
  cases e : q.period false with
  | none => simp [qualifyingPeriod,e]
  | some x =>
    obtain ⟨k,day,num⟩ := x
    simp [qualifyingPeriod, e, and_assoc]
    grind

theorem late_retention (q : ExemptRollPeriod) (due : Date) (days : Nat)
    (late : due.stamp < q.claim.filed.stamp) :
    ∃ v, refund q (due,days) = .special v ∧
      v.retainedOnEligibleUnits = min (q.claim.fullTaxInterestAndPenaltyCents * days * 15) (25000 * 36500) ∧
      v.refundUnits + v.cancelUnits + v.retainedOnEligibleUnits = v.originallyEligibleUnits := by
  refine ⟨ParcelClaims.remedy q.claim (some due) days 15, by simp [refund,late], rfl, ?_⟩
  have e := ParcelClaims.exact_relief q.claim.fullTaxInterestAndPenaltyCents days 15 (by decide)
  cases h : q.claim.paid <;> simpa [ParcelClaims.remedy,h] using e

def acquisition := rule correctionLaw correction fiscal_correction (clinicDeadline true)

/-- A community land trust under §402.1 leasing to a lower-income household
    is a separate category in AB 2897 §6. These are family-size adjusted
    limits for the applicable unit and agency. -/
structure RentalUnit where
  receivesCredit42 : Bool
  enforceablePublicAgreement : Bool
  communityLandTrustLeasingToHousehold : Bool
  lowerIncomeAtEntryLien : Bool
  stillRentRestricted : Bool
  incomeNow : Nat
  adjusted100 : Nat
  adjusted140 : Nat
  deriving Repr, ToJson, FromJson

def rentalHistory (x : RentalUnit) : WelfareLand.UnitHistory :=
  ⟨.setAside 0,false,false,false,none,x.incomeNow,x.receivesCredit42,
    x.enforceablePublicAgreement,x.communityLandTrustLeasingToHousehold,
    x.lowerIncomeAtEntryLien,x.stillRentRestricted,x.adjusted100,x.adjusted140⟩

def continues (x : RentalUnit) : Prop :=
  x.stillRentRestricted ∧ x.lowerIncomeAtEntryLien ∧
    (((x.receivesCredit42 ∨ x.communityLandTrustLeasingToHousehold) ∧ x.incomeNow ≤ x.adjusted140) ∨
     (¬x.receivesCredit42 ∧ x.enforceablePublicAgreement ∧ x.incomeNow ≤ x.adjusted100))

def validBands (x : RentalUnit) := x.adjusted100 > 0 && x.adjusted100 ≤ x.adjusted140
private def checkIncome : Outcome Bool := .needs "Enter the published income limits for the household."

def lowerIncome (later : Bool) (x : RentalUnit) : Outcome Bool :=
  if validBands x then .ordinary (WelfareLand.stateContinue later 2025 (rentalHistory x)) else checkIncome

def incomeLaw (x : RentalUnit) (y : Outcome Bool) : Prop :=
  (¬validBands x ∧ y = checkIncome) ∨
  (validBands x ∧ ∃ b, y = .ordinary b ∧ (b = true ↔ continues x))

theorem same_rental_test (later : Bool) (x : RentalUnit) (y : Outcome Bool) :
    lowerIncome later x = y ↔ incomeLaw x y := by
  have test : WelfareLand.stateContinue later 2025 (rentalHistory x) = true ↔ continues x := by
    cases later <;> simp [WelfareLand.stateContinue, WelfareLand.creditWindow, rentalHistory, continues] <;> grind
  simp only [incomeLaw, lowerIncome, ← test]
  split <;> grind

def trustTenant : RentalUnit := ⟨false,false,true,true,true,140000,100000,140000⟩

theorem trust_limit_inclusive (later : Bool) :
    lowerIncome later trustTenant = .ordinary true ∧
    lowerIncome later {trustTenant with incomeNow := 140001} = .ordinary false ∧
    lowerIncome later {trustTenant with
      communityLandTrustLeasingToHousehold := false, enforceablePublicAgreement := true} = .ordinary false := by
  cases later <;> decide +kernel

def housing (later : Bool) := rule incomeLaw (lowerIncome later) (same_rental_test later) trustTenant

/-- RTC §214.02(d) disregards activities and leases that meet all its
    requirements. Other uses require an assessment of exclusivity. -/
structure Use where
  furthersConservationPlan : Bool
  unrelatedBusinessIncome : Bool
  deriving Repr, ToJson, FromJson

structure Preserve where
  listedScientificOrCharitableOwnerAndOperator : Bool
  meets214 : Bool
  preservationPrimaryInterest : Bool
  exclusiveQualifyingUseApartFromListedUses : Bool
  publicAccessWithReasonableRestrictions : Bool
  reservedForDevelopment : Bool
  specifiedWholeAcresInOneCounty : Nat
  independentOfAllAdjacentTaxableOwners : Bool
  primaryPurposeAndUseInPlan : Bool
  managementGoalsActivitiesAndActions : Bool
  resourcesAndRecreationalAttributes : Bool
  threatsAndAreasOfConcern : Bool
  managementAndInspectionSchedule : Bool
  revenueActivitiesAndLeases : List Use
  deriving Repr, ToJson, FromJson

def principalTest (x : Preserve) :=
  WelfareLand.preservation false 2025
    (x.listedScientificOrCharitableOwnerAndOperator && x.meets214 && x.preservationPrimaryInterest &&
      x.exclusiveQualifyingUseApartFromListedUses && x.publicAccessWithReasonableRestrictions)
    x.reservedForDevelopment x.specifiedWholeAcresInOneCounty x.independentOfAllAdjacentTaxableOwners

def disregarded (x : Preserve) (u : Use) :=
  x.primaryPurposeAndUseInPlan && x.managementGoalsActivitiesAndActions &&
    x.resourcesAndRecreationalAttributes && x.threatsAndAreasOfConcern &&
    x.managementAndInspectionSchedule && u.furthersConservationPlan && !u.unrelatedBusinessIncome

private def remainingUses : Outcome Bool :=
  .needs "Review exclusive use with the activity or lease that §214.02(d) does not disregard."

def conservation (x : Preserve) : Outcome Bool :=
  if !principalTest x then .outside
  else if x.revenueActivitiesAndLeases.all (disregarded x) then .ordinary true
  else remainingUses

def areaConditions (x : Preserve) : Prop :=
  ¬x.reservedForDevelopment ∧ x.publicAccessWithReasonableRestrictions ∧
    x.exclusiveQualifyingUseApartFromListedUses ∧ x.preservationPrimaryInterest ∧
    x.listedScientificOrCharitableOwnerAndOperator ∧ x.meets214 ∧
    (x.specifiedWholeAcresInOneCounty ≥ 30000 → x.independentOfAllAdjacentTaxableOwners)

def compatibleUses (x : Preserve) : Prop :=
  ∀ u ∈ x.revenueActivitiesAndLeases,
    x.primaryPurposeAndUseInPlan ∧ x.managementGoalsActivitiesAndActions ∧
    x.resourcesAndRecreationalAttributes ∧ x.threatsAndAreasOfConcern ∧
    x.managementAndInspectionSchedule ∧ u.furthersConservationPlan ∧ ¬u.unrelatedBusinessIncome

def conservationLaw (x : Preserve) (y : Outcome Bool) : Prop :=
  (¬areaConditions x ∧ y = .outside) ∨ (areaConditions x ∧
    ((compatibleUses x ∧ y = .ordinary true) ∨ (¬compatibleUses x ∧ y = remainingUses)))

theorem every_other_use (x : Preserve) (y : Outcome Bool) :
    conservation x = y ↔ conservationLaw x y := by
  have land : principalTest x = true ↔ areaConditions x := by
    simp [principalTest, WelfareLand.preservation, areaConditions]
    grind
  have uses : x.revenueActivitiesAndLeases.all (disregarded x) = true ↔ compatibleUses x := by
    simp [List.all_eq_true, disregarded, and_assoc, compatibleUses]
  simp only [conservation, conservationLaw, ← land, ← uses]
  grind

def park : Preserve := ⟨true,true,true,true,true,false,30000,true,true,true,true,true,true,[⟨true,false⟩]⟩

theorem one_bad_lease_matters :
    conservation park = .ordinary true ∧
    conservation {park with independentOfAllAdjacentTaxableOwners := false} = .outside ∧
    conservation {park with revenueActivitiesAndLeases := [⟨true,false⟩,⟨false,false⟩]} =
      remainingUses := by decide +kernel

def reserve := rule conservationLaw conservation every_other_use park

/-- The time window alone does not confer an exemption. Section
    214.18(b)(2) separately directs a rental in construction to §214. -/
structure LandAcquisition where
  acquired : Date
  qualifyingRestrictionRecorded : Date
  copyProvidedToAssessor : Bool
  rentalUnderConstruction : Bool
  deriving Repr, ToJson, FromJson

structure TrustPeriod where
  lien2025WithinPeriod : Bool
  lastLienYear : Nat
  buildBy : Date
  instrumentInTimeAndFiled : Bool
  checkRentalUnder214 : Bool
  deriving Repr, DecidableEq, ToJson

def held (x : LandAcquisition) :=
  x.acquired.valid && x.acquired.year ≤ 2025 && x.qualifyingRestrictionRecorded.valid

private def checkTrust : Outcome TrustPeriod :=
  .needs "Check the acquisition by 2025 and the date of recording the qualifying restriction."

def lot (x : LandAcquisition) : Outcome TrustPeriod :=
  let yr := x.acquired.year
  if !held x then checkTrust
  else
    let byDate := (WelfareLand.developBy true x.acquired).getD x.acquired
    .ordinary ⟨yr < 2025, byDate.year - 1, byDate,
      x.copyProvidedToAssessor && x.qualifyingRestrictionRecorded.stamp ≤ (yr+1)*10000+101,
      x.rentalUnderConstruction⟩

def lotLaw (x : LandAcquisition) (v : Outcome TrustPeriod) : Prop :=
  let yr := x.acquired.year
  let endYear := if yr < 2022 then 2026 else yr+5
  (¬held x ∧ v = checkTrust) ∨ (held x ∧ ∃ a : TrustPeriod, v = .ordinary a ∧
    (a.lien2025WithinPeriod = true ↔ yr < 2022 ∨ (yr < 2025 ∧ 2025 ≤ yr+5)) ∧
    a.lastLienYear = endYear ∧ a.buildBy = ⟨endYear+1,1,1⟩ ∧
    (a.instrumentInTimeAndFiled = true ↔
      x.qualifyingRestrictionRecorded.stamp ≤ (Date.mk (yr+1) 1 1).stamp ∧ x.copyProvidedToAssessor) ∧
    a.checkRentalUnder214 = x.rentalUnderConstruction)

theorem five_following_liens (x : LandAcquisition) (v : Outcome TrustPeriod) :
    lot x = v ↔ lotLaw x v := by
  by_cases h : held x
  · have yr : x.acquired.year < 2032 := by simp [held] at h; omega
    by_cases old : x.acquired.year < 2022 <;>
      simp [lot, lotLaw, h, WelfareLand.developBy, Nat.not_le.mpr yr, old, Date.stamp] <;>
      constructor
    all_goals first
      | (rintro rfl; refine ⟨_,rfl,?_⟩; simp; grind)
      | (rintro ⟨⟨_,_,_,_,_⟩,rfl,ha,hb,hc,hd,he⟩; grind)
  · simp [lot, lotLaw, h]
    exact eq_comm

def acquired2025 : LandAcquisition := ⟨⟨2025,11,3⟩,⟨2026,1,1⟩,true,false⟩

theorem old_repeal_preserves_five_dates :
    lot acquired2025 = .ordinary ⟨false,2030,⟨2031,1,1⟩,true,false⟩ := by decide +kernel

def trustLand := rule lotLaw lot five_following_liens acquired2025

end TaxLaw.CheckParcelExemptions
