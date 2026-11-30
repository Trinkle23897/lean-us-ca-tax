import TaxLaw.HousingDebt
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

/- §280A. Each slice contains disjoint calendar days with identical facts.
   A personal day can be rented for purposes of (e) yet be excluded
   from the fair-rental denominator in (d)(1). -/
structure EquityLet where
  jointAcquirers : Nat := 0
  minimumYears : Nat := 0
  undividedInEntireUnitAndLand : Bool := false
  entitledToOccupyAsMainHome : Bool := false
  rentOwedToOtherOwner : Bool := false
  fairAtAgreementConsideringOccupantInterest : Bool := false
  deriving Repr, ToJson, FromJson

def qualifiedShare (x : EquityLet) := x.minimumYears > 50 && x.undividedInEntireUnitAndLand
def sharedLet (x : EquityLet) :=
  qualifiedShare x && x.jointAcquirers ≥ 2 && x.entitledToOccupyAsMainHome && x.rentOwedToOtherOwner

inductive RelativeToLet where
  | before | during | afterLet
  deriving Repr, DecidableEq, ToJson, FromJson

structure HomeDay where
  days : Nat
  rented : Bool := false
  fairOrdinaryRent : Bool := false
  byTenantAsPrincipalHome : Bool := false
  tenantHasInterest : Bool := false
  equity : EquityLet := {}
  tenantIsFamily267c4 : Bool := false
  separatePrivateUseByOwnerShareholderOrFamily : Bool := false
  reciprocalArrangement : Bool := false
  belowMarketPrivateUseOutside119 : Bool := false
  solelyQualifyingRepairs : Bool := false
  principalResidence121 : Bool := false
  timing : RelativeToLet := .during
  deriving Repr, ToJson, FromJson

def fairPaid (d : HomeDay) :=
  d.rented && if sharedLet d.equity then d.equity.fairAtAgreementConsideringOccupantInterest
              else d.fairOrdinaryRent
def principalLet (d : HomeDay) :=
  fairPaid d && d.byTenantAsPrincipalHome && (!d.tenantHasInterest || sharedLet d.equity)
def familyLet (d : HomeDay) := d.rented && (d.tenantHasInterest || d.tenantIsFamily267c4)
def ownDay (d : HomeDay) :=
  !d.solelyQualifyingRepairs && (d.separatePrivateUseByOwnerShareholderOrFamily ||
    (!principalLet d && (familyLet d || d.reciprocalArrangement || d.belowMarketPrivateUseOutside119)))

structure MainHomePeriod where
  consecutiveMonths : Nat := 0
  rentedOrHeldAtFairRateThroughout : Bool := false
  startsThisYear : Bool := false
  endsThisYear : Bool := false
  saleOrExchangeAtEnd : Bool := false
  deriving Repr, ToJson, FromJson

def longLet (x : MainHomePeriod) := x.rentedOrHeldAtFairRateThroughout &&
  x.consecutiveMonths ≥ 12 && (x.startsThisYear || x.endsThisYear)
def saleLet (x : MainHomePeriod) := x.rentedOrHeldAtFairRateThroughout &&
  x.consecutiveMonths < 12 && x.startsThisYear && x.saleOrExchangeAtEnd
def omitForCap (p : MainHomePeriod) (d : HomeDay) := d.principalResidence121 &&
  ((longLet p && d.timing != .during) || (saleLet p && d.timing == .before))
def countDays (ds : List HomeDay) (keep : HomeDay → Bool) :=
  ((ds.filter keep).map HomeDay.days).sum
def residenceDays (ds : List HomeDay) (personal : HomeDay → Bool) :=
  Interest.usedAsHome (countDays ds personal) (countDays ds fun d => fairPaid d && !personal d)
def underFifteen (ds : List HomeDay) :=
  residenceDays ds ownDay && countDays ds HomeDay.rented < 15

theorem private_rental_cutoff (ds : List HomeDay) :
    underFifteen ds ↔ countDays ds HomeDay.rented ≤ 14 ∧ 14 < countDays ds ownDay ∧
        countDays ds (fun d => fairPaid d && !ownDay d) < 10 * countDays ds ownDay := by
  simp [underFifteen,residenceDays,Interest.usedAsHome]
  omega

theorem pub527_overlap :
    let ds : List HomeDay := [
      {days:=160,rented:=true,fairOrdinaryRent:=true},
      {days:=10,rented:=true,fairOrdinaryRent:=true,separatePrivateUseByOwnerShareholderOrFamily:=true},
      {days:=7,separatePrivateUseByOwnerShareholderOrFamily:=true}]
    countDays ds fairPaid = 170 ∧ countDays ds ownDay = 17 ∧
    countDays ds (fun d => fairPaid d && !ownDay d) = 160 ∧ residenceDays ds ownDay :=
  by decide +kernel

inductive SpaceUse where
  | office | inventory | dayCare | rent | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure WorkSpace where
  exclusive : Bool := false
  regular : Bool := false
  principalBusiness : Bool := false
  administrationNoOtherSubstantialFixedSite : Bool := false
  normalBusinessMeetings : Bool := false
  detachedBusinessStructure : Bool := false
  employee : Bool := false
  employerConvenience : Bool := false
  rentedToEmployerWhileUsedForServices : Bool := false
  soleFixedSiteRetailOrWholesaleStocksOrSamples : Bool := false
  caresForChildren65PlusOrIncapableInBusiness : Bool := false
  appliedAndNotRejected : Bool := false
  registeredNotRevoked : Bool := false
  exemptFromRegistration : Bool := false
  availableHours : Nat := 0
  careHours : Nat := 0
  deriving Repr, ToJson, FromJson

def principalOffice (b : WorkSpace) := b.principalBusiness || b.administrationNoOtherSubstantialFixedSite
def businessOffice (b : WorkSpace) := b.exclusive && b.regular &&
  (principalOffice b || b.normalBusinessMeetings || b.detachedBusinessStructure) &&
  (!b.employee || b.employerConvenience) && !b.rentedToEmployerWhileUsedForServices
def licensedCare (b : WorkSpace) :=
  b.appliedAndNotRejected || b.registeredNotRevoked || b.exemptFromRegistration

/-- Calendar 2025. One separable space/use. Exclude unused days.
    The expense pool is otherwise allowable and spatially allocated in
    advance. The two offsets have already been properly allocated. -/
structure HomeUse where
  use : SpaceUse
  days : List HomeDay
  knownDisjointAndComplete : Bool
  dwellingOrAppurtenance : Bool := true
  exclusivelyHotelOrSimilar : Bool := false
  individual : Bool := true
  sCorporation : Bool := false
  duringQualifiedPeriod : Bool := false
  period : MainHomePeriod := {}
  business : WorkSpace := {}
  incomeFromUse : Nat
  currentCosts : Nat
  carryFromLastYear : Nat := 0
  independentDeductions : Nat := 0
  otherActivityCosts : Nat := 0
  qualifies162AwayExceptRentalTrade : Bool := false
  deriving Repr, ToJson, FromJson

def inDwelling (x : HomeUse) := x.dwellingOrAppurtenance && !x.exclusivelyHotelOrSimilar
def daysUsed (x : HomeUse) := countDays x.days fun d => d.rented || !d.solelyQualifyingRepairs
def allocationShare (x : HomeUse) : Nat × Nat :=
  if x.use == .dayCare && !x.business.exclusive then (x.business.careHours,x.business.availableHours)
  else if x.use == .rent && countDays x.days ownDay > 0 then
    (countDays x.days fairPaid,daysUsed x)
  else (1,1)

def canPriceUse (x : HomeUse) :=
  x.knownDisjointAndComplete && inDwelling x && (x.individual != x.sCorporation) &&
  daysUsed x > 0 && countDays x.days (fun _ => true) ≤ 365 && (allocationShare x).2 > 0 &&
  (allocationShare x).1 ≤ (allocationShare x).2 &&
  (x.use != .rent || countDays x.days HomeDay.rented > 0)
def qualifiesSpace (x : HomeUse) :=
  let b := x.business
  match x.use with
  | .office => businessOffice b
  | .inventory => b.regular && b.soleFixedSiteRetailOrWholesaleStocksOrSamples
  | .dayCare => b.regular && b.caresForChildren65PlusOrIncapableInBusiness && licensedCare b
  | .rent => !b.rentedToEmployerWhileUsedForServices
  | .other => false

def capApplies (x : HomeUse) := qualifiesSpace x &&
  (x.use != .rent || residenceDays x.days
    (fun d => ownDay d && !(x.duringQualifiedPeriod && omitForCap x.period d)))
def shortLet (x : HomeUse) := x.use == .rent && underFifteen x.days
def homeBar (x : HomeUse) := shortLet x ||
  (residenceDays x.days ownDay && !qualifiesSpace x && !x.qualifies162AwayExceptRentalTrade)
def spaceCap (x : HomeUse) := x.incomeFromUse - (x.independentDeductions + x.otherActivityCosts)

-- All amounts share denominator (allocationShare x).2. Prior unused
-- costs remain limited even if the residence test no longer applies.
def currentPool (x : HomeUse) :=
  if homeBar x then 0 else x.currentCosts * (allocationShare x).1
def carriedPool (x : HomeUse) := x.carryFromLastYear * (allocationShare x).2
def spaceDeduction (x : HomeUse) :=
  if homeBar x then 0 else
    let cap := spaceCap x * (allocationShare x).2
    let now := currentPool x
    if capApplies x then min cap (now+carriedPool x)
    else now + min (carriedPool x) (cap-now)
def unusedSpace (x : HomeUse) := currentPool x + carriedPool x - spaceDeduction x

theorem space_costs_conserved (x : HomeUse) :
    spaceDeduction x + unusedSpace x = currentPool x + carriedPool x ∧
    (capApplies x → spaceDeduction x ≤ spaceCap x * (allocationShare x).2) := by
  unfold unusedSpace spaceDeduction
  by_cases bar : homeBar x <;> by_cases limit : capApplies x <;> simp [bar,limit] <;> omega

end TaxLaw.IncomeDeductionsLaw
