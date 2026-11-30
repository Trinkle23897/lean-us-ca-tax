import TaxLaw.ShareQualification
import TaxLaw.Restructuring

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- §354(a)(2)(C) refers to former §447(d)(2)(C)(i). Require a
-- determination reflecting that cross-reference and the ownership
-- interruptions under §355(d)(6)(B). A through-date is exclusive.
structure FamilyRecapitalization where
  date : Date
  fromDate : Date
  untilDate : Date
  knownFailureDuringTest : Bool
  excludedPeriodsAndFormerReferenceSettled : Bool
  secretaryNotified : Option Date := none
  deriving Repr, FromJson, ToJson
def anniversaryBefore (d : Date) (years : Nat) : Date :=
  {d with year := d.year-years}
def familyRecap (e : FamilyRecapitalization) : Option Bool := do
  let start := anniversaryBefore e.date 5
  let endDate := ISO.afterMonths e.date 36
  guard (e.excludedPeriodsAndFormerReferenceSettled && start.valid && e.date.valid &&
    endDate.valid && e.fromDate.valid && e.untilDate.valid && e.fromDate.stamp < e.untilDate.stamp)
  if e.knownFailureDuringTest then return false
  guard (e.fromDate.stamp ≤ start.stamp && endDate.stamp ≤ e.untilDate.stamp)
  return true
def assessmentThrough (e : FamilyRecapitalization) : Option Date := do
  guard (familyRecap e == some false)
  let d ← e.secretaryNotified
  let last := ISO.afterMonths d 36
  guard (d.valid && last.valid)
  return last
def familyTrial (d : Nat) : FamilyRecapitalization :=
  ⟨⟨2025,6,15⟩,⟨2020,6,15⟩,⟨2028,6,d⟩,false,true,none⟩
theorem eight_year_window :
    familyRecap (familyTrial 14) = none ∧ familyRecap (familyTrial 15) = some true ∧
    assessmentThrough {familyTrial 14 with
      knownFailureDuringTest := true, secretaryNotified := some ⟨2026,9,16⟩} =
        some ⟨2029,9,16⟩ := by decide +kernel

inductive OwnerTransaction where
  | reorganization (form : Reorg.Kind)
  | railroad1173 | separationExchange | separationDistribution
  deriving Repr, FromJson, ToJson, DecidableEq
def separating (t : OwnerTransaction) := t == .separationExchange || t == .separationDistribution
def restrictedDG (t : OwnerTransaction) :=
  t == .reorganization .controlledD || t == .reorganization .courtG

-- One separately matched block of stock or securities. Debt principal
-- and value exclude security rights without principal, accrued interest
-- earned during the holding period, and nonparty debentures. A §306
-- stock block must be entered separately.
structure ReorganizedOwner where
  process : OwnerTransaction
  partyAndPlanOrQualifiedDistribution : Bool
  substantiallyAllAssets : Bool := false
  allPropertyDistributedUnderPlan : Bool := false
  surrenderedBasis : Nat
  oldOrdinaryStockOrRight : Bool
  receivedOrdinaryStock : Nat
  eligibleRightsWithoutPrincipal : Nat := 0
  preferredOrRight : Option (PreferenceIssue × Nat) := none
  family : Option FamilyRecapitalization := none
  regulatoryPreferenceException : Bool := false
  debtPrincipalSurrendered : Nat := 0
  debtPrincipalReceived : Nat := 0
  debtMarketValue : Nat := 0
  moneyAndOther : Nat := 0
  accruedSinceAcquisition : Nat := 0
  interestAlreadyIncluded : Nat := 0
  dividendEquivalentAfter318 : Bool := false
  sharePost1913Earnings : Nat := 0
  inExchangeFor306Stock : Bool := false
  gift : Bool := false
  compensation : Bool := false
  matchedLotAndValuationsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def allowedRoute (x : ReorganizedOwner) :=
  x.partyAndPlanOrQualifiedDistribution && match x.process with
    | .reorganization f => Reorg.shareholderRoute f x.substantiallyAllAssets x.allPropertyDistributedUnderPlan
    | _ => true
def familyExemption (x : ReorganizedOwner) : Option Bool :=
  if x.process == .reorganization .recapE then x.family.bind familyRecap else some false
def changedPreference (x : ReorganizedOwner) :=
  x.oldOrdinaryStockOrRight && !x.regulatoryPreferenceException &&
    x.preferredOrRight.any (fun s => badPreference s.1)
-- Reg. §1.356-3(c) prorates aggregate security value, including when
-- distinct received issues trade at different discounts or premiums.
def securityBoot (x : ReorganizedOwner) :=
  if x.process == .railroad1173 then 0 else
    DRD.ratio (x.debtPrincipalReceived-x.debtPrincipalSurrendered) x.debtPrincipalReceived x.debtMarketValue
def asSecurities (x : ReorganizedOwner) : Reorg.Securities :=
  let pref := (x.preferredOrRight.map Prod.snd).getD 0
  let newPreference := if changedPreference x then pref else 0
  ⟨allowedRoute x,x.accruedSinceAcquisition-x.interestAlreadyIncluded,x.moneyAndOther,securityBoot x,
    newPreference,familyExemption x == some true,
    x.receivedOrdinaryStock+x.eligibleRightsWithoutPrincipal+(x.debtMarketValue-securityBoot x)+(pref-newPreference),
    x.surrenderedBasis,x.dividendEquivalentAfter318,x.sharePost1913Earnings⟩
def ownerDeterminate (x : ReorganizedOwner) :=
  x.matchedLotAndValuationsConfirmed && x.interestAlreadyIncluded ≤ x.accruedSinceAcquisition &&
    ((x.debtMarketValue == 0) == (x.debtPrincipalReceived == 0)) &&
    (!changedPreference x || (familyExemption x).isSome) &&
    x.preferredOrRight.all (fun p => admissibleTerms p.1) &&
    (!x.oldOrdinaryStockOrRight || x.debtPrincipalSurrendered > 0 || x.receivedOrdinaryStock > 0 ||
      x.preferredOrRight.isSome || x.eligibleRightsWithoutPrincipal == 0)
def ownerEligible356 (x : ReorganizedOwner) := ownerDeterminate x && Reorg.eligibleExchange (asSecurities x)
def handled301 (x : ReorganizedOwner) :=
  x.process == .separationDistribution || x.inExchangeFor306Stock
def amount301 (x : ReorganizedOwner) :=
  if ownerEligible356 x && handled301 x then Reorg.extra (asSecurities x) else 0
def exchangeIncome (x : ReorganizedOwner) :=
  if ownerEligible356 x && !handled301 x then
    let r := Reorg.consideration (asSecurities x)
    (r.asDividend,r.exchangeGain)
  else (0,0)
theorem one_boot_channel (x : ReorganizedOwner) :
    amount301 x + (exchangeIncome x).1 + (exchangeIncome x).2 ≤ Reorg.extra (asSecurities x) ∧
    (amount301 x = 0 ∨ exchangeIncome x = (0,0)) := by
  have h := (Reorg.boot_ceiling (asSecurities x)).1
  cases a : ownerEligible356 x <;> cases b : handled301 x <;> simp [amount301,exchangeIncome,a,b,h]
def excessDebenture : ReorganizedOwner :=
  {process := .reorganization .mergerA, partyAndPlanOrQualifiedDistribution := true,surrenderedBasis := 2400,
   oldOrdinaryStockOrRight := true,receivedOrdinaryStock := 1000,debtPrincipalSurrendered := 1000,
   debtPrincipalReceived := 1500,debtMarketValue := 1575,accruedSinceAcquisition := 70,interestAlreadyIncluded := 10,
   dividendEquivalentAfter318 := true,sharePost1913Earnings := 100,matchedLotAndValuationsConfirmed := true}
theorem regulation_security_value :
    securityBoot excessDebenture = 525 ∧ exchangeIncome excessDebenture = (100,75) ∧
    (asSecurities excessDebenture).accruedInterestNotIncluded = 60 ∧
    exchangeIncome {excessDebenture with process := .railroad1173} = (0,0) ∧
    amount301 {excessDebenture with inExchangeFor306Stock := true} = 525 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
