import TaxLaw.Options
import California.Property

namespace TaxLaw.Realty
open California California.Property Lean
/-! A single whole parcel. The appraiser supplies full cash and adjusted
    factored values. No legal-entity interests or partial changes, successor
    transfers, multiple transferors or postmark adjustments. -/

inductive ChildLink where
  | born (adoptedAwayBefore18 : Bool)
  | adopted (ageAtAdoption : Nat)
  | stepOrInLaw (divorced remarriedAfterDeath : Bool)
  | foster (licensedParent legalBarrierAtAgingOut existsThroughTransfer : Bool)
  deriving Repr, ToJson, FromJson

def childLink : ChildLink → Bool
  | .born adoptedAway => !adoptedAway
  | .adopted age => age < 18
  | .stepOrInLaw divorced remarried => !divorced && !remarried
  | .foster license barrier existsNow => license && barrier && existsNow

inductive Parties where
  | parentChild (link : ChildLink)
  | grandparent (first second : ChildLink) (allNonStepLinkingParentsDeceased : Bool)
  | unrelated
  deriving Repr, ToJson, FromJson

def family : Parties → Bool
  | .parentChild link => childLink link
  | .grandparent a b deceased => childLink a && childLink b && deceased
  | .unrelated => false

theorem grandparent_condition (a b : ChildLink) (deceased : Bool) :
    family (.grandparent a b deceased) = true ↔
      childLink a = true ∧ childLink b = true ∧ deceased = true := by
  simp [family, and_assoc]

theorem adopted_as_adult (age : Nat) (h : age ≥ 18) :
    family (.parentChild (.adopted age)) = false := by
  simp [family, childLink, Nat.not_lt.mpr h]

inductive Premises where
  | home (originalExemptionEligible : Bool) (moveIn filedHomeOrVeteran : Date)
  | familyFarm (qualifyingUseByBoth : Bool)
  deriving Repr, FromJson, ToJson

inductive Fire where
  | palisades | eaton | hurst | lidia | sunset | woodley | other
  deriving DecidableEq, Repr, FromJson, ToJson

/-- RTC 63.2(f)(2), Stats. 2025 ch. 539, operative Jan 1, 2026.
    The emergency, reassessment under §170 and previously unrecorded
    change must all refer to this same event and real property. -/
structure FireRelief where
  incident : Fire
  reassessedUnder170 : Bool
  emergency : Date
  unrecordedChange : Bool
  assessmentIssued : Date
  determination : Date
  deriving Repr, FromJson, ToJson

def fireConditions (acquired : Date) (x : FireRelief) :=
  x.determination.stamp ≥ 20260101 && x.incident != .other &&
    x.reassessedUnder170 && x.unrecordedChange &&
    x.emergency.stamp ≤ x.assessmentIssued.stamp && x.emergency.stamp ≤ acquired.stamp

structure Claim where
  certifiedNoCompetingBaseTransfer : Bool
  parties : Parties
  premises : Premises
  claimDate : Date
  mailedSupplementalOrEscape : Option Date
  endOfOccupancyOrThirdPartyTransfer : Option Date
  wildfire : Option FireRelief := none
  deriving Repr, ToJson, FromJson

def extension (when : Date) (c : Claim) (months : Nat) (filed : Date) : Bool :=
  c.claimDate.stamp < 20310101 && filed.stamp < 20310101 &&
  c.wildfire.any (fireConditions when) &&
  c.mailedSupplementalOrEscape.any (fun notice => ISO.within notice months filed)

theorem fire_end (when : Date) (c : Claim) (n : Nat) (filed : Date)
    (late : c.claimDate.stamp ≥ 20310101) : extension when c n filed = false := by
  simp [extension,Nat.not_lt.mpr late]

theorem before_effective_date (when : Date) (x : FireRelief) (h : x.determination.stamp < 20260101) :
    fireConditions when x = false := by simp [fireConditions,Nat.not_le.mpr h]

def beforeEnd (c : Claim) (filed : Date) :=
  !(c.endOfOccupancyOrThirdPartyTransfer.any (fun d => d.stamp ≤ filed.stamp))

def timely (when : Date) (c : Claim) : Bool :=
  (ISO.within when 36 c.claimDate && beforeEnd c c.claimDate) ||
    c.mailedSupplementalOrEscape.any (fun notice => ISO.within notice 6 c.claimDate) ||
    extension when c 36 c.claimDate

theorem notice_extension (transfer notice : Date) (c : Claim)
    (hn : c.mailedSupplementalOrEscape = some notice) (h : ISO.within notice 6 c.claimDate = true) :
    timely transfer c = true := by simp [timely, hn, h]

def used (t : Date) : Premises → Bool
  | .home original moved _ => original && ISO.within t 12 moved
  | .familyFarm qualifies => qualifies

def timelyResidence (t : Date) (c : Claim) : Bool :=
  match c.premises with
  | .home _ _ filed => ISO.within t 12 filed || extension t c 12 filed
  | .familyFarm _ => true

def lastFiling (c : Claim) :=
  match c.premises with
  | .familyFarm _ => c.claimDate
  | .home _ _ filed => if filed.stamp > c.claimDate.stamp then filed else c.claimDate

/-- The late filing controls. A timely filing of the other form in a later
    year is not itself a reason to postpone the exclusion. -/
def prospectiveYear (t : Date) (c : Claim) :=
  let exclusion := if timely t c then t.year else c.claimDate.year
  match c.premises with
  | .home _ _ filed => max exclusion (if timelyResidence t c then t.year else filed.year)
  | .familyFarm _ => exclusion

inductive Award where
  | unavailable | retroactive | prospective (lienYear : Nat)
  deriving Repr, ToJson, DecidableEq

/-- Late filings may receive prospective relief. Filing extensions do
    not extend the occupancy test. Weekend/postmark issues need review. -/
def award (t : Date) (c : Claim) : Award :=
  if !(c.certifiedNoCompetingBaseTransfer && family c.parties && used t c.premises) then .unavailable
  else if timely t c && timelyResidence t c then .retroactive
  else if beforeEnd c (lastFiling c) then .prospective (prospectiveYear t c)
  else .unavailable

theorem retroactive_iff (t : Date) (c : Claim) :
    award t c = .retroactive ↔ c.certifiedNoCompetingBaseTransfer = true ∧
      family c.parties = true ∧ used t c.premises = true ∧
      timely t c = true ∧ timelyResidence t c = true := by
  unfold award; split <;> (try split) <;> (try split) <;> simp_all <;> grind

theorem late_home (t : Date) (c : Claim) (eligible : family c.parties = true)
    (certified : c.certifiedNoCompetingBaseTransfer = true)
    (occupied : used t c.premises = true) (late : timelyResidence t c = false)
    (stillThere : beforeEnd c (lastFiling c) = true) :
    award t c = .prospective (prospectiveYear t c) := by
  simp [award, certified, eligible, occupied, late, stillThere]

theorem incompatible_transfers (t : Date) (c : Claim)
    (h : c.certifiedNoCompetingBaseTransfer = false) : award t c = .unavailable := by
  simp [award,h]

theorem occupancy_unchanged (t : Date) (c : Claim) (x : FireRelief)
    (late : used t c.premises = false) : award t {c with wildfire := some x} = .unavailable := by
  simp [award,late]

def validateFamily (t : Date) (c : Claim) : Except String Unit := do
  let dates := c.claimDate :: (c.mailedSupplementalOrEscape.toList ++
    c.endOfOccupancyOrThirdPartyTransfer.toList)
  if dates.any (fun d => !d.valid || d.stamp < t.stamp) ||
      c.mailedSupplementalOrEscape.any (fun d => !(ISO.afterMonths d 6).valid) then
    throw "Review claim, notice and occupancy dates"
  if let .home _ move filed := c.premises then
    if !move.valid || !filed.valid || move.stamp < t.stamp || filed.stamp < t.stamp ||
        !(beforeEnd c move) then
      throw "Review principal residence and exemption dates"
  if let some x := c.wildfire then
    let some notice := c.mailedSupplementalOrEscape | throw "Missing notice for fire extension"
    if !x.emergency.valid2025 || !x.assessmentIssued.valid || !x.determination.valid ||
        x.assessmentIssued.stamp < t.stamp || notice.stamp < x.assessmentIssued.stamp ||
        x.determination.stamp < max notice.stamp (lastFiling c).stamp ||
        !(ISO.afterMonths notice 12).valid || !(ISO.afterMonths notice 36).valid then
      throw "Review official emergency, assessment and notice dates"

def familyLimit (date : Date) :=
  if date.month*100 + date.day < 216 then 1022600 else 1044586

theorem family_base (date : Date) (h : date.valid2025 = true) (base market : Nat) :
    intergenerational date base market = some (max base (market - familyLimit date)) := by
  simp only [intergenerational, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, familyLimit]
  congr 1; omega

theorem no_excess (date : Date) (h : date.valid2025 = true) (b m : Nat)
    (hm : m ≤ b + familyLimit date) : intergenerational date b m = some b := by
  rw [family_base date h]; congr 1; omega

inductive Excluded where
  | none | interspousal | spousalDeath | divorceSettlement
  | heldAsSecurityOnly | legalTitleOnly | proportionalOwnershipAllParcels
  deriving DecidableEq, ToJson, FromJson, Repr

structure Transfer where
  date : Date
  presentInterest : Bool
  beneficialUse : Bool
  substantiallyFee : Bool
  exception : Excluded
  oldFactored : Nat
  fullCash : Nat
  claim : Option Claim
  deriving Repr, ToJson, FromJson

def presumptive (t : Transfer) :=
  ownershipChange t.presentInterest t.beneficialUse t.substantiallyFee
    (t.exception == .interspousal) (t.exception != .none)

theorem transfer_conditions (t : Transfer) :
    presumptive t = true ↔ t.presentInterest = true ∧ t.beneficialUse = true ∧
      t.substantiallyFee = true ∧ t.exception = .none := by
  simp [presumptive, ownershipChange, and_assoc]; grind

structure Valuation where
  changeBeforeFamilyRelief : Bool
  award : Award
  transferDateBase : Nat
  transferDateAssessed : Nat
  /-- Must be factored forward to the lien date before use. -/
  prospectiveUnfactored : Option Nat
  /-- Market at transfer. Subject to annual adjustments if qualifying use ends. -/
  resetBaseBeforeFactoring : Option Nat
  deriving Repr, ToJson

def value (t : Transfer) (protectedBase : Nat) : Valuation :=
  let changed := presumptive t
  let a := if changed then (t.claim.map (award t.date)).getD .unavailable else .unavailable
  let base := if !changed then t.oldFactored else if a == .retroactive then protectedBase else t.fullCash
  let later := match a with | .prospective _ => some protectedBase | _ => none
  ⟨changed,a,base,min base t.fullCash,later,if a == .unavailable then none else some t.fullCash⟩

theorem spousal_no_reset (t : Transfer) (p : Nat) (s : t.exception = .interspousal) :
    (value t p).transferDateBase = t.oldFactored := by
  simp [value, presumptive, ownershipChange, s]

theorem unclaimed_reset (t : Transfer) (p : Nat)
    (event : presumptive t = true) (noclaim : t.claim = none) :
    (value t p).transferDateBase = t.fullCash := by simp [value, event, noclaim]

def transferValue (t : Transfer) : Except String Valuation := do
  let some limit := intergenerational t.date t.oldFactored t.fullCash
    | throw "2025 valid transfer date required"
  if let some claim := t.claim then validateFamily t.date claim
  return value t limit

structure Damage where
  eligibleEmergency : Bool
  landLoss : Nat
  previousLand : Nat
  buildingLoss : Nat
  previousBuilding : Nat
  deriving Repr, ToJson, FromJson

def victim (d : Damage) :=
  d.eligibleEmergency &&
    (2*d.landLoss > d.previousLand || 2*d.buildingLoss > d.previousBuilding)

theorem damage_strict (d : Damage) (a : 2*d.landLoss ≤ d.previousLand)
    (b : 2*d.buildingLoss ≤ d.previousBuilding) : victim d = false := by
  simp [victim, Nat.not_lt.mpr a, Nat.not_lt.mpr b]

structure Move where
  sold : Date
  acquired : Date
  filed : Date
  saleForConsideration : Bool
  saleReassessableAtFullCash : Bool
  bothInCalifornia : Bool
  originalOwnedOccupiedExemptOn : Date
  occupiesEligibleReplacementAtFiling : Bool
  ageAtSale : Nat
  severelyPermanentlyDisabled : Bool
  disaster : Option Damage
  priorAgeOrDisabilityTransfers : Nat
  originalAdjustedBase : Nat
  originalAdjustedFullCash : Nat
  replacementFullCash : Nat
  deriving Repr, ToJson, FromJson

def inWindow (a b : Date) := ISO.within a 24 b || ISO.within b 24 a

def claimant (x : Move) :=
  x.disaster.any victim || ((x.ageAtSale ≥ 55 || x.severelyPermanentlyDisabled) &&
    x.priorAgeOrDisabilityTransfers < 3)

theorem disaster_no_limit (x : Move) (h : x.disaster.any victim = true) :
    claimant x = true := by simp [claimant, h]

theorem use_limit (x : Move) (h : x.disaster.any victim = false)
    (n : 3 ≤ x.priorAgeOrDisabilityTransfers) : claimant x = false := by
  simp [claimant, h, Nat.not_lt.mpr n]

def moveEligible (x : Move) :=
  x.saleForConsideration && x.saleReassessableAtFullCash && x.bothInCalifornia &&
    x.occupiesEligibleReplacementAtFiling &&
    inWindow x.sold x.acquired && claimant x &&
    (x.originalOwnedOccupiedExemptOn == x.sold || inWindow x.originalOwnedOccupiedExemptOn x.acquired)

def timing (x : Move) : Timing :=
  if x.acquired.stamp ≤ x.sold.stamp then .beforeOrSame
  else if ISO.within x.sold 12 x.acquired then .firstYear else .secondYear

structure Replacement where
  award : Award
  effectiveEvent : Date
  onEvent : Nat
  prospectiveUnfactored : Option Nat
  deriving Repr, ToJson

def replace (x : Move) : Except String Replacement := do
  let relevant := [x.sold,x.acquired,x.filed,x.originalOwnedOccupiedExemptOn]
  let event := if x.sold.stamp > x.acquired.stamp then x.sold else x.acquired
  if !event.valid2025 || relevant.any (fun d => !d.valid || (d.month = 2 && d.day = 29)) ||
      x.filed.stamp < event.stamp || x.originalOwnedOccupiedExemptOn.stamp > x.sold.stamp ||
      x.disaster.any (fun d => d.landLoss > d.previousLand || d.buildingLoss > d.previousBuilding) then
    throw "Check dates, original residence, damage and adjusted comparable values"
  if !moveEligible x then return ⟨.unavailable,event,x.replacementFullCash,none⟩
  let some adjusted := replacement (x.disaster.any victim) x.priorAgeOrDisabilityTransfers
    (timing x) x.originalAdjustedBase x.originalAdjustedFullCash x.replacementFullCash
    | throw "Review prior relief"
  if ISO.within x.acquired 36 x.filed then return ⟨.retroactive,event,adjusted,none⟩
  return ⟨.prospective x.filed.year,event,x.replacementFullCash,some adjusted⟩
end TaxLaw.Realty
