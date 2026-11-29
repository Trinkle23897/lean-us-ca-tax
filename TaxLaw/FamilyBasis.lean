import TaxLaw.DispositionBasis

namespace TaxLaw.Disposition
open SourceReading Lean
/-! Allocate separately to legally distinct interests before computing
    basis. In particular, the surviving spouse's pre-existing interest
    is a different interest from the portion acquired by inheritance. -/

inductive Passed where
  | inheritedIncludingEstate
  | lifetimeIncomeTrust (revokeAtAllTimes changeEnjoymentAtAllTimes : Bool)
  | appointmentByWill (generalWithoutAdequateConsideration : Bool)
  | communitySurvivingHalf (wholeInGrossEstatePPM : Nat)
  | otherEstateInclusion (includedBecauseDeathOwnershipOrConditions notAnnuity72OrB5 : Bool)
  | marital2044 (satisfiesLastSentencesOfB9 : Bool)
  | notPassed

def fromEstate (death : Nat) : Passed → Bool
  | .inheritedIncludingEstate => true
  | .lifetimeIncomeTrust revoke alter => revoke || (death > 19511231 && alter)
  | .appointmentByWill eligible => eligible
  | .communitySurvivingHalf ppm => death > 19471231 && ppm ≥ 500000
  | .otherEstateInclusion inc allowed => death > 19531231 && inc && allowed
  | .marital2044 allowed => allowed
  | .notPassed => false

inductive Valuation where
  | marketOnDeath | alternate2032 (value : Nat) | special2032A (value : Nat)
  | conservationExcludedPortion

structure OnDeath where
  channel : Passed
  death : Date
  retainedUntilDeath : Bool
  income691 : Bool
  valuation : Valuation
  old : Nat
  market : Nat
  foreignPHCSecuritiesWithinB5 : Bool
  allowedBeforeDeathUnderB9Or10 : Nat
  disc995HypotheticalDividend : Nat
  returnedAppreciatedInterest : Option Wealth.DonatedBack
  estateNetLiabilityIncreasedAndNoRegulatoryWaiver : Bool
  finalValue6018SecretaryCourtOrAgreement : Option Nat
  statement6035 : Option Nat

def applies1014 (p : OnDeath) :=
  fromEstate p.death.stamp p.channel && p.retainedUntilDeath && !p.income691

def donorAgain (p : OnDeath) :=
  p.death.stamp > 19811231 && p.returnedAppreciatedInterest.any (Wealth.exception1014 p.death)

def generalValue (p : OnDeath) :=
  if p.foreignPHCSecuritiesWithinB5 && 19370826 < p.death.stamp && p.death.stamp < 20050101
  then min p.market p.old
  else match p.valuation with
    | .marketOnDeath => p.market
    | .alternate2032 v | .special2032A v => v
    | .conservationExcludedPortion => p.old

def cap1014 (p : OnDeath) (n : Nat) :=
  if p.estateNetLiabilityIncreasedAndNoRegulatoryWaiver then
    min n ((p.finalValue6018SecretaryCourtOrAgreement.orElse (fun _ => p.statement6035)).getD n)
  else n

def usualValue (p : OnDeath) :=
  cap1014 p (generalValue p-p.allowedBeforeDeathUnderB9Or10-p.disc995HypotheticalDividend)

def deathBasis (p : OnDeath) :=
  if donorAgain p then cap1014 p p.old else usualValue p

def decedent : Article "US:1014" := ⟨checked applies1014 donorAgain usualValue
  (fun p => cap1014 p p.old) deathBasis (fun _ _ => rfl)⟩

theorem final_value (p : OnDeath) (n k : Nat) (liable : p.estateNetLiabilityIncreasedAndNoRegulatoryWaiver)
    (known : p.finalValue6018SecretaryCourtOrAgreement = some k) : cap1014 p n = min n k := by
  simp [cap1014,liable,known]

theorem no_income_right (p : OnDeath) (ird : p.income691) : applies1014 p = false := by
  simp [applies1014,ird]

theorem half_includible (day amount : Nat) (modern : day > 19471231) :
    fromEstate day (.communitySurvivingHalf amount) = true ↔ amount ≥ 500000 := by
  simp [fromEstate,modern]

structure Spousal where
  individual : Bool
  currentSpouse : Bool
  formerSpouse : Bool
  withinYearAfterCessation : Bool
  relatedToCessation : Bool
  receivingSpouseNonresidentAlien : Bool
  throughTrust : Bool
  totalLiabilities : Nat
  totalAdjustedBasis : Nat

def spousal (q : Spousal) :=
  q.individual && !q.receivingSpouseNonresidentAlien &&
    (q.currentSpouse || (q.formerSpouse && (q.withinYearAfterCessation || q.relatedToCessation)))

def excessDebt (q : Spousal) := if q.throughTrust then q.totalLiabilities-q.totalAdjustedBasis else 0
def treatedGift (q : Spousal) := (excessDebt q, q.totalAdjustedBasis+excessDebt q)

def spouses : Article "US:1041" := ⟨direct spousal treatedGift⟩
theorem in_trust (x : Spousal) (trust : x.throughTrust) :
    (treatedGift x).2 = max x.totalAdjustedBasis x.totalLiabilities := by
  simp only [treatedGift,excessDebt,trust,↓reduceIte]; omega

structure ShareOfGiftTax where
  giftNetOf2522or2523 : Nat
  taxableGiftsExcluding2521 : Nat
  totalPaid : Nat

def apportioned (s : ShareOfGiftTax) : Rat :=
  if s.taxableGiftsExcluding2521 == 0 then 0 else
    (s.totalPaid:Rat)*s.giftNetOf2522or2523/s.taxableGiftsExcluding2521

inductive TransferType where
  | required1041 (basis : Nat)
  | nongiftTrust (grantor : Nat) (netRecognized : Int)
  | gift (verifiedPriorOrOfficialDetermination : Option Nat)
      (amountForRatio allocatedFederalTax : Nat)

def pre1977 (old market tax : Nat) : Wealth.Basis :=
  let add := min (market-old) tax
  ⟨old+add,min market old+add⟩

structure Contribution where
  date : Nat
  fmv : Nat
  happenedOrRetainedAtGiftTaxRuleEnactment : Bool
  transfer : TransferType

inductive PriorGift where
  | equalBasis (n : Int)
  | dual (b : Wealth.Basis)
  | authorityMustSeekFactsThenEstimateValueAtPredecessorAcquisitionIfImpossible
  | resolveOtherRules
  deriving DecidableEq

def giftBasis (companyCA : Bool) (x : Contribution) : PriorGift :=
  if x.date ≤ 19201231 then
    if companyCA then .resolveOtherRules else .equalBasis x.fmv
  else match x.transfer with
    | .required1041 b => if companyCA then .resolveOtherRules else .equalBasis b
    | .nongiftTrust b n => .equalBasis (b+n)
    | .gift none _ _ => .authorityMustSeekFactsThenEstimateValueAtPredecessorAcquisitionIfImpossible
    | .gift (some b) amount tax =>
      if !companyCA && x.date > 19761231 then .dual (Wealth.gifted b x.fmv amount tax)
      else .dual (pre1977 b x.fmv (if x.happenedOrRetainedAtGiftTaxRuleEnactment then tax else 0))

inductive GiftQuestion where
  | property (x : Contribution)
  | taxes (before1955 : Bool) (donor : ShareOfGiftTax) (other2513 : Option ShareOfGiftTax)

def entitlement (ca : Bool) : GiftQuestion → PriorGift ⊕ (Rat × Bool)
  | .property x => .inl (giftBasis ca x)
  | .taxes vintage a b => .inr (apportioned a + (b.map apportioned).getD 0,vintage)

def gifts : Article "US:1015" := ⟨direct (fun _ => true) (entitlement false)⟩
def corporateGift : Article "CA:24914" := ⟨direct (fun x => x.date > 19201231) (giftBasis true)⟩
def giftAdjust : Article "CA:24915" := ⟨direct (fun _ => true) (entitlement true)⟩

theorem spouse_specific (x : Contribution) (d : x.date > 19201231)
    (b : Nat) (e : x.transfer = .required1041 b) : giftBasis false x = .equalBasis b := by
  simp [giftBasis,e,show ¬x.date ≤ 19201231 by omega]

structure Farm where
  executorOrCoveredTrusteeToQualifiedHeir : Bool
  election2032A : Bool
  gain : Nat
  priorBasis : Nat
  current : Nat
  estateValueWithoutElection : Nat

def farm (q : Farm) :=
  let use := min q.gain (q.current-q.estateValueWithoutElection)
  (use, if use < q.gain then some (q.priorBasis+use) else none)
def farmHeir : Article "US:1040" :=
  ⟨direct (fun x => x.executorOrCoveredTrusteeToQualifiedHeir && x.election2032A) farm⟩

-- A surviving sole owner of appreciated investment assets, with
-- equal halves, half included in the estate, no special valuations,
-- IRD, §1014(e)/(f) limitation, post-death adjustments or CA delta.
structure Survivor where
  before : Personal.Input
  communityRatherThanQualifiedJoint : Bool
  interestsAndBasisConditionsVerified : Bool
  ownAcquired : Date
  death : Date
  sold : Date
  previousBoth : Nat
  deathValueBoth : Nat
  netProceeds : Nat
  deriving Repr, FromJson, ToJson

def survivingShare (p : Survivor) :=
  let taken := p.communityRatherThanQualifiedJoint && fromEstate p.death.stamp (.communitySurvivingHalf 500000)
  if taken then p.deathValueBoth/2 else p.previousBoth/2

structure SurvivingSale where
  ownBasis : Nat
  inheritedBasis : Nat
  netLong : Int
  owner : Personal.Output
  deriving Repr, ToJson

def sellInherited (p : Survivor) : Except String SurvivingSale := do
  let c := p.before.base
  if !p.interestsAndBasisConditionsVerified || !p.ownAcquired.valid || !p.death.valid ||
      p.death.year != 2024 || !p.sold.valid2025 || p.ownAcquired.stamp ≥ p.death.stamp ||
      !(ISO.afterMonths p.ownAcquired 12).valid || (ISO.afterMonths p.ownAcquired 12).stamp ≥ p.sold.stamp ||
      p.previousBoth % 2 != 0 || p.deathValueBoth % 2 != 0 ||
      c.california.residence.source?.isSome || p.before.child.isSome || c.household.longTermGains != 0 ||
      p.before.rollover?.isSome || c.california.adjustments.otherAdditions != 0 then
    throw "Verify equal shares, own long holding, half included, inherited disposition, 2024 death and identical income bases"
  let own := survivingShare p
  let fromOther := p.deathValueBoth/2
  let gain := (p.netProceeds:Int) - (own+fromOther)
  let h := {c.household with longTermGains := gain}
  let owner ← Personal.calculate {p.before with base := {c with household := h}}
  return ⟨own,fromOther,gain,owner⟩

def survivorExample (community : Bool) : Survivor :=
  ⟨Cases.baseline,community,true,⟨2012,1,1⟩,⟨2024,11,15⟩,⟨2025,5,5⟩,80000,100000,110000⟩

theorem community_basis (x : Survivor) (d : x.death.stamp > 19471231)
    (even : x.deathValueBoth % 2 = 0) :
    survivingShare {x with communityRatherThanQualifiedJoint := true} + x.deathValueBoth/2 =
      x.deathValueBoth := by
  simp [survivingShare,fromEstate,d]; omega

end TaxLaw.Disposition
