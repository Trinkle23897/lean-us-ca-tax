import TaxLaw.FamilyBasis

namespace TaxLaw.Disposition
open SourceReading

-- A properly allocated, single basis event. Apply separate
-- deductions once; references whose dollar change comes from
-- another section preserve an unresolved amount as none.
structure Wear where
  stamp : Nat
  exemptHolderOrApplicableOldInsurance : Bool
  old1020Election : Bool
  pre1932DiscoveryOrPercentageRecomputed : Option Nat
  adoptedMethod : Bool
  straightLine : Nat
  allowed : Nat
  benefitedExcludingChapter2 : Nat
  allowable : Nat
  sustained : Nat

def requiredWear (x : Wear) :=
  let permitted := if x.adoptedMethod then x.allowable else x.straightLine
  let taken := if x.stamp < 19520101 && !x.old1020Election then x.allowed else x.benefitedExcludingChapter2
  if x.stamp < 19130301 || x.exemptHolderOrApplicableOldInsurance then x.sustained
  else if x.stamp < 19320101 then x.pre1932DiscoveryOrPercentageRecomputed.getD (max permitted taken)
  else max permitted taken

theorem depreciation_floor (x : Wear) (recent : x.stamp ≥ 19520101)
    (ordinary : x.exemptHolderOrApplicableOldInsurance = false) :
    (if x.adoptedMethod then x.allowable else x.straightLine) ≤ requiredWear x := by
  simp [requiredWear,ordinary,show ¬x.stamp < 19130301 by omega,show ¬x.stamp < 19320101 by omega]
  omega

-- §1016(c) amount is effective immediately before the event
-- imposing §2032A(c)(1) tax. Use the original interest if replaced.
structure Recapture2032 where
  electionByHeir : Bool
  additionalEstateTax : Nat
  valueWithoutSpecialUse : Nat
  specialValue : Nat
  wholeTaxDifferenceIfPartial : Option Nat

def stepped (x : Recapture2032) : Rat :=
  if x.electionByHeir && x.additionalEstateTax > 0 then
    let diff : Nat := x.valueWithoutSpecialUse-x.specialValue
    match x.wholeTaxDifferenceIfPartial with
    | none => diff
    | some n => (diff:Rat)*x.additionalEstateTax/n
  else 0

def prescribed1016 : List String :=
  ["75a2","old1034e","811b","1367","961","50c","1059","1042d","1043c","1045b3","1397Bb4",
   "23g","137e","45Ff1","45Ge3","179Bc","179De","45Le","25Cg","25Df","30Bh4","30Ce1","30Df1",
   "1400Z-2b2","1400Z-2c"]

inductive Change where
  | capital (proper : Int) (deducted266or173OrReasonableLifeCharge : Bool)
  | wear (x : Wear)
  | distribution (amount : Nat) (taxFreeOrBasisReducing old218 : Bool)
  | bond (interestExempt : Bool) (disallowed171a2 allowedOrUsed171a1e2 : Nat)
  | commodityCredit (included relieved : Nat)
  | mine616Research174or174Ac (taxBenefit allowable : Nat)
  | disallowed268or272 (n : Nat)
  | deducted59e (n : Nat)
  | substitute (priorChain : List Int) (current : Int)
  | incorporated (source : String) (signedValue : Option Int)
  | heir (x : Recapture2032)
  | auto (firstUltimateSaleOrLaterImport useStarts : Date) (tax4064 : Nat)
  | mineral

inductive Delta where
  | ordinary (signed : Int)
  | elected (increment : Rat) (irrevocableAndUseOriginal2001InterestDate : Bool)
  | see614 | determineExternally

def change : Change → Delta
  | .capital n e => .ordinary (if e then 0 else n)
  | .wear w => .ordinary (-(requiredWear w:Int))
  | .distribution n yes bar => .ordinary (if yes && !bar then -(n:Int) else 0)
  | .bond ex t a => .ordinary (if ex then -(t:Int) else -(a:Int))
  | .commodityCredit incl waived => .ordinary ((incl:Int)-waived)
  | .mine616Research174or174Ac v a => .ordinary (-(max v a:Int))
  | .disallowed268or272 n => .ordinary n
  | .deducted59e n => .ordinary (-(n:Int))
  | .substitute previous n => .ordinary (previous.sum+n)
  | .incorporated k v => if prescribed1016.contains k then
      (v.map Delta.ordinary).getD .determineExternally else .determineExternally
  | .heir c => if c.wholeTaxDifferenceIfPartial == some 0 then .determineExternally
      else .elected (stepped c) (c.electionByHeir && c.additionalEstateTax > 0)
  | .auto d use t => if !(ISO.afterMonths d 12).valid then .determineExternally
      else .ordinary (if ISO.within d 12 use then -(t:Int) else 0)
  | .mineral => .see614

def adjustments : Article "US:1016" := ⟨direct (fun _ => true) change⟩

def openFees (k : Nat) := [51061,51093,51142].contains k
def restrictedFee : Article "CA:24916.2" := ⟨direct openFees (fun _ => (0:Int))⟩

inductive CAChange where
  | explorationFormer17689 (benefit allowable : Nat)
  | specialDeducted (k : String) (amount : Nat)
  | fee (govCode : Nat)
  | salesAcquisition (creditClaimedForProperty : Bool)
  | cleanFuel (placed : Nat) (adjustment : Int)
  | opportunityZone38
  | estateIncrease (q : Recapture2032)

def supplement (company : Bool) : CAChange → Delta
  | .explorationFormer17689 a b => if company then .determineExternally else .ordinary (-(max a b:Int))
  | .specialDeducted k n =>
    let set := if company then ["24356.2","24356.3","24356.4"] else ["17252.5","17265","17266"]
    if set.contains k then .ordinary (-(n:Int)) else .determineExternally
  | .fee n => if openFees n then .ordinary 0 else .determineExternally
  | .salesAcquisition c => if c then .ordinary 0 else .determineExternally
  | .cleanFuel d n => if d > 19930630 then .ordinary n else .determineExternally
  | .opportunityZone38 => if company then .determineExternally else .ordinary 0
  | .estateIncrease x => if company then .determineExternally else change (.heir x)

def personalChanges : Article "CA:18036" := ⟨direct (fun _ => true) (supplement false)⟩
def former18038 : Article "CA:18036.5" := ⟨direct (fun x : Nat × Int => x.1 > 0) (·.2)⟩
def successive : Article "CA:24917" := ⟨direct (fun _ : List Int × Int => true)
  (fun x => x.1.sum + x.2)⟩

inductive CAEvent where
  | capital (amount : Int) (deducted24426or24364or24369OrClaimed23612_2 : Bool)
  | wear (chapterTwo : Bool) (year sustained allowed allowable : Nat)
      (max1928DepOr1938ActDepletionOrOrdinaryEmergency : Option Nat)
  | exemptDistribution (amount : Nat) (old218 : Bool)
  | bond (ch2 exempt : Bool) (ch2Allowed exemptPremium taxedAllowedOrOffset : Nat)
  | pledged (included24273 relieved : Nat)
  | mine616or617OrResearch24366 (taxBenefit allowable : Nat)
  | former1044 (reduction : Nat)
  | special (c : CAChange)

def stateWear (ch2 : Bool) (year sustained allowed allowable : Nat) (maxPermitted : Option Nat) :=
  let n := if year < (if ch2 then 1928 else 1937) then sustained else max allowed allowable
  if ch2 then min n (maxPermitted.getD n) else n

def corporateDelta : CAEvent → Delta
  | .capital n bar => .ordinary (if bar then 0 else n)
  | .wear c y s d a cap => .ordinary (-(stateWear c y s d a cap:Int))
  | .exemptDistribution n old => change (.distribution n true old)
  | .bond c e a b z => if c then .ordinary (-(a:Int)) else change (.bond e b z)
  | .pledged a b => change (.commodityCredit a b)
  | .mine616or617OrResearch24366 t a => .ordinary (-(max t a:Int))
  | .former1044 n => .ordinary (-(n:Int))
  | .special row => supplement true row

def stateChanges : Article "CA:24916" := ⟨direct (fun _ => true) corporateDelta⟩

theorem cannot_duplicate (n : Int) :
    change (.capital n true) = .ordinary 0 ∧ corporateDelta (.capital n true) = .ordinary 0 :=
  ⟨rfl,rfl⟩

inductive DischargeKind where | bankruptcy | insolvency | farm | businessReal | other
  deriving DecidableEq
inductive Route where | attributes | elective108b5 | section108c1
  deriving DecidableEq

structure Discharge where
  kind : DischargeKind
  route : Route
  allocatedFrom108 : Nat
  aggregateAfter : Nat
  liabilitiesAfter : Nat
  specifiedByRegulation : Nat

def debtLimit (x : Discharge) : Nat :=
  let n := min x.allocatedFrom108 x.specifiedByRegulation
  if (x.kind == .bankruptcy || x.kind == .insolvency) && x.route != .elective108b5
  then min n (x.aggregateAfter-x.liabilitiesAfter) else n

theorem election_not_capped (x : Discharge) (e : x.route = .elective108b5) :
    debtLimit x = min x.allocatedFrom108 x.specifiedByRegulation := by simp [debtLimit,e]

structure Candidate where
  exempt522 : Bool
  qualified108g3C : Bool
  real : Bool
  depreciableAndFollowingDeductionWillDrop : Bool
  eligibleShareWithCorrespondingPartnershipReductionOrConsolidatedSubConsent : Bool
  inventoryLandEffectiveElection : Bool
  usedOrHeldForFarming : Bool
  special108c2BAndDisposedBeforeNextTaxYear : Bool
  heldAtStartOfNextYear : Bool
  real1250 : Bool

def rank (d : Discharge) (p : Candidate) : Option Nat :=
  let real := d.route == .section108c1
  let eligible := (p.depreciableAndFollowingDeductionWillDrop ||
      p.eligibleShareWithCorrespondingPartnershipReductionOrConsolidatedSubConsent) && (!real || p.real)
      || (!real && p.inventoryLandEffectiveElection)
  if (d.kind == .bankruptcy && p.exempt522) ||
     !(p.heldAtStartOfNextYear || (real && p.special108c2BAndDisposedBeforeNextTaxYear)) then none
  else if d.route != .attributes then (if eligible then some 1 else none)
  else if d.kind != .farm then some 1 else
    if !p.qualified108g3C then none
    else if eligible then some 1 else if p.usedOrHeldForFarming then some 2 else some 3

theorem protected_asset (d : Discharge) (p : Candidate)
    (a : d.kind = .bankruptcy) (e : p.exempt522 = true) : rank d p = none := by simp [rank,a,e]

-- The regulation supplies allocated reductions within the cap and
-- priority. A reduction is not a disposition. It counts as allowed
-- depreciation for recapture but does not change straight-line history.
def cancelled (x : Discharge × Candidate) :=
  (debtLimit x.1,rank x.1 x.2,
    x.1.route == .section108c1 && x.2.special108c2BAndDisposedBeforeNextTaxYear,
    if x.2.real1250 then 1250 else 1245,
    "Reduce at start of next year or immediately before earlier specified disposition. Inventory land election revocation requires consent.")

def debtDischarge : Article "US:1017" := ⟨direct (fun _ => true) cancelled⟩
def unitaryDebt : Article "CA:24918" :=
  ⟨direct (fun _ : Nat × Nat × Bool => true)
    (fun x => ("apply §1017 unless overridden", x.2.2, decide (x.1 ≥ 19960101 ∧ x.2.1 ≥ 19960101)))⟩
-- Last Bool is membership in the same unitary combined report.

end TaxLaw.Disposition
