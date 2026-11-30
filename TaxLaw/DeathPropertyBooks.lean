import TaxLaw.AppointmentTransfers
namespace TaxLaw.IncomeDeductionsLaw
open Succession CodeConstructionLaw Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open California (Date)

def dowerRows (x : Bool × Nat) : List EstimateLine :=
  [baseLine x.1 x.2]
def annuityIncluded (x : Survivor) : List EstimateLine :=
  let relevant := validAnnuity x && x.enteredAfterMarch31931 && x.survivalPayment &&
    !x.lifeInsurance && x.receivedOrRightForCoveredTerm
  [baseLine relevant x.value,baseLine relevant (attributedValue x) ++
    shareLine relevant ((x.paidByDecedent+x.employerBecauseEmployment)*x.value) x.totalPremium]
def coOwnedRows (x : JointProperty × Bool) : List EstimateLine :=
  let p := x.1
  let half := shareable p && jointHalf p
  [baseLine (shareable p && !half) (valueJoint p),shareLine half p.now 2,
   taxLine half "Qualified joint interest.",taxLine (half && x.2) "By the entirety.",
   taxLine (half && !x.2) "Only the spouses as joint tenants with survivorship."]
def proceedsRows (x : LifePolicy) : List EstimateLine :=
  [baseLine true (lifeValue x),baseLine x.onDecedent x.toExecutor,
   baseLine (x.onDecedent && ownedPolicy x) x.otherProceeds ++
     baseLine (x.onDecedent && !ownedPolicy x) (viaPrior x)]

structure SettlementValue where
  agreement : Date
  divorce : Date
  written : Bool
  settleMaritalOrPropertyRights : Bool
  reasonableMinorSupport : Bool
  transferredAmount : Nat
  deriving Repr, ToJson, FromJson

def backedBySettlement (z : SettlementValue) (children : Bool) :=
  z.agreement.valid && z.divorce.valid && adequate z.agreement z.divorce z.written
    z.settleMaritalOrPropertyRights (children && z.reasonableMinorSupport)
def divorceRows (z : SettlementValue) : List EstimateLine :=
  let ok := backedBySettlement z true
  [taxLine ok "Written settlement and divorce in the statutory period.",
   baseLine (ok && z.settleMaritalOrPropertyRights) z.transferredAmount,
   baseLine (ok && z.reasonableMinorSupport) z.transferredAmount,
   taxLine ok "Deem consideration adequate and full."]

structure DeathConsideration where
  sectionTest : Nat
  valueIfGratuitous : Nat
  totalPrice : Nat
  maritalRightsOnly : Nat
  settlement : SettlementValue
  deriving Repr, ToJson, FromJson
def priceRows (x : DeathConsideration) : List EstimateLine :=
  let k := x.sectionTest
  let cash := moneyPaid x.totalPrice x.maritalRightsOnly
  let covered := (2035 ≤ k && k ≤ 2038) || k == 2041
  [baseLine covered (x.valueIfGratuitous-cash),baseLine true cash,
   baseLine (k == 2053 && backedBySettlement x.settlement false) x.settlement.transferredAmount]
def timingOverride (x : Nat × Option Bool) : List EstimateLine :=
  [taxUnless (2034 ≤ x.1 && x.1 ≤ 2042) (x.2 == some false)
    "Apply to interests predating enactment subject to specific timing rules."]

structure SpouseProperty where
  byDeath2056b7 : Bool
  byGift2523f : Bool
  qualifyingLifetimeIncome : Bool
  coveredDisposition2519 : Bool
  currentValue : Nat
  lifeValue : Nat
  deriving Repr, ToJson, FromJson
def previousQTIP (x : SpouseProperty) : PriorQTIP :=
  ⟨x.byDeath2056b7 || x.byGift2523f,x.qualifyingLifetimeIncome,x.coveredDisposition2519,x.currentValue,x.lifeValue⟩
def deathQtipRows (x : SpouseProperty) : List EstimateLine :=
  let r := previousQTIP x
  let value := atSecondDeath r
  [baseLine true value,taxLine (value > 0) "Included on death of qualifying spouse.",
   taxLine r.deductionAllowedOnEarlierTransfer "Prior QTIP deduction allowed.",
   taxLine x.byDeath2056b7 "Estate election.",taxLine x.byGift2523f "Gift election.",
   taxLine x.coveredDisposition2519 "§2519 applied to a disposition of some or all of the interest.",
   taxLine (value > 0) "For estate and GST purposes treat as passing from this decedent."]
def disposeQtipRows (x : SpouseProperty) : List EstimateLine :=
  let r := previousQTIP x
  [baseLine (disposition r) (disposeRest r),taxLine r.deductionAllowedOnEarlierTransfer "QTIP deduction allowed.",
   taxLine x.byDeath2056b7 "Estate election.",taxLine x.byGift2523f "Gift election.",
   taxLine (disposition r) "Apply §2207A(b) gift tax recovery."]

/-- One row per disjoint economic interest. A row carries an optional
    historical gift of that same interest. Partial inclusions and §2701
    adjustments require separate rows allocated by the preparer. -/
inductive InterestMeasure where
  | owned (value : Nat)
  | broughtBack (gift : BeforeDeath)
  | retained (x : RetainedInterest)
  | survivorBenefit (x : Survivor)
  | joint (x : JointProperty)
  | power (x : PowersHeld)
  | policy (x : LifePolicy)
  | qtip (x : SpouseProperty)
  | disclaimed (x : DisclaimedInterest)
  deriving Repr, ToJson, FromJson

def interestValue (death : Date) : InterestMeasure → Option Nat
  | .owned n => some n
  | .broughtBack g => some (priorTransfer g).1
  | .retained i => if checkedRetention i && i.transfer.date.stamp ≤ death.stamp then some (oneRetained i) else none
  | .survivorBenefit v => if validAnnuity v then some (attributedValue v) else none
  | .joint v => if shareable v then some (valueJoint v) else none
  | .power p => if consistentPower p && p.created.stamp ≤ death.stamp then
      some (estatePower (outlinePower p)-p.qualifyingConsideration) else none
  | .policy q => if q.reversionAtDeath ≤ q.policyValue then some (lifeValue q+viaPrior q) else none
  | .qtip q => if q.lifeValue ≤ q.currentValue then some (atSecondDeath (previousQTIP q)) else none
  | .disclaimed d => some (neverReceived (d.refusal,d.amount))

structure DeathInterest where
  id : Nat
  measure : InterestMeasure
  formerGiftOfEntireInterest : Option PastGift
  deriving Repr, ToJson, FromJson
deriving instance DecidableEq for PastGift
structure InterestBill where
  id : Nat
  value : Nat
  actualGiftTaxAdded : Nat
  linkedGift : Option PastGift
  deriving Repr, DecidableEq, ToJson

def measureOne (death : Date) (row : DeathInterest) : Option InterestBill := do
  let v ← interestValue death row.measure
  let paid := match row.measure with | .broughtBack g => (priorTransfer g).2.1 | _ => 0
  let h := row.formerGiftOfEntireInterest.map (fun g => {g with inThisGrossEstate := v > 0})
  return ⟨row.id,v,paid,h⟩

structure EstateWithAssets where
  /-- Only other disjoint gifts and other values are on this return. -/
  rest : TransferBase
  disjointInterestsAndGiftsReviewed : Bool
  holdings : List DeathInterest
  deriving Repr, ToJson, FromJson

structure AssetTax where
  holdings : List InterestBill
  totalAtDeath : Nat
  tax : UnifiedBill
  deriving Repr, DecidableEq, ToJson

def calculateHoldings (x : EstateWithAssets) : Option AssetTax := do
  let s := x.rest
  let ids := x.holdings.map (·.id)
  guard (x.disjointInterestsAndGiftsReviewed && ids.eraseDups.length == ids.length && s.grossAtDeath == s.grossForTax)
  let valued ← x.holdings.mapM (measureOne s.death)
  let total := s.grossAtDeath + (valued.map fun r => r.value+r.actualGiftTaxAdded).sum
  let bill ← transferBill {s with
    grossAtDeath := total, grossForTax := total
    gifts := s.gifts ++ valued.filterMap (·.linkedGift)}
  return ⟨valued,total,bill⟩

def inventoryEstateRule (k : String) (x : EstateWithAssets) : Option (Resolution AssetTax) := do
  guard (["US:2033","US:2035","US:2036","US:2037","US:2038","US:2039","US:2040",
    "US:2041","US:2042","US:2043","US:2044"].contains k)
  let z ← calculateHoldings x
  return .onlyWhen true z z
theorem inventoryEstate_cases (k : String) (x : EstateWithAssets) (z : AssetTax) :
    resolve (inventoryEstateRule k) x = some z ↔ permits (inventoryEstateRule k) x z :=
  prescribed_effect _ _ _

def sharesAtDeath (voteBP : Nat) : EstateWithAssets :=
  let gift : PastGift := ⟨2020,false,true,.adequatelyReported,100000,false,.neither,0,0⟩
  ⟨domesticTransfer 2025 13900000,true,[⟨7,.retained (voteInterest voteBP),some gift⟩]⟩
def interestTotals (x : EstateWithAssets) :=
  (calculateHoldings x).map (fun z => (z.totalAtDeath,z.tax.adjustedGifts,z.tax.afterUnifiedCents,z.tax.caDeathCents))
def survivingSpouseQtip : SpouseProperty := ⟨true,false,true,false,2500000,400000⟩
def rightsUnderAgreement : SettlementValue :=
  ⟨⟨2023,10,2⟩,⟨2025,10,1⟩,true,true,false,200000⟩
theorem holding_value_replaces_gift :
    interestTotals (sharesAtDeath 1999) = some (13900000,100000,400000,0) ∧
    interestTotals (sharesAtDeath 2000) = some (16500000,0,100400000,0) ∧
    interestTotals {sharesAtDeath 2000 with holdings := (sharesAtDeath 2000).holdings ++ (sharesAtDeath 1999).holdings} = none ∧
    backedBySettlement rightsUnderAgreement false = true ∧
    backedBySettlement {rightsUnderAgreement with divorce := ⟨2025,10,2⟩} false = false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
