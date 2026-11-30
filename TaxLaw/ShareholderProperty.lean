import TaxLaw.DomesticDividendRates
import TaxLaw.DistributionsAndProfits

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive Consideration317 where
  | moneyPropertyOrSecurities | ownStockOrRights | stockDeemedTaxable305
  deriving Repr, DecidableEq, ToJson, FromJson
inductive PayoutRoute where
  | withRespectToStock | failedExchange | exchange | completeLiquidation | formation | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure DistributionRoute where
  subject : Consideration317
  acquiresOwnStockForConsideration : Bool
  use : PayoutRoute
  deriving Repr, FromJson, ToJson
def propertyFacts317 (x : DistributionRoute) :=
  Payout.meaning (if x.subject == .moneyPropertyOrSecurities then
    .usual x.acquiresOwnStockForConsideration else .ownStockOrRights)
def stockDistribution301 (x : DistributionRoute) :=
  let p := propertyFacts317 x
  (x.use == .withRespectToStock && !x.acquiresOwnStockForConsideration &&
    (p.1 || x.subject == .stockDeemedTaxable305)) || (p.2 && x.use == .failedExchange)
def propertyMeaning (x : DistributionRoute) : List Finding :=
  let p := propertyFacts317 x
  [instructionIf p.1 "Money, securities and other property under §317(a)." ++
   instructionIf (!p.1) "Own shares and rights are excepted. Check §305 for deemed distributions.",
   instructionIf p.2 "Redemption upon reacquisition for property, including shares held as treasury stock."]

structure CorporateOwner301 where
  register : ShareRegister
  otherwiseEntitled243or245 : Bool
  regulationsDisplaceModification : Bool
  earningsOmittingKAndNExceptN7 : Option Nat
  deriving Repr, FromJson, ToJson
structure PropertyReceipt where
  route : DistributionRoute
  distributedOn : California.Date
  items : Payout.Assets
  fmvAndDistinctAssumedOrContinuingDebtsVerified : Bool
  stockBasis : Nat
  ordinaryCeiling316 : Nat
  allocableAppreciationBeforeMarch1913 : Nat
  corporateOwner : Option CorporateOwner301
  deriving Repr, FromJson, ToJson
def useSpecial301 (state : Bool) (c : CorporateOwner301) : Option Bool :=
  if validShareRegister c.register && totalWeight c.register .value301 > 0 then
    ReplacementLaw.check20 state (shareStake c.register .ordinary .value301,
      c.otherwiseEntitled243or245 && !c.regulationsDisplaceModification)
  else none
def distributionCeiling (state : Bool) (x : PropertyReceipt) : Option Nat := do
  let some c := x.corporateOwner | return x.ordinaryCeiling316
  if ← useSpecial301 state c then c.earningsOmittingKAndNExceptN7 else return x.ordinaryCeiling316
def apply301 (state : Bool) (x : PropertyReceipt) : Option Payout.Shareholder :=
  if stockDistribution301 x.route && x.distributedOn.valid2025 &&
      x.fmvAndDistinctAssumedOrContinuingDebtsVerified then
    (distributionCeiling state x).map fun n =>
      Payout.distribution x.items x.stockBasis n x.allocableAppreciationBeforeMarch1913
  else none
theorem share_value_fully_accounted (ca : Bool) (x : PropertyReceipt) (v : Payout.Shareholder)
    (assigned : apply301 ca x = some v) :
    v.dividend+v.basisRecovered+v.taxableGain+v.before1913Excluded = Payout.amount x.items ∧
      v.basisRecovered+v.remainingBasis = x.stockBasis := by
  cases h : distributionCeiling ca x with
  | none => simp [apply301,h] at assigned
  | some ceiling =>
    have a := Payout.exhausted x.items x.stockBasis ceiling x.allocableAppreciationBeforeMarch1913
    simp [apply301,h] at assigned
    grind
theorem no_state_24402_modification (c : CorporateOwner301) :
    useSpecial301 true c ≠ some true := by
  simp [useSpecial301,ReplacementLaw.check20,Payout.epSpecial]

def shareholder301Rows (x : PropertyReceipt) : List Finding :=
  let t := apply301 false x
  let ok := t.isSome
  let paid := x.items
  let s := t.getD (Payout.distribution paid 0 0 0)
  let c := x.corporateOwner
  let special := ok && (c.bind (useSpecial301 false)) == some true
  let threshold := fun k => ok && c.any (fun h => shareFloorBP h.register .ordinary k ≥ 2000)
  [instructionIf ok "Distribute under §301(c)." ++
     reviewIf (!ok && stockDistribution301 x.route)
       "Verify timing, value, nonoverlapping liabilities, attribution, eligibility and applicable E&P.",
   amountIf ok (paid.cash+paid.distributedFMV+paid.corporateNoteFMV),
   amountIf ok (Payout.amount paid),amountIf ok paid.otherLiabilityAssumed,
   amountIf ok paid.liabilityOnOtherProperty,dateIf ok x.distributedOn,
   instructionIf ok "Apply dividend, basis recovery, then gain in order.",
   amountIf ok s.dividend,amountIf ok s.basisRecovered ++ amountIf ok s.remainingBasis,
   amountIf ok s.taxableGain,amountIf ok s.before1913Excluded,
   amountIf ok s.receivedAssetBasis ++ amountIf ok s.receivedNoteBasis,
   instructionIf special "For this recipient's income and stock basis alone, disregard §312(k) and (n) subject to (e)(3)." ++
     amountIf special ((distributionCeiling false x).getD 0),
   instructionIf special "Apply direct and §318 ownership to this distribution.",
   instructionIf (threshold .vote) "At least 20% of all voting power.",
   instructionIf (threshold .value301) "At least 20% by value excluding limited preferred nonvoting stock.",
   instructionIf (ok && c.any (·.otherwiseEntitled243or245)) "Recipient otherwise eligible under §243 or §245.",
   instructionIf special "Retain §312(n)(7) for redemptions.",
   instructionIf c.isSome "Check implementing regulations for exceptions.",
   instructionIf (propertyFacts317 x.route).2 "Test exchange treatment under §302.",
   instructionIf (x.route.use == .completeLiquidation) "Apply §331 and related liquidation provisions.",
   instructionIf (x.route.use == .formation) "Apply §351 and related reorganization provisions.",
   instructionIf (ok && c.isNone && s.dividend > 0) "Determine individual qualified dividends under §1(h)(11)."]
def state301Rows (x : PropertyReceipt) : List Finding :=
  let r := apply301 true x
  [instructionIf x.corporateOwner.isSome
     "California substitutes §24402. Its deduction is unavailable, so compute ordinary state E&P." ++
     optionalAmount (r.map (·.dividend)) ++
     reviewIf (stockDistribution301 x.route && r.isNone) "Verify independent state earnings, liabilities and basis."]
inductive PropertyQuestion where
  | dividend301 (x : PropertyReceipt)
  | meaning317 (x : DistributionRoute)
  | substitute24452 (x : PropertyReceipt)
  | reit17324 (x : RecoveryPair)
  deriving Repr, FromJson, ToJson
def stockholderPlan : PropertyQuestion → Plan Effect
  | .dividend301 x => ⟨"US:301",shareholder301Rows x⟩
  | .meaning317 x => ⟨"US:317",propertyMeaning x⟩
  | .substitute24452 x => ⟨"24452",state301Rows x⟩
  | .reit17324 x => ⟨"17324",recoveryPairRows x⟩
abbrev recipientPropertyRule := readPlan stockholderPlan
theorem recipientProperty_cases (k : String) (x : PropertyQuestion) (r : Judgments Effect) :
    resolve (recipientPropertyRule k) x = some r ↔ permits (recipientPropertyRule k) x r :=
  prescribed_effect _ _ _

def receivedBuilding : PropertyReceipt :=
  ⟨⟨.moneyPropertyOrSecurities,false,.withRespectToStock⟩,⟨2025,12,31⟩,⟨0,130000,0,0,0,30000,0⟩,
    true,10000,100000,0,some ⟨simpleOwners 2000 1999,true,false,some 80000⟩⟩
theorem gross_basis_net_dividend :
    (apply301 false receivedBuilding).map (fun v => (v.dividend,v.taxableGain,v.receivedAssetBasis)) =
      some (80000,10000,130000) ∧
    (apply301 true receivedBuilding).map (fun v => (v.dividend,v.remainingBasis,v.receivedAssetBasis)) =
      some (100000,10000,130000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
