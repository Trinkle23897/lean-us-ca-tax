import TaxLaw.LiabilityInFormation
import TaxLaw.BootAndConsideration
import TaxLaw.ExchangeForControlledStock
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ExchangeGainLaw (Debt assumed)
open CodeConstructionLaw (clause)

inductive PrincipalPurpose where
  | avoidTax | noBusinessPurpose | business
  deriving Repr, ToJson, FromJson, DecidableEq

-- Each row is a distinct liability. §736 amounts exclude the part
-- already placed in deductible. The basis amount overlaps the two.
structure Assumption where
  obligation : Debt
  purpose : PrincipalPurpose
  deductible : Nat := 0
  payment736 : Nat := 0
  createdBasis : Nat := 0
  deriving Repr, ToJson, FromJson

def claimAmount (x : Assumption) := (assumed x.obligation).getD 0
def validClaim (x : Assumption) :=
  (assumed x.obligation).isSome && x.createdBasis ≤ x.deductible+x.payment736 &&
    x.deductible+x.payment736 ≤ claimAmount x
def recourseClaim (x : Assumption) := match x.obligation with
  | .recourse .. => true
  | .nonrecourse .. => false

structure AssumptionList where
  items : List Assumption
  taxpayerBearsBurden : Bool := false
  clearPreponderance : Bool := false
  distinctDebtsValuationsAndRegulationsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def validAssumptions (x : AssumptionList) :=
  x.distinctDebtsValuationsAndRegulationsConfirmed && x.items.all validClaim
def failedProof357 (x : AssumptionList) :=
  !ExchangeGainLaw.burden (x.taxpayerBearsBurden,x.clearPreponderance)
def assumptionPurpose (x : AssumptionList) (p : PrincipalPurpose) :=
  x.items.any (fun y => claimAmount y > 0 && y.purpose == p)
def nonrecourseLimit (x : AssumptionList) (f : Nat → Nat → Nat) :=
  (x.items.map fun a => match a.obligation with
    | .recourse .. => 0 | .nonrecourse _ n v => f n v).sum

-- Net each shared lien separately before combining the claims.
def debtSchedule (x : AssumptionList) : Reorg.Assumed :=
  let borrowed := ((x.items.filter recourseClaim).map claimAmount).sum
  let liens := ((x.items.filter (!recourseClaim ·)).map claimAmount).sum
  let challenged := assumptionPurpose x .avoidTax || assumptionPurpose x .noBusinessPurpose || failedProof357 x
  ⟨borrowed,liens,0,0,(x.items.map (fun a => a.deductible+a.payment736)).sum,
    (x.items.map (·.createdBasis)).sum,challenged⟩

structure EncumberedAssets where
  route : ExchangeGainLaw.Plan
  eligiblePropertyReceived : Bool
  assumptions : AssumptionList
  adjustedBasisTransferred : Nat
  longCapitalValue : Nat
  shortCapitalValue : Nat
  noncapitalValue : Nat
  courtReorganizationNoFormerHolderTakesForStock : Bool := false
  deriving Repr, ToJson, FromJson

def debtPlanFor (x : EncumberedAssets) : ExchangeGainLaw.PlanLiability :=
  ⟨x.route,debtSchedule x.assumptions,x.adjustedBasisTransferred,
    x.courtReorganizationNoFormerHolderTakesForStock,x.noncapitalValue == 0⟩
def debtGain357 (x : EncumberedAssets) : Option (Nat × Nat) :=
  if x.eligiblePropertyReceived && validAssumptions x.assumptions then
    (ExchangeGainLaw.planDebt (debtPlanFor x)).map (fun r => (r.money,r.capital+r.noncapital))
  else none

theorem gain_or_money_357 (x : EncumberedAssets) (v : Nat × Nat)
    (h : debtGain357 x = some v) : v.1 = 0 ∨ v.2 = 0 := by
  unfold debtGain357 at h
  cases g : ExchangeGainLaw.planDebt (debtPlanFor x) <;> simp [g] at h
  have result := (ExchangeGainLaw.money_or_excess _ _).mp g
  have exclusive := result.2.2.2.1
  grind

def claimRows357 (x : EncumberedAssets) : List Finding :=
  let a := x.assumptions
  let f := debtPlanFor x
  let y := f.amount
  let total := Reorg.liability y
  let result := debtGain357 x
  let (boot,gain) := result.getD (0,0)
  let received := result.isSome && total > 0
  let valid := validAssumptions a
  let scope := received && x.route != .other361
  let formation := scope && x.route == .section351
  let basisRule := scope && ExchangeGainLaw.canExceed f
  let value := x.longCapitalValue+x.shortCapitalValue+x.noncapitalValue
  let ratio := fun n => shareIf (basisRule && gain > 0) (gain*n) value
  [instructionIf received "Test business purpose and any excess over basis." ++
     reviewIf (!valid) "Check the separate liens, deductible payments and any regulatory departure.",
   instructionIf x.eligiblePropertyReceived "Permitted §351 or §361 property.",
   amountIf received total,
   [clause received (boot > 0) (.instruction "Assumption does not disqualify the exchange or count as boot. Apply (c).")],
   instructionIf received "Test the circumstances and principal purpose for each liability.",
   instructionIf (received && assumptionPurpose a .avoidTax) "Federal tax avoidance on this exchange.",
   instructionIf (received && assumptionPurpose a .noBusinessPurpose) "Lack of a bona fide business purpose.",
   amountIf (boot > 0) boot,
   instructionIf (received && a.taxpayerBearsBurden) "Require a clear preponderance of evidence." ++
     instructionIf (received && failedProof357 a) "Taxpayer failed to rebut money treatment.",
   instructionIf scope "Test aggregate counted liabilities against adjusted bases.",
   amountIf formation (ExchangeGainLaw.counts f),
   amountIf (scope && x.route == .dDistributingUnder355) total,
   amountIf basisRule gain ++
     instructionIf (gain > 0 && value > 0) "Allocate by market value to long-term, short-term and noncapital property in order." ++
     ratio x.longCapitalValue ++ ratio x.shortCapitalValue ++ ratio x.noncapitalValue ++
     reviewIf (gain > 0 && value == 0) "Establish market values to allocate the excess.",
   instructionIf (scope && !basisRule) "Exclude this exchange from (c)(1).",
   amountIf (scope && boot > 0) 0,
   amountIf (scope && f.gReorganizationNoFormerOwnerTakesForStock) 0,
   amountIf formation y.paymentDeductibleOr736a,
   amountIf formation (a.items.map (·.deductible)).sum,
   amountIf formation (a.items.map (·.payment736)).sum,
   amountIf formation (Reorg.excludedDebt y),
   amountIf formation y.deductibleThatCreatedBasis,
   amountIf valid total ++ instructionIf valid "Use in §§358(d),(h), 361(b)(3), 362(d) and 368(a) C tests.",
   amountIf valid y.recourseAgreedAndExpected,
   amountIf valid y.nonrecourse,
   amountIf valid (nonrecourseLimit a min),
   amountIf valid (nonrecourseLimit a fun n _ => n),
   amountIf valid (nonrecourseLimit a fun _ v => v),
   instructionIf true "Treasury must regulate necessary §357(d) and §362(d) applications and may extend the method elsewhere."]

def sharedCollateral (p : PrincipalPurpose) : AssumptionList :=
  ⟨[⟨.nonrecourse 50000 18000 5000,p,0,0,0⟩,⟨.nonrecourse 35000 5000 20000,.business,0,0,0⟩],
    false,false,true⟩
def lienTransfer (p : PrincipalPurpose) : EncumberedAssets :=
  ⟨.section351,true,sharedCollateral p,50000,100000,75000,75000,false⟩
def liensAtIssue (p : PrincipalPurpose) : FounderAndCompany :=
  {twoAssetBases 8000 with formation := {newShares with obligations := debtSchedule (sharedCollateral p)}}
theorem separate_liens_one_bad_purpose :
    nonrecourseLimit (sharedCollateral .business) min = 10000 ∧
    debtGain357 (lienTransfer .business) = some (0,25000) ∧
    debtGain357 (lienTransfer .avoidTax) = some (75000,0) ∧
    gainBothStages (liensAtIssue .business) = some (45000,20000,225000,210000) ∧
    gainBothStages (liensAtIssue .avoidTax) = some (95000,95000,175000,135000) :=
  by decide +kernel
theorem site_of_deduction :
    let d := {lienTransfer .business with assumptions :=
      ⟨[⟨.recourse 59000 59000 true false,.business,7000,2000,500⟩],false,false,true⟩}
    debtGain357 d = some (0,500) ∧
    debtGain357 {d with route := .dDistributingUnder355} = some (0,9000) ∧
    debtGain357 {d with courtReorganizationNoFormerHolderTakesForStock := true} = some (0,0) ∧
    debtGain357 {d with assumptions := {d.assumptions with taxpayerBearsBurden := true}} = some (59000,0) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
