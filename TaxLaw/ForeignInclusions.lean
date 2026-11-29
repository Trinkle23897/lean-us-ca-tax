import TaxLaw.ListedIncome
import TaxLaw.CompanyChecks

namespace TaxLaw.Listed
open Lean SourceReading

/-- PL 119-21 §70312(a)(2),(c)(1). §960(b) drops out of §78
    only after 2025. Input d is before the 80/90% multiplier. -/
structure Deemed where
  year : Nat
  domesticElectingForeignCredit : Bool
  section245or245A : Bool
  a : Nat
  b : Nat
  dBeforeLimit : Nat
  deriving ToJson, FromJson, Repr

def beforeChange (x : Deemed) := x.a+x.b+x.dBeforeLimit
def afterChange (x : Deemed) := x.a+x.dBeforeLimit
def grossUp (x : Deemed) := if x.year ≥ 2026 then afterChange x else beforeChange x

def foreignDividend : Article "US:78" :=
  ⟨checked (fun x => x.domesticElectingForeignCredit && !x.section245or245A && x.year ≥ 2018)
    (fun x => decide (x.year ≥ 2026)) beforeChange afterChange grossUp
    (by intro x _; simp [grossUp])⟩

theorem effective_not_enactment (x : Deemed) :
    grossUp {x with year := 2025} = grossUp {x with year := 2026} + x.b := by
  simp [grossUp,beforeChange,afterChange]; omega

structure Restored where
  domestic11or801ForeignTaking165g : Bool
  special1351 : Bool
  allowedLoss : Nat
  capital : Bool
  restoredPreviously : Nat
  restoredNow : Nat
  noBenefitStillAvailable : Nat

def recovery (x : Restored) : Nat × Bool :=
  (min x.restoredNow (x.allowedLoss-x.restoredPreviously) - x.noBenefitStillAvailable,x.capital)

def foreignTaking : Article "US:80" :=
  ⟨direct (fun x => x.domestic11or801ForeignTaking165g && !x.special1351) recovery⟩

theorem capped_recovery (x : Restored) :
    (recovery x).1 ≤ x.allowedLoss-x.restoredPreviously ∧ (recovery x).1 ≤ x.restoredNow := by
  simp only [recovery]; omega

structure ForeignBranch where
  domesticTransferredSubstantiallyAll : Bool
  specified10PercentAndUSShareholderAfter : Bool
  allowedPost2017PreTransferLosses : Nat
  eligibleLaterIncomeThroughTransferYear : Nat
  recognized904f3 : Nat
  otherTransferGain : Nat

def recapture (x : ForeignBranch) :=
  x.allowedPost2017PreTransferLosses - x.eligibleLaterIncomeThroughTransferYear -
    x.recognized904f3 - x.otherTransferGain

-- US-source gross income. Both bases require §91(e) adjustments.
def transferLoss : Article "US:91" :=
  ⟨direct (fun x => x.domesticTransferredSubstantiallyAll && x.specified10PercentAndUSShareholderAfter)
    (fun x => (recapture x,decide (0 < recapture x)))⟩

theorem reduces_once (x : ForeignBranch) :
    recapture x = x.allowedPost2017PreTransferLosses -
      (x.eligibleLaterIncomeThroughTransferYear+x.recognized904f3+x.otherTransferGain) := by
  unfold recapture; omega

structure Gross where
  otherSection61AsModified : Int
  partnershipUnderPart10 : Int
  estateTrustUnderPart10 : Int

def ordinaryGross : Article "CA:24271" :=
  ⟨direct (fun _ : Gross => true) (fun x =>
    x.otherSection61AsModified+x.partnershipUnderPart10+x.estateTrustUnderPart10)⟩
def interest : Article "CA:24272" :=
  ⟨direct (fun x : Bool × Nat => x.1) Prod.snd⟩

structure Policy where
  legalEntityNotAgentForNaturalPerson : Bool
  estateByDeath : Bool
  exceptedPlanFundingAssetOrTermination : Bool
  singlePremium : Bool
  beginsWithinYear : Bool
  equalAtLeastAnnual : Bool
  surrenderAtEnd : Nat
  substitutedFairValue : Option Nat
  distributionsAllYears : Nat
  premiumsNetOfDividends : Nat
  previousInclusions : Nat
  deriving ToJson, FromJson, Repr

def protectedPolicy (x : Policy) :=
  x.estateByDeath || x.exceptedPlanFundingAssetOrTermination ||
  (x.singlePremium && x.beginsWithinYear && x.equalAtLeastAnnual)

def buildUp (x : Policy) :=
  (x.substitutedFairValue.getD x.surrenderAtEnd + x.distributionsAllYears) -
    (x.premiumsNetOfDividends+x.previousInclusions)

def policyIncome (x : Policy) := if protectedPolicy x then 0 else buildUp x

def entityLife : Article "CA:24272.2" :=
  ⟨checked Policy.legalEntityNotAgentForNaturalPerson protectedPolicy buildUp
    (fun _ => 0) policyIncome (fun _ _ => rfl)⟩

theorem previously_taxed (x : Policy) :
    buildUp {x with previousInclusions := x.previousInclusions + buildUp x} = 0 := by
  simp only [buildUp]; omega

inductive CorporateEvent
  | bond (interest : Nat) (exempt103 : Bool)
  | agriculture (federal state : Method) (loan : Nat) (irrigation : Water)
  | nonnatural (policy : Policy)
  deriving ToJson, FromJson, Repr

structure Company where
  regular : Corp.Corporation2025
  event : CorporateEvent
  /-- Current gross inclusion only. AFSI, sourcing, ACE, carryovers,
      expenses, later repayments and gain on the crop are separate. -/
  noOtherAdjustmentsRequired : Bool
  deriving ToJson, FromJson, Repr

structure Effect where
  federalIncome : Nat
  stateIncome : Nat
  waterIncome : Nat
  company : Corp.Both
  deriving ToJson, Repr

def difference : CorporateEvent → Except String (Nat × Nat × Nat)
  | .bond n exempt => return (if exempt then 0 else n,n,0)
  | .agriculture a b n w => do
    if !permissible a || !permissible b || w.beganYear != 2025 || w.deliveredYear != 2025 then
      throw "Check method consent and timing of federal irrigation water"
    let charged := if w.federalProjectAgriculturalDelivery then (subsidy w).1 else 0
    return (commodity a n + charged,commodity b n + charged,charged)
  | .nonnatural b => do
    if !b.legalEntityNotAgentForNaturalPerson then throw "Establish the beneficial owner of the annuity"
    return (policyIncome b,policyIncome b,0)

def firm (x : Company) : Except String Effect := do
  let f := x.regular
  if !x.noOtherAdjustmentsRequired || f.state.solicitation.isSome ||
    !f.state.activities.incorporatedHere || Corp.shortYear f.state.activities then
    throw "Use a reviewed California franchise tax case with the receipt entered once"
  match f.state.apportionment with
  | .allHere => pure ()
  | _ => throw "Allocate the income separately for interstate returns"
  let (us,ca,w) ← difference x.event
  let y ← Corp.calculate {f with
    federalAdjustment := f.federalAdjustment + us,
    stateAdjustmentBeforeSourcing := f.stateAdjustmentBeforeSourcing + ca}
  return ⟨us,ca,w,y⟩

def bonds (exempt : Bool) : Company := ⟨Cases.company,.bond 12000 exempt,true⟩
def farmer (elect : Bool) : Company :=
  let m : Method := ⟨none,elect,false⟩
  ⟨Cases.company,.agriculture m m 40000 ⟨true,2025,2025,8000,3000⟩,true⟩
def policy (immediate : Bool) : Company :=
  let p : Policy := ⟨true,false,false,true,immediate,true,190000,none,0,140000,36000⟩
  ⟨Cases.company,.nonnatural p,true⟩

set_option maxRecDepth 100000
theorem franchise_interest :
    let run := fun x => (firm (bonds x)).toOption.map
      (fun t => (t.federalIncome,t.company.caBeforeLoss,t.company.california.tax))
    run true = some (0,112000,9901) ∧ run false = some (12000,112000,9901) := by decide +kernel

theorem two_farms :
    (firm (farmer true)).toOption.map (·.company.caBeforeLoss) = some 145000 ∧
    (firm (farmer false)).toOption.map (·.company.caBeforeLoss) = some 105000 ∧
    (firm (policy true)).toOption.map (·.federalIncome) = some 0 ∧
    (firm (policy false)).toOption.map (·.federalIncome) = some 14000 := by decide +kernel

end TaxLaw.Listed
