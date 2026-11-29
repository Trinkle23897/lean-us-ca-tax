import TaxLaw.InsuranceInvesting
namespace TaxLaw.Insurers
open Lean SourceReading

structure PropertyBook where
  grossWrittenWithAssumed : Nat
  returnAndCeded : Nat
  directWritten : Nat
  unearnedOpen : Nat
  unearnedClose : Nat
  investment : Investment
  paidLossesNetRecoveries : Int
  openingDiscountedLossesCents : Nat
  openingDiscountedSalvageCents : Nat
  closingAccidents : List Accident
  reinsuranceRecoverableOpen : Nat
  reinsuranceRecoverableClose : Nat
  amountsForLossProrationAfterExceptions : Nat
  ordinaryExpensesPaidAndAllowed : Nat
  unpaidExpensesOpen : Nat
  unpaidExpensesClose : Nat
  nonoverlappingAndNoSpecialRules : Bool
  deriving Repr, ToJson, FromJson

def written (x : PropertyBook) := x.grossWrittenWithAssumed-x.returnAndCeded
def premiumEarned (x : PropertyBook) (special : Bool) : Int :=
  100*written x + (if special then 100 else 80)*((x.unearnedOpen:Int)-x.unearnedClose)

def pcLoss (x : PropertyBook) (ends : List Reserves) : Int :=
  100*(x.paidLossesNetRecoveries + x.reinsuranceRecoverableOpen - x.reinsuranceRecoverableClose) +
    (ends.map Reserves.discountedLossCents).sum - x.openingDiscountedLossesCents +
    x.openingDiscountedSalvageCents - (ends.map Reserves.discountedSalvageCents).sum -
    25*x.amountsForLossProrationAfterExceptions

def accruedCost (x : PropertyBook) : Int :=
  100*((x.ordinaryExpensesPaidAndAllowed:Int)+x.unpaidExpensesClose-x.unpaidExpensesOpen)

def validPC (x : PropertyBook) :=
  x.nonoverlappingAndNoSpecialRules &&
    x.grossWrittenWithAssumed ≥ max x.returnAndCeded x.directWritten &&
    x.investment.exempt103 ≤ x.investment.grossIncluding103AndOtherBusiness

structure Underwriting where
  premiumsEarnedCents : Int
  reservesAtClose : List Reserves
  lossCents : Int
  expenseCents : Int
  underwritingBeforeStateCents : Int
  deriving DecidableEq, Repr, ToJson

def pcIncome (x : PropertyBook) (blue : Bool) : Except String Underwriting := do
  if !validPC x then throw "Check §832 premiums, returns and salvage, opening reserves, proration and deductions without double counting."
  let ends ← lossTables x.closingAccidents
  let p := premiumEarned x blue
  let l := pcLoss x ends
  let e := accruedCost x
  return ⟨p,ends,l,e,p-l-e⟩
def casualtyIncome : Article "US:832" :=
  ⟨direct (fun p : PropertyBook × Bool => validPC p.1) (fun p => pcIncome p.1 p.2)⟩

def usCents (positiveCents : Nat) := (21*positiveCents+50)/100

structure Casualty where
  classification : Company
  election : Election
  state : StateBook
  propertyBook : PropertyBook
  healthOnly : Option Health
  regularStateTaxDeductibleSameYear : Bool
  domesticTaxableCalendar2025OnlyThisIncome : Bool
  deriving Repr, ToJson, FromJson

structure Regular where
  investmentOnly : Bool
  groupWithinCap : Bool
  primaryDiversity : Bool
  holderDiversity : Bool
  specialHealthBenefit : Bool
  underwriting : Option Underwriting
  investmentCostUsedCents : Nat
  taxableInvestmentCents : Int
  stateDeductionCents : Nat
  deduction833Cents : Nat
  taxableUSCents : Nat
  federalCents : Nat
  state : StateBill
  combinedCents : Nat
  deriving DecidableEq, Repr, ToJson

def casualty (q : Casualty) : Except String Regular := do
  let e := q.election
  let x := q.propertyBook
  let special := q.healthOnly.any qualifySpecial
  if !q.domesticTaxableCalendar2025OnlyThisIncome || !carrierOK q.classification ||
      category q.classification != .otherInsurance || !validPC x || !electionOK e (written x) x.directWritten ||
      q.state.lifeDepositOrdinaryRate.isSome || q.state.admitted != .privateInsurer ||
      q.healthOnly.any (fun h => !stockStatus h || h.adjustedIndividualAndSmallGroupBP > 10000 ||
        h.communityRatedBP > 10000 || activeElection e) then
    throw "Require nonlife, nonexempt US company, consistent premium aggregates and reviewed policyholder/ownership evidence. Calculate §833 on health-only business without §831(b)."
  let s ← calculateCA q.state
  let elective := alternative e
  let i := netInvestment x.investment elective
  let u ← if elective then pure none else some <$> pcIncome x special
  let d := if !elective && q.regularStateTaxDeductibleSameYear then s.combinedCents else 0
  let t := (i + (u.map Underwriting.underwritingBeforeStateCents).getD 0 - d).toNat
  let b := (q.healthOnly.map (fun h => blueAmount h t)).getD 0
  let f := usCents (t-b)
  return ⟨elective,capped2025 e,spread e,e.interests.all acceptable,special,u,
          useCosts x.investment elective,i,d,b,t-b,f,s,f+s.combinedCents⟩

def insuranceAlternative : Article "US:831" :=
  ⟨direct (fun q => carrierOK q.classification && category q.classification == .otherInsurance) casualty⟩

theorem clinical_premium_effect (q : PropertyBook) :
    premiumEarned q true - premiumEarned q false = 20*((q.unearnedOpen:Int)-q.unearnedClose) := by
  simp [premiumEarned]; omega

def propertyExample (group := 2850000) (bunched := false) (ownerGap := 201) : Casualty :=
  let s : ClassificationBook := ⟨0,350000,0,0,0,0,0⟩
  let c : Company := ⟨95,100,false,false,s,s,true⟩
  let clients := if bunched then [400001,399999,400000,400000,400000] else List.replicate 5 400000
  let holder : Holder := ⟨true,false,false,5000,ownerGap,5000⟩
  let e : Election := ⟨1900000,group,clients,[holder],true,false,false,true⟩
  let i : Investment := ⟨100000,8000,0,0,30000,true,900000,1100000⟩
  let a : Accident := ⟨.autoDamage,2025,false,110000,none,10000⟩
  let t : PropertyBook := ⟨2000000,100000,2000000,220000,320000,i,950000,6000000,200000,
     [a],3000,5000,8000,640000,38000,40000,true⟩
  ⟨c,e,pcState 1000000,t,none,true,true⟩

def blueDemo (bp : Nat) : Casualty :=
  let q := propertyExample 3100000
  let h : Health := ⟨false,true,1000,true,true,3500,false,bp,1500000,150000,340000⟩
  let a : Accident := ⟨.accidentHealthExceptDisability,2025,false,100000,none,0⟩
  {q with
    healthOnly := some h, election := {q.election with currentTimelyOrExistingElection := false},
    propertyBook := {q.propertyBook with closingAccidents := [a]}}

def discountDemo (composite : Bool) (ceiling := 100000) : Casualty :=
  let q := propertyExample 2850001
  {q with propertyBook := {q.propertyBook with closingAccidents := [accidental composite ceiling]}}

-- The entire written premium already enters the federal book. Characterization
-- of a separate California block changes only the California tax and its deduction.
def fleetDemo (commercial : Bool) : Casualty :=
  let q := propertyExample 2850001
  let boat : Voyage := ⟨true,true,false,true,true,commercial⟩
  let policy : Collect := ⟨true,false,some boat,false,false,false,.other,180000,0⟩
  let s := pcState 720000
  let p := {q.propertyBook with grossWrittenWithAssumed := 2600000, directWritten := 2600000}
  let e := {q.election with groupNetIncludingOwn := 2500000,
                             aggregatedUnderlyingPolicyholderPremiums := List.replicate 5 520000}
  let a := {s with premiums := s.premiums ++ [policy],
                   marineHistory := if commercial then some (seaDemo 4) else none}
  {q with propertyBook := p, election := e, state := a}

end TaxLaw.Insurers
