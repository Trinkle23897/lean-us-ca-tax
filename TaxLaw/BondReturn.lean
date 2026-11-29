import TaxLaw.MunicipalLimits

namespace TaxLaw.Issue
open Lean
open California (Date)

/-- Interest on a single unstripped, non-refunding 2025 state or
    local issue. Exempt facility is the only possible private class.
    No premium, possession bond, special exemption, federal immunity,
    conversion in this period or separate state add-backs. -/
structure Subscription where
  issued : Date
  californiaOrLocal : Bool
  use141 : Alt.PrivateUse
  facility : Project
  reasonableReserve : Nat
  volume : Volume
  general : General
  investment : Arbitrage
  paperwork : Compliance
  extraWasteOwnershipException : Bool
  failedAnnualRentalCertification : Bool
  reasonableCauseNoWillfulNeglect : Bool
  interestReceived : Nat
  wages : Nat
  classificationDatesUsesAndAmountsCertified : Bool
  deriving Repr, ToJson, FromJson

def net (x : Subscription) := x.use141.proceeds-x.reasonableReserve
def purpose (x : Subscription) := qualifies x.facility x.issued.stamp (net x)
def capFraction (x : Subscription) :=
  let kind := classNumber x.facility.kind
  countsFourths (purpose x) kind (x.facility.allGovernmentOwned || (kind == 6 && x.extraWasteOwnershipException))
def tests147 (x : Subscription) :=
  shared x.general (purpose x) (classNumber x.facility.kind) x.use141.proceeds (net x)

def debt (x : Subscription) : Alt.Bond :=
  ⟨true,x.use141,purpose x, cap x.volume (capFraction x) && tests147 x,
    arbitrage x.investment x.use141.proceeds false,general149 x.paperwork,x.issued,
    none,none,false,false,x.californiaOrLocal,false,x.interestReceived,0⟩

theorem operator_not_investor (x : Subscription) :
    debt {x with failedAnnualRentalCertification := true} =
      debt {x with failedAnnualRentalCertification := false} := rfl

structure Effects where
  classMet : Bool
  netProceeds : Nat
  privateActivity : Bool
  chargeableFourths : Nat
  volumeOK : Bool
  sharedOK : Bool
  arbitrage : Bool
  paperworkOK : Bool
  federalTaxable : Nat
  stateTaxable : Nat
  federalPreference : Nat
  separateOperatorPenalty : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def periodsValid : Facility → Bool
  | .residential _ _ periods =>
    !periods.isEmpty && periods.all (fun p => p.units > 0 &&
      p.countedAtOrBelowHalf ≤ p.countedAtOrBelowSixty && p.countedAtOrBelowSixty ≤ p.units)
  | _ => true

def valid (x : Subscription) :=
  let u := x.use141
  let g := x.general
  let v := x.volume
  x.issued.valid2025 && x.classificationDatesUsesAndAmountsCertified && x.wages ≥ 60000 &&
  periodsValid x.facility.kind && x.paperwork.daysUntilRefundedRedemption.isNone &&
  u.proceeds > 0 && x.reasonableReserve ≤ x.investment.reserveFund && net x > 0 &&
  [u.privateUse,u.paymentOrSecurity,u.privateLoansNotExcepted,u.outputExcludingWater,
   u.purchasesOfNonGovernmentOutputNotExcepted,x.investment.reserveFund,
   x.investment.usedOrExpectedHigherYieldNotExcepted].all (· ≤ u.proceeds) &&
  !Alt.outputAcquisition u && Alt.disparate u ≤ u.privateUse &&
  g.countedAcquisitionLand ≤ g.financedLand && g.financedLand ≤ net x &&
  x.facility.qualifiedCosts+g.costsFinanced ≤ net x &&
  (!x.failedAnnualRentalCertification || classNumber x.facility.kind == 7) &&
  v.amount146 > 0 && v.population > 0 && v.allocatedThisYear ≤ ceiling v.population &&
  v.usedOrReducedThisYear ≤ v.allocatedThisYear && !g.issuePriceTerms.isEmpty &&
  (g.issuePriceTerms ++ g.nonLandAssetTerms).all (fun a => a.months > 0 && a.weight > 0) &&
  (g.financedLand == 0 || g.landLifeWeight > 0) && weights (ages g (net x)) > 0

def investor (x : Subscription) : Except String Effects := do
  if !valid x then throw "Review state or local issuer, facility, use, proceeds and statutory exceptions"
  let b := debt x
  let u := if Alt.exempt103 b then 0 else b.interest
  let ca := if b.caOrLocalCA then 0 else b.interest
  let a := Alt.preference57 b
  let r := Loss.simpleReturn {Loss.zero with wagesOneEarner := x.wages} 0 0 0 0
  let hh := {r.base.household with taxableInterest := u, taxExemptInterest := b.interest-u}
  let cc := {r.base.california with adjustments :=
              {otherStateMunicipalInterest := ca-u, otherSubtractions := u-ca}}
  let person ← Personal.calculate {r with base := {r.base with household := hh, california := cc},
                                           otherFederalAMTI := a}
  let priv := Alt.isPrivate x.use141
  return ⟨purpose x != .unqualified,net x,priv,if priv then capFraction x else 0,
    cap x.volume (capFraction x),tests147 x,b.arbitrage,b.meets149,u,ca,a,
    yearlyCertificate x.failedAnnualRentalCertification x.reasonableCauseNoWillfulNeglect,person⟩

theorem reconciles (us state : Nat) : (us:Int) + (↑(state-us):Int) - (↑(us-state):Int) = state := by omega

def rent (fees : Nat := 200000) (occupants : Nat := 40) (failed : Bool := false)
    (here : Bool := true) : Subscription :=
  let use := {Alt.selectExample true with privateUse := 9500000, paymentOrSecurity := 9500000}
  ⟨⟨2025,1,8⟩,here,use,⟨.residential false false [⟨100,12,occupants⟩],9500000,false,true⟩,0,
   ⟨38000000,10000000,0,0,10000000,true⟩,
   ⟨false,[⟨336,10000000⟩],[⟨300,9500000⟩],false,0,0,0,false,false,[],false,false,true,fees⟩,
   ⟨0,false,0,true⟩,⟨true,true,true,false,none,true,false⟩,false,failed,false,130000,120000,true⟩

def space (day : Nat) : Subscription :=
  {(rent 200000) with issued := ⟨2025,7,day⟩, facility := ⟨.spaceport,9500000,true,true⟩}

theorem enactment_day :
    Alt.exempt103 (debt (space 4)) = false ∧
    Alt.exempt103 (debt (space 5)) = true ∧
    Alt.preference57 (debt (space 5)) = 130000 := by decide +kernel

theorem issuance_cost :
    Alt.exempt103 (debt (rent 200000)) = true ∧
    Alt.exempt103 (debt (rent 200001)) = false := by decide +kernel

end TaxLaw.Issue
