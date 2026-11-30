import TaxLaw.TaxableIncomeAndAgeDeductions
import TaxLaw.KindsOfLoss
import TaxLaw.WorthlessnessChoice

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure StateDisaster where
  catastropheOrFireFloodExplosion : Bool
  governorOrMayorFindsSufficientSeverity : Bool
  treasuryFindsSufficientSeverity : Bool
  deriving Repr, ToJson, FromJson

structure DisasterEntry165 where
  event : Casualty.Loss
  state : Option StateDisaster := none
  deriving Repr, ToJson, FromJson

def byState165 (y : Nat) (q : DisasterEntry165) :=
  q.state.any (fun s => Disaster.otherStateDisaster y s.catastropheOrFireFloodExplosion
    s.governorOrMayorFindsSufficientSeverity s.treasuryFindsSufficientSeverity)

/-- A state-only event can give an ordinary federal loss from 2026.
    It supplies neither §165(i) nor a Stafford §401 major declaration. -/
def countCasualty165 (y : Nat) (t : Casualty.Totals) (v : DisasterEntry165) :=
  if v.event.federalAttribution == .notFederal && byState165 y v then
    {t with ordinaryLoss := t.ordinaryLoss + Casualty.afterPerEvent false v.event}
  else Casualty.accumulate false t v.event

structure PersonalLossYear where
  taxableYear : Nat
  cases : List DisasterEntry165
  preAdministrationAGI : Int
  trustOrEstateAdminDeduction : Nat := 0
  joint : Bool := false
  personalGainsAfter1033 : Nat
  verifiedAmountsDatesAndElections : Bool
  deriving Repr, ToJson, FromJson

def proofOfCasualties (q : PersonalLossYear) :=
  q.verifiedAmountsDatesAndElections && (q.taxableYear==2025 || q.taxableYear==2026) &&
    decide (q.cases.map (·.event.identifier)).Nodup && q.cases.all (fun v =>
      let e := v.event
      e.day.valid && e.day.year==q.taxableYear && !Casualty.conflicting e && !e.assets.isEmpty &&
        (!e.electPriorFederal || Casualty.allowElection false e))

def afterTrustCost (q : PersonalLossYear) :=
  (q.preAdministrationAGI-q.trustOrEstateAdminDeduction).toNat

def personalLoss165 (q : PersonalLossYear) :=
  let amounts := q.cases.foldl (countCasualty165 q.taxableYear) {}
  Casualty.allowance amounts q.personalGainsAfter1033 (afterTrustCost q)

/-- Supply the adjusted amount to the otherwise-complete deduction ledger.
    When using itemized deductions, recalculate their other limits first. -/
def nonItemizerLoss165 (q : PersonalLossYear) (x : DeductionYear) : Option Int :=
  if proofOfCasualties q && q.taxableYear==x.began && x.agi.toNat==afterTrustCost q &&
    rateYear63 x && !elected63 x && x.excessDisasterLossNotIncludedElsewhere==0 then
    some (netTaxBase63 {x with excessDisasterLossNotIncludedElsewhere := (personalLoss165 q).usableEitherElection})
  else none

def personal165Lines (q : PersonalLossYear) : List EstimateLine :=
  let ok := proofOfCasualties q
  let v := personalLoss165 q
  let t := v.totals
  let g := q.personalGainsAfter1033
  let losses := t.ordinaryLoss + t.specialLoss + min g t.offsetsOnly
  let deduction := v.additionalIfItemizing + v.usableEitherElection
  let reduced := g-t.offsetsOnly
  let m := baseLine ok
  let ordinary := baseLine (ok && !v.taxableAsCapital)
  let cap := baseLine (ok && v.taxableAsCapital)
  let unit := fun (f : Casualty.UnitLoss → Nat) =>
    m ((q.cases.flatMap (·.event.assets)).map f).sum
  let net := baseLine (ok && v.usableEitherElection>0)
  let state := numbers ok (q.cases.filter (byState165 q.taxableYear)).length
  let qualified := numbers ok (q.cases.filter (fun x => Casualty.qualified x.event)).length
  [m (t.offsetsOnly+t.ordinaryLoss+t.specialLoss) ++
      missingEstimate (!ok) "Confirm grouped events, insurance claims, basis and disaster declarations.",
   ordinary (v.lossesAgainstGains+deduction),ordinary g,ordinary deduction,
   cap v.excessGain,cap g,cap losses,m losses,m g,m losses,ordinary v.lossesAgainstGains,
   taxLine (ok && q.joint) "Combine both spouses.",m (afterTrustCost q),
   unit (fun x => if x.estateTaxLossClaimed then min x.adjustedFedBasis x.declineInFairMarketValue else 0),
   unit (·.coveredPortionLostThroughUntimelyClaim),m (t.ordinaryLoss+t.specialLoss),
   m (min g t.offsetsOnly),m (min g t.offsetsOnly),m reduced,
   state,state,taxLine ok "Include DC and the specified territories.",
   net deduction,net v.usableEitherElection,net v.additionalIfItemizing,
   m v.usableEitherElection,m t.specialLoss,m reduced,qualified,m t.specialLoss,qualified,qualified,
   taxLine ok "Use the FEMA incident period and its first day."]

def stateAndMajor (treasury : Bool) : PersonalLossYear :=
  let d : California.Date := ⟨2026,12,31⟩
  let major : Casualty.Loss :=
    ⟨1,d,.stafford401MajorInArea d,true,true,false,false,[⟨70000,70000,70000,20000,0,false⟩]⟩
  let fire := {major with identifier := 2,federalAttribution := .notFederal,inPresidentDesignatedArea := false,
                          assets := [⟨40100,41000,45000,0,0,false⟩]}
  {taxableYear := 2026,cases := [⟨major,none⟩,⟨fire,some ⟨true,true,treasury⟩⟩],
   preAdministrationAGI := 200000,joint := true, personalGainsAfter1033 := 30000,
   verifiedAmountsDatesAndElections := true}

theorem offsets_before_qualified_losses :
    let x := personalLoss165 (stateAndMajor false)
    let y := personalLoss165 (stateAndMajor true)
    (x.usableEitherElection,x.additionalIfItemizing,y.usableEitherElection,y.additionalIfItemizing) =
       (49500,0,19500,20000) ∧
    nonItemizerLoss165 (stateAndMajor false) (ageAndGiving 2026) = some 107000 ∧
    nonItemizerLoss165 (stateAndMajor true) (ageAndGiving 2026) = some 137000 := by decide +kernel

theorem casualty_gain_consumed_once (x : PersonalLossYear) :
    let v := personalLoss165 x
    v.excessGain + v.lossesAgainstGains = x.personalGainsAfter1033 := by
  unfold personalLoss165 Casualty.allowance
  dsimp
  omega

end TaxLaw.IncomeDeductionsLaw
