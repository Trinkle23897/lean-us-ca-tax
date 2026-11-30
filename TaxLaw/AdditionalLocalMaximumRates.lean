import TaxLaw.BaseLocalMaximumRates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def revenueRate (b : Bool) (amount : Rat) (taxable : Nat) :=
  exactPercent (b && taxable>0) (100*amount/taxable) ++ seek (b && taxable == 0) "Verify current taxable base."
def excessAudit (levied found refused : Bool) :=
  regionalRow levied "Controller may audit the rate." ++
  regionalRow (levied && found) "Immediately notify agency. Reduce rate appropriately next fiscal year." ++
  regionalRow (levied && found && refused) "Controller requests Attorney General mandate action under CCP 1084 et seq."
inductive MandateCost where
  | federal | court | initiative | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure MandatedLevy where
  source : MandateCost
  requiredCost : Nat
  federalAndStateFunding : Nat
  taxable : Nat
  levyDate : Option Date
  raised : Nat
  controllerReview : Bool
  avoidanceLitigation : Bool
  controllerFindsNoMandate : Bool
  refused : Bool
  changeToMandate : Option Date
  recurringContractCosts : Bool
  finalCourtOrderAffirms : Bool
  deriving Repr, ToJson, FromJson
def mandatedRows (src : String) (x : MandatedLevy) : Plan RegionalEffect :=
  let b := x.source != .other
  let needed := x.requiredCost-x.federalAndStateFunding
  let court := x.source == .court
  let excess := x.controllerReview && (x.raised>needed || (court && x.avoidanceLitigation) ||
    ((court || x.source == .federal) && x.controllerFindsNoMandate))
  let prior := x.levyDate.any fun d => x.changeToMandate.any (fun c => d.stamp<c.stamp)
  if src == "2271" then
    ⟨src,[historicalBound b ++ regionalAmount b needed ++ revenueRate b needed x.taxable,
      excessAudit x.levyDate.isSome excess x.refused]⟩
  else ⟨src,[regionalRow (b && LevyAuthority.renew2271 x.recurringContractCosts prior x.finalCourtOrderAffirms)
      "Levy may continue to pay recurring contract costs despite reversal, repeal, stay or invalidation.",
    regionalRow (b && x.finalCourtOrderAffirms) "End continuation after final order upholding change."]⟩

structure ContractGrowth where
  priorAssessed : Nat
  nowAssessed : Nat
  populationAndLivingPPM : Int
  deriving Repr, ToJson, FromJson
def adjustedContract (year : Nat) (base : Rat) : List ContractGrowth → Option Rat
  | [] => some base
  | p::more =>
    let previous := if year == 1981 then 4*p.priorAssessed else p.priorAssessed
    let factor := max ((1000000+(p.populationAndLivingPPM : Rat))/1000000) ((p.nowAssessed : Rat)/previous)
    if previous == 0 then none else adjustedContract (year+1) (base*factor) more
structure HistoricContract where
  signedOrEntered : Date
  governingOrVoterApproval : Option Date
  writtenLeaseContractAgreementOrLaborDetermination : Bool
  contractOrLease : Bool
  anticipatedDesignLiability : Option Date
  anticipatedAcquisition : Option Date
  laterMutualAdditionOutsideExceptions : Bool
  year : Nat
  cost1972 : Nat
  budgeted1972 : Bool
  annualGrowthSince1973 : List ContractGrowth
  currentCost : Nat
  currentBase : Nat
  terminated : Bool
  newSubstantiallySimilarServicesOrGoods : Bool
  personalServicesConsumablesOrPersonalProperty : Bool
  involvesRealProperty : Bool
  finalFullYearExtraPPM : Nat
  deriving Repr, ToJson, FromJson
def historicContractRows (src : String) (x : HistoricContract) : Plan RegionalEffect :=
  let prior := fun (d : Date) => decide (d.stamp < 19730101)
  let design := x.anticipatedDesignLiability.any prior
  let land := x.anticipatedAcquisition.any prior
  let anticipated := x.contractOrLease && x.signedOrEntered.stamp > 19730101 && (design || land)
  let allowed := x.writtenLeaseContractAgreementOrLaborDetermination &&
    (prior x.signedOrEntered || x.governingOrVoterApproval.any prior || anticipated) &&
    !x.laterMutualAdditionOutsideExceptions
  let active := allowed && !x.terminated && x.year≥1973
  let newCost := x.cost1972 == 0 || !x.budgeted1972
  let base := adjustedContract 1973 x.cost1972 x.annualGrowthSince1973
  let complete := base.isSome && x.annualGrowthSince1973.length == x.year-1972
  let raised := active && !newCost && complete
  let increase := max 0 ((x.currentCost : Rat) - base.getD 0)
  let same := x.newSubstantiallySimilarServicesOrGoods && x.personalServicesConsumablesOrPersonalProperty && !x.involvesRealProperty
  if src == "2273.1" then
    ⟨src,[regionalRow anticipated "Apply 2273 to later signed contract or lease.",
      regionalRow (design || land) "Formal implementation before January 1, 1973.",
      regionalRow design "Substantial architectural or engineering liability.",regionalRow land "Acquisition of land or improvements."]⟩
  else ⟨src,[historicalBound allowed,parcelTest (active && newCost && x.currentCost>0),
    parcelTest (raised && increase>0),
    regionalAmount (active && newCost) x.currentCost ++ revenueRate (active && newCost) x.currentCost x.currentBase,
    seek (active && !newCost && !complete) "Complete year-by-year assessment and population/cost history from 1973." ++
      measured raised (base.getD 0) ++ measured raised increase ++ revenueRate raised increase x.currentBase,
    ppmRow (allowed && x.terminated) (if same then x.finalFullYearExtraPPM else 0),
    regionalRow allowed "Includes options and contingent promises." ++
      regionalRow x.laterMutualAdditionOutsideExceptions "Exclude mutual post-cutoff additions outside statutory exceptions."]⟩
def roadContract : HistoricContract :=
  ⟨⟨1974,4,28⟩,none,true,true,some ⟨1972,12,30⟩,none,false,1974,20000,true,
   [⟨1000000,1100000,40000⟩,⟨1100000,1144000,80000⟩],29000,1144000,false,false,false,true,0⟩
theorem assessed_conversion_for_contract :
    adjustedContract 1981 100 [⟨100,400,10000⟩] = some 101 ∧
    adjustedContract 1982 100 [⟨100,400,10000⟩] = some 400 := by decide +kernel

structure EmergencyRate where
  findings : LevyAuthority.Emergency
  agencyResolutionReceived : Bool
  evidenceRequested : Bool
  totalApproved : Nat
  portionsAlreadyRaised : Nat
  taxable : Nat
  deriving Repr, ToJson, FromJson
def emergencyRateRows (src : String) (x : EmergencyRate) : Plan RegionalEffect :=
  let e := x.findings
  let initial := e.qualifyingUnmet && LevyAuthority.enoughVotes e.yes e.members
  let more := initial && e.inadequate
  let hearing := more && x.agencyResolutionReceived
  let grant := hearing && LevyAuthority.controllerGrant e
  let status := LevyAuthority.emergencyRelief e
  let ok := x.portionsAlreadyRaised + status.moreCents ≤ x.totalApproved
  ⟨src,[historicalBound initial ++ measured initial ((status.initialHundredthsCent : Rat)/100),
    startsOn initial ⟨status.oneYear,7,1⟩ ++ dueOn initial ⟨status.oneYear+1,6,30⟩,
    regionalRow more "Agency may request additional authorization by resolution.",
    regionalRow (hearing && x.evidenceRequested) "Furnish Controller evidence.",
    regionalRow hearing "Public hearing in or as near jurisdiction as practicable. Environmental causes include water board orders." ++
      regionalRow grant "Controller authorizes on findings of uncovered disaster or emergency cost, sole-source local responsibility, external cause and public danger.",
    regionalRow grant "Raise at once or in annual portions at agency discretion." ++ regionalAmount grant x.totalApproved,
    seek (grant && !ok) "Portion exceeds unraised authorization." ++
      regionalAmount (grant && ok) status.moreCents ++ revenueRate (grant && ok) status.moreCents x.taxable]⟩

structure LightingDistrict where
  existedJan1976 : Bool
  streetLightingOnly : Bool
  lightsOperating1972 : Bool
  year : Nat
  electricity1972 : Nat
  assessed1972 : Nat
  annualAdjustments : List LocalGrowth
  currentAssessed : Nat
  currentElectricityForOldLights : Nat
  deriving Repr, ToJson, FromJson
def lightingRows (src : String) (x : LightingDistrict) : Plan RegionalEffect :=
  let b := x.existedJan1976 && x.streetLightingOnly && x.lightsOperating1972
  let base := (x.electricity1972 : Rat)/x.assessed1972
  let valid := b && x.assessed1972>0 && x.annualAdjustments.length == x.year-1972 &&
    x.annualAdjustments.all (fun p => p.securedBase>0)
  let rate := x.annualAdjustments.foldl (fun r p => r + increase2266 r p) base
  let funded := rate*x.currentAssessed
  let net := (x.currentElectricityForOldLights : Rat)-funded
  ⟨src,[historicalBound b,regionalAmount b x.electricity1972,exactPercent (b && x.assessed1972>0) (100*base),
    exactPercent valid (100*rate) ++ seek (b && !valid) "Check assessment and annual section 2266 adjustments.",
    measured valid funded,measured valid net ++ regionalRow (valid && net<0) "Reduce levy to eliminate negative balance." ++
      regionalRow (valid && net>0) "Extraordinary cost may be levied." ++ revenueRate valid net x.currentAssessed]⟩
end TaxLaw.StateProcedureLaw
