import TaxLaw.CourtCompensation
import TaxLaw.FranchiseOpinionRights
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CivilCostKind where
  | court | expert | necessaryStudy | lawyer
  deriving DecidableEq, Repr, ToJson, FromJson
structure CivilInvoice where
  incurredOrPerformed : Date
  kind : CivilCostKind
  incurredCents : Nat
  reasonableMarketCents : Nat
  stateAllocable : Bool
  prolongedUnreasonably : Bool
  minutes : Nat
  highestStateExpertHourlyCents : Nat
  courtFoundNecessary : Bool
  freeOrNominal : Bool
  awardPayableToAttorneyOrEmployer : Bool
  -- FTB index relative to the $125 base for this calendar year,
  -- before the special $10 rounding. Include prior indexation.
  indexedMultiplier : Option (Nat × Nat)
  courtSetHigherRateCents : Option Nat
  courtFoundSpecialFactor : Bool
  courtFoundCostOfLivingIncrease : Bool
  deriving Repr, ToJson, FromJson
def indexedCounselRate (mult : Nat × Nat) : Option Nat :=
  if mult.2 == 0 || mult.1 == 0 then none
  else some (1000 * ((125*mult.1+5*mult.2)/(10*mult.2)))
def baseCounselRate (income : Bool) (f : CivilInvoice) :=
  if !income then some (TraderRights.standardRate .sales)
  else if f.incurredOrPerformed.year < 2001 then some 12500
  else f.indexedMultiplier.bind indexedCounselRate
def allowedCounselRate (income : Bool) (f : CivilInvoice) :=
  (baseCounselRate income f).map fun base =>
    if f.courtFoundSpecialFactor || (!income && f.courtFoundCostOfLivingIncrease)
    then max base (f.courtSetHigherRateCents.getD 0) else base
def invoiceApplicable (income : Bool) (f : CivilInvoice) :=
  f.incurredOrPerformed.valid && (!income || civilDay ⟨1999,10,10⟩ + 180 < civilDay f.incurredOrPerformed)
def civilCostCeiling (income : Bool) (f : CivilInvoice) : Option Nat := do
  if !f.stateAllocable || f.prolongedUnreasonably then return 0
  guard (invoiceApplicable income f)
  let spent := min f.incurredCents f.reasonableMarketCents
  match f.kind with
  | .court => return spent
  | .expert => return min spent (f.minutes*f.highestStateExpertHourlyCents/60)
  | .necessaryStudy => return if f.courtFoundNecessary then spent else 0
  | .lawyer =>
    let rate ← allowedCounselRate income f
    let nominal := income && f.freeOrNominal && f.awardPayableToAttorneyOrEmployer
    return min (if nominal then f.reasonableMarketCents else spent) (f.minutes*rate/60)

inductive PartyDeterminer where
  | court | byAgreement | pending
  deriving DecidableEq, Repr, ToJson, FromJson
structure CivilCostClaim where
  stateParty : Bool
  determinationCollectionOrRefundUnderPart : Bool
  californiaCourtOfRecord : Bool
  civil : Bool
  declaratory : Bool
  stateOrTaxpayerCreditor : Bool
  substantialAmountSuccess : Bool
  substantialIssueSuccess : Bool
  selectedBy : PartyDeterminer
  courtFoundOtherRemediesExhausted : Bool
  appeal19324Available : Bool
  appealed19324 : Bool
  positionProvedUnjustifiedByParty : Bool
  positionProvedJustifiedByState : Bool
  instrument : Guidance
  issuedToThisTaxpayer : Bool
  applicableGuidanceIgnored : Bool
  adverseSimilarPublishedAppealOtherDistrict : Bool
  actionsJoinable : Bool
  sameTaxpayerReturnsJoinableInCourt : Bool
  courtDisallowsAggregation : Bool
  invoices : List CivilInvoice
  deriving Repr, ToJson, FromJson
def costCaseCovered (x : CivilCostClaim) :=
  x.stateParty && x.determinationCollectionOrRefundUnderPart && x.californiaCourtOfRecord && x.civil
def costProceedingsJoined (x : CivilCostClaim) :=
  (x.actionsJoinable || x.sameTaxpayerReturnsJoinableInCourt) && !x.courtDisallowsAggregation
def costCaseExhausted (income : Bool) (x : CivilCostClaim) :=
  x.courtFoundOtherRemediesExhausted && (!income || !x.appeal19324Available || x.appealed19324)
def publicGuidanceForCosts (x : CivilCostClaim) :=
  [Guidance.regulation,.legalRuling,.notice,.informationRelease,.announcement].contains x.instrument
def personalGuidanceForCosts (x : CivilCostClaim) :=
  x.issuedToThisTaxpayer && (x.instrument == .chiefCounselRuling || x.instrument == .determinationLetter)
def ignoredCostGuidance (x : CivilCostClaim) :=
  (publicGuidanceForCosts x || personalGuidanceForCosts x) && x.applicableGuidanceIgnored
def inconsistentCostFindings (x : CivilCostClaim) :=
  x.positionProvedUnjustifiedByParty && x.positionProvedJustifiedByState
def prevailedForCosts (income : Bool) (x : CivilCostClaim) :=
  costCaseCovered x && !inconsistentCostFindings x && !x.stateOrTaxpayerCreditor && x.selectedBy != .pending &&
    (x.substantialAmountSuccess || x.substantialIssueSuccess) &&
    (if income then !x.positionProvedJustifiedByState else x.positionProvedUnjustifiedByParty)
def costsAvailable (income : Bool) (x : CivilCostClaim) :=
  prevailedForCosts income x && costCaseExhausted income x && (income || !x.declaratory)
def allowableCostAward (income : Bool) (x : CivilCostClaim) :=
  if costCaseCovered x && inconsistentCostFindings x then none
  else if costsAvailable income x then (x.invoices.mapM (civilCostCeiling income)).map List.sum
  else some 0
theorem unsupported_expense_excluded (income : Bool) (f : CivilInvoice)
    (notAllocated : f.stateAllocable = false) : civilCostCeiling income f = some 0 := by
  simp [civilCostCeiling,notAllocated]

def exampleCivilInvoice : CivilInvoice :=
  ⟨⟨2025,5,5⟩,.lawyer,10000,25000,true,false,60,14000,false,false,false,some (8,5),none,false,false⟩
def awardClaimExample : CivilCostClaim :=
  ⟨true,true,true,true,false,false,true,false,.court,true,true,true,true,false,
    .notice,false,true,false,true,false,false,[exampleCivilInvoice]⟩
theorem cost_burden_and_nominal_counsel :
    let x := {awardClaimExample with positionProvedUnjustifiedByParty := false}
    allowableCostAward false x = some 0 ∧ allowableCostAward true x = some 10000 ∧
    allowableCostAward false awardClaimExample = some 7500 ∧
    allowableCostAward false {awardClaimExample with declaratory := true} = some 0 ∧
    allowableCostAward true {awardClaimExample with declaratory := true} = some 10000 ∧
    allowableCostAward false {awardClaimExample with positionProvedJustifiedByState := true} = none ∧
    allowableCostAward true {x with appealed19324 := false} = some 0 ∧
    civilCostCeiling true {exampleCivilInvoice with
      incurredCents := 0, freeOrNominal := true, awardPayableToAttorneyOrEmployer := true} = some 20000 ∧
    indexedCounselRate (1,1) = some 13000 := by decide +kernel
end TaxLaw.StateProcedureLaw
