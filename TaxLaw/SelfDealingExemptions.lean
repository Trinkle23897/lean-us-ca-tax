import TaxLaw.ExemptEventClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open CharityDuty (Interaction Act Event Conduct)

inductive OfficialPayment where
  | none | publicPrize74 | approvedScholarship117 | annuity401 | annuity404
  | otherAnnualBenefits (noncash : Bool) (totalValue : Nat)
  | chapter41Title5
  | domesticTravel (costTransport otherMaximum payment : Nat)
  deriving Repr, ToJson, FromJson

def OfficialPayment.exception : OfficialPayment → Bool
  | .none => false
  | .otherAnnualBenefits noncash n => noncash && n≤25
  | .domesticTravel transportation limit paid => decide (4*paid ≤ 4*transportation+5*limit)
  | _ => true

def OfficialPayment.row : OfficialPayment → Nat
  | .none => 0 | .publicPrize74 => 22 | .approvedScholarship117 => 23
  | .annuity401 => 24 | .annuity404 => 25 | .otherAnnualBenefits .. => 26
  | .chapter41Title5 => 27 | .domesticTravel .. => 28

def interactionRow : Interaction → Nat
  | .saleOrLease .. | .donatedProperty .. | .corporateChange .. => 8
  | .loanFromFoundation => 9
  | .loanOrGoodsToFoundation .. | .goodsFromFoundation .. => 10
  | .personalServices .. => 11 | .useOfAssets => 12 | .promiseToOfficial .. => 13

structure InsiderAct where
  connection : FoundationPerson
  interaction : Interaction
  officialPayment : OfficialPayment := .none
  officialKnew : Bool := false
  loanInsteadOfGoods : Bool := false
  coveredOldOfficeLease : Bool := false
  originalLeasePermissible : Bool := false
  renewedAtArmsLength : Bool := false
  participatedOtherThanAsManager : Bool
  given : Nat
  received : Nat
  peak : Nat
  undoneWherePossibleRestoredToHighestStandard : Bool
  clock : EventClock
  deriving Repr, ToJson, FromJson

def InsiderAct.leaseAllowed (s : InsiderAct) :=
  match s.interaction with
  | .saleOrLease true => s.coveredOldOfficeLease && s.originalLeasePermissible && s.renewedAtArmsLength
  | _ => false

def InsiderAct.deal (s : InsiderAct) : Option Act := do
  let base ← s.clock.facts .selfDeal 0 0 s.undoneWherePossibleRestoredToHighestStandard
  let p := s.connection
  let act := match s.interaction with
    | .saleOrLease _ => Interaction.saleOrLease s.leaseAllowed
    | other => other
  return ⟨p.basis .selfDeal,act,p.isOfficial,s.officialKnew,s.officialPayment.exception,
    s.participatedOtherThanAsManager,s.given,s.received,s.peak,base⟩

def priceInsider (s : InsiderAct) := s.deal.bind (fun t => (CharityDuty.selfDeal t).toOption)

def insiderRows (x : InsiderAct) : TradeRows :=
  let v := priceInsider x
  let r := v.bind (·.levy)
  let forbidden := v.any (·.qualifiesAsSelfDealing)
  let incoming := match x.interaction with | .loanOrGoodsToFoundation .. => true | _ => false
  let row := if incoming && x.loanInsteadOfGoods then 9 else interactionRow x.interaction
  let taxable := fun n => traceIf (forbidden && row==n) "Self-dealing"
  let subject := CharityDuty.barred .selfDeal (x.connection.basis .selfDeal)
  let excepted := subject && !forbidden && v.isSome
  let exempt := fun n => traceIf (excepted && row==n) "Excepted transaction"
  let office := x.connection.isOfficial && x.officialPayment.exception
  let specific := fun n => traceIf (office && n==x.officialPayment.row) "Permitted official payment"
  let legacy := traceIf x.leaseAllowed "Protected office lease"
  let standard := x.undoneWherePossibleRestoredToHighestStandard
  let cured := eventDateRow (if standard then x.clock.observed x.clock.cure else none)
  let low := valueIf forbidden ((v.map (·.initialBase)).getD 0 : Nat)
  let high := valueIf forbidden ((v.map (·.closeBase)).getD 0 : Nat)
  let donated := match x.interaction with | .donatedProperty .. => true | _ => false
  let corporate := match x.interaction with | .corporateChange .. => true | _ => false
  twoTierRows r ++ managerLimitRows r .selfDeal ++
  [[traceIf forbidden "Disqualified person transaction"],[taxable 8],[taxable 9],[taxable 10],[taxable 11],
   [taxable 12],[taxable 13],[traceIf excepted "Special exception"],
   [traceIf (donated && forbidden) "Encumbered donation treated as sale"],[exempt 9],
   [traceIf (incoming && excepted && row==10) "Free charitable use"],[exempt 10],[exempt 11],
   [traceIf (corporate && excepted) "Equal and fair corporate terms"],[traceIf office "Official exception"],
   [specific 22],[specific 23],[specific 24],[specific 25],[specific 26],[specific 27],[specific 28],
   [legacy],[legacy],[legacy],[legacy],[low]] ++ taxablePeriodRows x.clock standard ++
  [[cured],[low,high],[low],[high],[cured]]

def officialTravelBill (payment : Nat) : InsiderAct := {
  connection := {office := .stateLocal,annualOfficePay := 20000},interaction := .useOfAssets,
  officialPayment := .domesticTravel 500 100 payment,officialKnew := true,
  participatedOtherThanAsManager := true,given := payment,received := 0,peak := payment,
  undoneWherePossibleRestoredToHighestStandard := true,clock := foundationClock}

theorem travel_allowance_boundary :
    (priceInsider (officialTravelBill 625)).map (·.testedPartyLiable) = some false ∧
    ((priceInsider (officialTravelBill 626)).bind (·.levy)).map (·.principalRemainingCents) =
      some 12520 := by decide +kernel

namespace JeopardyInstances
deriving instance Repr, ToJson, FromJson for CharityDuty.ProgramInvest
end JeopardyInstances

structure FoundationRisk where
  investment : CharityDuty.ProgramInvest
  outlay : Nat
  clock : EventClock
  deriving Repr, ToJson, FromJson

def jeopardyTax (q : FoundationRisk) : Option CharityDuty.Charges := do
  let base := if CharityDuty.dangerous q.investment then q.outlay else 0
  let x ← q.clock.facts .jeopardy base base (CharityDuty.safeAgain q.investment)
  (CharityDuty.collect x).toOption

def riskRows (x : FoundationRisk) : TradeRows :=
  let r := jeopardyTax x
  let p := x.investment
  let safe := CharityDuty.safeAgain p
  let disposed := eventDateRow (if safe then x.clock.observed x.clock.cure else none)
  twoTierRows r ++
  [[traceIf (p.primaryCharity && !p.significantEarningOrAppreciationPurpose) "Program-related investment"]] ++
  managerLimitRows r .jeopardy ++ [[valueIf (CharityDuty.dangerous p) x.outlay]] ++
    taxablePeriodRows x.clock safe ++ [[disposed],[disposed]]

def assetReinvested (risky : Bool) : FoundationRisk := ⟨⟨true,false,true,true,risky⟩,250000,foundationClock⟩

theorem sale_alone_does_not_cure :
    (jeopardyTax (assetReinvested true)).map (·.principalRemainingCents) = some 11250000 ∧
    (jeopardyTax (assetReinvested false)).map (·.principalRemainingCents) = some 5000000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
