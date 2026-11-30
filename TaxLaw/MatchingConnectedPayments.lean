import TaxLaw.ExpenseOnPublicIssues
import TaxLaw.RelatedLoss

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Related
deriving instance Repr, ToJson, FromJson for Link
deriving instance Repr, ToJson, FromJson for Related.Transfer
deriving instance Repr, ToJson, FromJson for Attribution

inductive Connection267 where
  | noEntity | partnership | sCorp
  deriving BEq, Repr, ToJson, FromJson

structure PartnershipExpense267 where
  kind : Connection267 := .noEntity
  directOrAttributedInterest : Bool := false
  relatedToHolder : Bool := false
  coPartnerAndTransactionConcernsThatPartnership : Bool := false
  cCorporationShareholderBP : Option Nat := none
  guaranteedPayment707c : Bool := false
  lowIncome1250 : Bool := false
  indirectHousingInterest : Bool := false
  partnerGroupAggregateBP : Nat := 10000
  continuousPriorOwnershipMonths : Nat := 0
  acquiredFromHUDorLocalHousingAuthority : Bool := false
  unconditionalPaymentWithinMonths : Option Nat := none
  annualInterestBP : Option Nat := none
  deriving Repr, ToJson, FromJson

namespace PartnershipExpense267
def small (x : PartnershipExpense267) :=
  x.partnerGroupAggregateBP≤500 &&
   (x.continuousPriorOwnershipMonths≥24 || x.acquiredFromHUDorLocalHousingAuthority)
def spared (x : PartnershipExpense267) :=
  x.kind== .partnership && x.lowIncome1250 && x.small &&
   (x.directOrAttributedInterest || x.relatedToHolder) &&
   x.unconditionalPaymentWithinMonths.any (· ≤ 120) && x.annualInterestBP.all (· ≤ 1200)
def addRelationship (x : PartnershipExpense267) :=
  x.kind != .noEntity && !x.spared &&
   (x.directOrAttributedInterest || x.relatedToHolder || x.coPartnerAndTransactionConcernsThatPartnership)
end PartnershipExpense267

structure Matching267 where
  sale : Related.Transfer
  endOfPaymentYear : List Link := []
  trustLinkBNumber : Nat := 4
  trustOwnsStock : Bool := false
  secondCorporationIsS : Bool := false
  attributionSource : Attribution := .direct
  alsoOwnsApartFromFamily : Bool := false
  alreadyDeferredReleasedUnderConsolidationRules : Bool := false
  resaleGain : Nat
  allocableLossReducing1or11 : Nat
  wash1091 : Bool := false
  employeeOwnerAndPersonalServiceCorporation : Bool := false
  passthrough : PartnershipExpense267 := {}
  onlyIncludibleWhenPaid : Bool := false
  normalDay : Nat
  inclusionDay : Option Nat
  foreign : Bool := false
  cfcOrPFIC : Bool := false
  regulationsExemptForeignAccrual : Bool := false
  amountInYearBeforePaid : Nat := 0
  attributableGross958aInclusion : Nat := 0
  deriving Repr, ToJson, FromJson

namespace Matching267
def relatedAtClose (x : Matching267) :=
  x.employeeOwnerAndPersonalServiceCorporation || x.passthrough.addRelationship || x.endOfPaymentYear.any (covered false)
def matchRequired (x : Matching267) :=
  x.relatedAtClose && x.onlyIncludibleWhenPaid &&
    !(x.passthrough.kind== .partnership && x.passthrough.guaranteedPayment707c)
def domesticDay (x : Matching267) :=
  if x.foreign then none
  else matchDay x.endOfPaymentYear x.relatedAtClose x.matchRequired x.normalDay x.inclusionDay
def recognized (x : Matching267) :=
  subsequentGain x.resaleGain x.allocableLossReducing1or11 x.wash1091 (lossRule x.sale)
def links (x : Matching267) (r : Link) : Nat :=
  match r with
  | .relatives _ => 1
  | .personOrTrustToCorp _ => if x.trustOwnsStock then 8 else 2
  | .group _ => 3
  | .trust _ => x.trustLinkBNumber
  | .controlled501 => 9
  | .corpPartnership .. => 10
  | .commonSAndSOrC .. => if x.secondCorporationIsS then 11 else 12
  | .executorBeneficiary _ => 13

def lines (x : Matching267) : List EstimateLine :=
  let a := x.sale
  let group := groupLoss a
  let rule := lossRule a
  let denied := rule== .denied a.loss
  let deferred := rule== .deferred a.loss
  let resale := denied && x.resaleGain>0
  let cfc := x.foreign && x.cfcOrPFIC
  let t := metTest
  let b := fun n => t (a.links.any (fun r => x.links r==n && covered true r) ||
    x.endOfPaymentYear.any (fun r => x.links r==n && covered false r))
  let z := x.passthrough
  let pass := z.kind != .noEntity
  let partnership := z.kind== .partnership
  let housing := partnership && z.lowIncome1250
  let inventory := inventoryLink a && a.bothDealerPropertyOrdinaryForeignExceptionAllowed
  let ric := a.redeemableRICOnDemandByRICExceptionAllowed
  [baseLine denied a.loss ++ taxLine a.liquidation "Complete liquidation exception.",
   t x.matchRequired,t x.onlyIncludibleWhenPaid,t x.relatedAtClose,
   numbers x.domesticDay.isSome (x.domesticDay.getD 0) ++
    missingEstimate (!x.foreign && x.matchRequired && x.inclusionDay.isNone) "Wait for inclusion day.",
   missingEstimate (x.foreign && !cfc) "Apply the regulations for non-US payees.",
   baseLine (cfc && !x.regulationsExemptForeignAccrual) (min x.amountInYearBeforePaid x.attributableGross958aInclusion),
   t (cfc && x.regulationsExemptForeignAccrual),
   t (x.relatedAtClose || a.links.any (covered true)),b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9,b 10,
   t (a.links.any (fun r => match r with | .corpPartnership f .. => majority f | _ => false)),
   t (a.links.any (fun r => match r with | .corpPartnership _ k p => majority k || majority p | _ => false)),
   b 11,b 12,b 13,t (x.attributionSource != .direct),t (x.attributionSource== .entity),
   t (x.attributionSource== .family),t (fromPartner x.alsoOwnsApartFromFamily x.attributionSource),b 1,
   t (mayPassAgain x.attributionSource),t resale,t denied,t (x.resaleGain>0),
   baseLine resale x.recognized,baseLine (resale && x.wash1091) x.resaleGain,
   baseLine resale (min x.allocableLossReducing1or11 a.loss),
   t pass,t pass,t (pass && z.directOrAttributedInterest),
   t (partnership && z.directOrAttributedInterest),t (z.kind== .sCorp && z.directOrAttributedInterest),
   t (pass && z.coPartnerAndTransactionConcernsThatPartnership),t (pass && z.relatedToHolder),
   t z.addRelationship,t pass,t partnership,t (z.kind== .sCorp),t partnership,
   taxLine partnership "Omit partner-to-partner attribution.",
   t (partnership && z.cCorporationShareholderBP.any (· ≥ 500)),
   t (partnership && z.guaranteedPayment707c),t z.spared,t (housing && z.small && z.directOrAttributedInterest),
   t (housing && z.small && z.relatedToHolder),t (housing && z.small),
   t (housing && z.continuousPriorOwnershipMonths≥24),t (housing && z.acquiredFromHUDorLocalHousingAuthority),
   rateAtRow housing z.partnerGroupAggregateBP 10000,t z.spared,
   t (housing && z.unconditionalPaymentWithinMonths.any (· ≤ 120)),t (housing && z.annualInterestBP.any (· ≤ 1200)),
   t housing,t (housing && !z.indirectHousingInterest),t (housing && z.indirectHousingInterest),
   taxLine partnership "Test §707(b) separately.",
   t group,rateAtRow group 50 100,t group,t deferred,t deferred,
   baseLine deferred (if x.alreadyDeferredReleasedUnderConsolidationRules then 0 else a.loss),
   t (a.links.any (fun r => match r with | .group disc => disc | _ => false)),
   t inventory,t inventory,t inventory,t inventory,t inventory,t (group && a.forexLoanReliefUnderRegulation),
   t ric,t ric,t ric,t (deferred || denied),t a.section1041a]
end Matching267

def partnerAndFamily267 (bp : Nat) : Matching267 :=
  { sale:=⟨4000,[.relatives .halfSibling],false,false,false,false,false⟩,
    resaleGain:=6000,allocableLossReducing1or11:=4000,normalDay:=20251231,
    inclusionDay:=some 20260201,onlyIncludibleWhenPaid:=true,
    passthrough:=
      {kind:= .partnership,directOrAttributedInterest:=true,lowIncome1250:=true,
       partnerGroupAggregateBP:=bp,continuousPriorOwnershipMonths:=24,
       unconditionalPaymentWithinMonths:=some 120,annualInterestBP:=some 1200} }

theorem low_income_matching_keeps_independent_relationship :
    (partnerAndFamily267 500).domesticDay=some 20251231 ∧
    (partnerAndFamily267 501).domesticDay=some 20260201 ∧
    ({partnerAndFamily267 500 with endOfPaymentYear:=[.relatives .spouse]} : Matching267).domesticDay=some 20260201 ∧
    (partnerAndFamily267 500).recognized=2000 ∧
    ({partnerAndFamily267 500 with wash1091:=true} : Matching267).recognized=6000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
