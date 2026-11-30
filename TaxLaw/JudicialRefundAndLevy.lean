import TaxLaw.MarketEntries
import TaxLaw.DistrictAction
import TaxLaw.RefundSuits
import TaxLaw.PropertySecurity
import TaxLaw.CollectionDamages

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive RecoveryAction where
  | ordinary | excise | estate | penalty6700or6701
  deriving Repr, DecidableEq, ToJson, FromJson

inductive LienSaleType where
  | judicial | nonjudicial | landForfeit
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OwnerAction where
  | levyGoods | levyMoney | levySale | surplus | fund | value
  deriving Repr, DecidableEq, ToJson, FromJson

structure TaxRefundSuit where
  facts : Remedy.RefundSuit
  matter : RecoveryAction
  validClaimExceptFullPayment : Bool := false
  officerOnlyErrorUSServed : Bool := false
  claimsCourt : Bool := false
  firstTierPaidForSecond : Bool := false
  sameActPriorExciseCase : Bool := false
  estate6166 : Bool := false
  acceleratedInstallments : Bool := false
  installmentsPaid : Nat := 0
  dueAtSuit : Nat := 0
  pendingEstateCase : Bool := false
  pendingInstallmentCase : Bool := false
  installmentsDueAfterFinal : Option Nat := none
  deficiencyPetitionEnd : Option California.Date := none
  overlappingTaxCourtJurisdiction : Bool := false
  deriving Repr, ToJson, FromJson
def estateAllowsSuit (x : TaxRefundSuit) :=
  x.matter == .estate && x.estate6166 && !x.acceleratedInstallments &&
    x.installmentsPaid ≥ x.dueAtSuit && !x.pendingEstateCase && !x.pendingInstallmentCase
def refundSuit7422 (x : TaxRefundSuit) :=
  let excise := x.matter == .excise
  let paid := x.facts.taxPaidAndValidPriorClaimSameGrounds || (x.validClaimExceptFullPayment &&
    (estateAllowsSuit x || (excise && x.firstTierPaidForSecond)))
  let z := Remedy.suit true {x.facts with taxPaidAndValidPriorClaimSameGrounds := paid}
  {z with mayStartOnFacts := z.mayStartOnFacts &&
    !(excise && x.sameActPriorExciseCase) && !(x.matter == RecoveryAction.penalty6700or6701 && x.claimsCourt)}
def returnInstallments (x : TaxRefundSuit) :=
  if estateAllowsSuit x then x.installmentsPaid-x.installmentsDueAfterFinal.getD x.installmentsPaid else 0
def suitPause (x : TaxRefundSuit) :=
  x.deficiencyPetitionEnd.map (California.Statute.plusDays 60)
structure LienSale where
  kind : LienSaleType
  -- For the judicial route, a covered case where the US is not joined.
  begunOrSold : California.Date
  dulyFiled : Option California.Date
  localLawRemoves : Bool
  beforeDistribution : Bool := true
  filingProvision : Bool := true
  compliantNotice : Option California.Date := none
  consentFree : Bool := false
  perishable : Bool := false
  proceedsAfterCosts : Nat := 0
  realtyPriorLien : Bool := false
  entitledToRedeem : Bool := false
  localPeriodDays : Nat := 0
  redeemed : Bool := false
  deriving Repr, ToJson, FromJson
def filingPreservesLien (x : LienSale) :=
  x.filingProvision && x.dulyFiled.any (fun d =>
    if x.kind == .judicial then d.stamp ≤ x.begunOrSold.stamp else civilDay d + 30 < civilDay x.begunOrSold)
def timelySaleNotice (x : LienSale) :=
  x.compliantNotice.any (fun d => civilDay d+25 ≤ civilDay x.begunOrSold)
def specialSaleNotice (x : LienSale) :=
  x.perishable && x.compliantNotice.any (fun d => d.stamp ≤ x.begunOrSold.stamp)
def releasedInSale (x : LienSale) :=
  if x.kind == .judicial then !filingPreservesLien x && x.localLawRemoves else
  x.consentFree || specialSaleNotice x ||
    ((!filingPreservesLien x || timelySaleNotice x) && x.localLawRemoves)
def redeemBy7425 (x : LienSale) :=
  (Proceedings.federalWindow (x.kind != .judicial && x.realtyPriorLien)
     x.entitledToRedeem (releasedInSale x) x.localPeriodDays).map
       (fun d => California.Statute.plusDays d x.begunOrSold)
structure InjuredOwner where
  ground : OwnerAction
  factsAndTiming : Bool
  liabilityFound : Bool
  interestSupersedesAndIrreparable : Bool := false
  propertyInUSPossession : Bool := false
  soldToUnitedStates : Bool := false
  minimumPrice : Nat := 0
  realized : Nat := 0
  preLevyValue : Nat := 0
  excessOrFund : Nat := 0
  receivedSoldOrDeposited : Option California.Date := none
  discharge : Option DueProcess.ThirdParty := none
  harm : Option TraderRights.Harm := none
  overlappingAwardCents : Nat := 0
  deriving Repr, ToJson, FromJson
def substituteRelief (x : InjuredOwner) : Option DueProcess.Resolution := do
  let p ← x.discharge
  (← (DueProcess.remedies p).toOption).us
def entitled7426 (x : InjuredOwner) :=
  x.factsAndTiming && (x.ground != .value || (substituteRelief x).any (·.filedHereInTime))
def proceeds7426 (x : InjuredOwner) :=
  if x.soldToUnitedStates then max x.realized x.minimumPrice else x.realized
def recover7426 (x : InjuredOwner) :=
  if !(entitled7426 x && x.liabilityFound) then 0 else
  match x.ground with
  | .levyGoods => 0
  | .levyMoney => x.realized
  | .levySale => max (proceeds7426 x) x.preLevyValue
  | .surplus | .fund => x.excessOrFund
  | .value => ((substituteRelief x).bind (·.refundWithInterest)).getD 0
def extra7426 (x : InjuredOwner) : Nat :=
  match x.harm with
  | none => 0
  | some h =>
    if entitled7426 x && (h.basis == .irsCollectionNegligent || h.basis == .irsCollectionRecklessOrIntentional)
    then (TraderRights.judgment {h with actualDirectEconomicCents := h.actualDirectEconomicCents-x.overlappingAwardCents}).awardCents
    else 0
def interest7426 (x : InjuredOwner) :=
  if [OwnerAction.levyMoney,.levySale,.value].contains x.ground && recover7426 x > 0
    then x.receivedSoldOrDeposited else none
inductive RecoveryResponse where
  | refundCase (gate : Remedy.SuitResult) (stayThrough : Option California.Date)
      (yieldJurisdiction substituteUS : Bool) (refundInstallments : Nat)
  | sale (discharged : Bool) (reservedProceeds : Nat)
      (reservedThrough redemptionEnd : Option California.Date)
  | thirdPerson (maySue returnItem mayEnjoin : Bool) (ceilingDollars releaseBond : Nat)
      (interestFrom : Option California.Date) (damagesCents : Nat)
  deriving Repr, DecidableEq, ToJson
def installmentSuit : TaxRefundSuit :=
  {facts := Remedy.sue true true, matter := .estate,estate6166 := true,installmentsPaid := 70000,
   dueAtSuit := 70000, installmentsDueAfterFinal := some 56500}
def nonjudicialLot : LienSale :=
  {kind := .nonjudicial,begunOrSold := ⟨2025,8,1⟩,dulyFiled := some ⟨2025,7,1⟩,localLawRemoves := true,
   compliantNotice := some ⟨2025,7,7⟩,realtyPriorLien := true, entitledToRedeem := true}
def injuredLot : InjuredOwner :=
  {ground := .levySale,factsAndTiming := true,liabilityFound := true, realized := 70000, preLevyValue := 95000}

def refundCourtCaseValue (x : TaxRefundSuit) : RecoveryResponse :=
  .refundCase (refundSuit7422 x) (suitPause x) x.overlappingTaxCourtJurisdiction
    (x.officerOnlyErrorUSServed && !x.claimsCourt) (returnInstallments x)

def publicLienSaleValue (x : LienSale) : RecoveryResponse :=
  let discharge := releasedInSale x
  let perishable := x.kind != .judicial && specialSaleNotice x
  let reserve := perishable || (discharge && x.kind == .judicial && x.beforeDistribution)
  .sale discharge (if reserve then x.proceedsAfterCosts else 0)
    (if perishable then some (California.Statute.plusDays 30 x.begunOrSold) else none) (redeemBy7425 x)

def nondebtorReliefValue (x : InjuredOwner) : RecoveryResponse :=
  let ok := entitled7426 x
  let release := if ok && x.ground == .value && x.liabilityFound then
    ((substituteRelief x).bind (·.excessBondOnReview)).getD 0 else 0
  .thirdPerson ok (ok && x.liabilityFound && x.ground == .levyGoods && x.propertyInUSPossession)
    (ok && x.interestSupersedesAndIrreparable) (recover7426 x) release (interest7426 x) (extra7426 x)


theorem nonjudicial_sale_thresholds :
    releasedInSale nonjudicialLot = true ∧
    releasedInSale {nonjudicialLot with compliantNotice := some ⟨2025,7,8⟩} = false ∧
    releasedInSale {nonjudicialLot with compliantNotice := none,dulyFiled := some ⟨2025,7,2⟩} = true :=
  by decide +kernel
theorem returned_value_floor :
    recover7426 injuredLot = 95000 ∧
    recover7426 {injuredLot with soldToUnitedStates := true, minimumPrice := 98000} = 98000 :=
  by decide +kernel

def refundCourtCaseRows (x : TaxRefundSuit) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let day (d : Option California.Date) := dateIf d.isSome (d.getD ⟨2025,1,1⟩)
  let estate := x.matter == .estate && x.estate6166
  let ex := x.matter == .excise

  [[ok (refundSuit7422 x).mayStartOnFacts],
   [traceIf true "Protest unnecessary"],
   [traceIf x.officerOnlyErrorUSServed "Treat agency claim as against United States for res judicata"],
   [dateIf true x.facts.taxPaid],
   [day (suitPause x), ok x.overlappingTaxCourtJurisdiction],
   [traceIf true "United States is proper party"],
   [traceIf (x.officerOnlyErrorUSServed && !x.claimsCourt) "Substitute United States as of commencement"],
   [ok (ex && x.firstTierPaidForSecond)],
   [checkIf ex "§4963"],
   [ok (ex && x.sameActPriorExciseCase)],
   [traceIf ex "Determine all covered questions on same act"],
   [checkIf false "Repealed"],
   [ok (x.claimsCourt && x.matter == .penalty6700or6701)],
   [ok (estateAllowsSuit x)],
   [ok estate],
   [ok (estate && !x.acceleratedInstallments)],
   [valueIf estate x.installmentsPaid],
   [ok (estate && !x.pendingEstateCase)],
   [ok (estate && !x.pendingInstallmentCase)],
   [valueIf (estateAllowsSuit x) (returnInstallments x)],
   [checkIf true "chapter 65 (relating to abatements, credit, and refund) and chapter 66 (relating to limitations)"],
   [checkIf true "507 of Title 28 of the United States Code"],
   [checkIf true "1346 of Title 28 of the United States Code"],
   [checkIf true "2006 of Title 28 of the United States Code"]]

def publicLienSaleRows (x : LienSale) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let day (d : Option California.Date) := dateIf d.isSome (d.getD ⟨2025,1,1⟩)
  let judicial := x.kind == .judicial
  let filed := filingPreservesLien x
  let discharged := releasedInSale x

  [[ok judicial],
   [ok (judicial && filed)],
   [ok (judicial && !filed)],
   [valueIf (judicial && discharged && x.beforeDistribution) x.proceedsAfterCosts],
   [ok (!judicial)],
   [ok (!judicial && filed && !discharged)],
   [ok (!judicial && discharged)],
   [ok (!judicial && !filed)],
   [ok (!x.filingProvision)],
   [ok (timelySaleNotice x)],
   [ok (timelySaleNotice x)],
   [ok x.consentFree],
   [dateIf (!judicial && specialSaleNotice x) (California.Statute.plusDays 30 x.begunOrSold)],
   [ok (x.kind == .landForfeit)],
   [day (redeemBy7425 x)],
   [checkIf x.redeemed "28 USC §2410(d)"],
   [traceIf x.redeemed "Obtain title documents or execute certificate"],
   [traceIf x.redeemed "Record promptly"],
   [traceIf x.redeemed "Certificate prima facie evidence"]]

def nondebtorReliefRows (x : InjuredOwner) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let day (d : Option California.Date) := dateIf d.isSome (d.getD ⟨2025,1,1⟩)
  let allowed := entitled7426 x
  let kind (g : OwnerAction) := allowed && x.ground == g
  let levy := kind .levyGoods || kind .levySale || kind .levyMoney
  let limit (b : Bool) := valueIf b (recover7426 x)

  [[ok levy],
   [ok (kind .surplus)],
   [ok (kind .fund)],
   [day ((substituteRelief x).map (·.nominalLastDay))],
   [ok allowed],
   [ok (allowed && x.interestSupersedesAndIrreparable)],
   [ok (levy && x.liabilityFound)],
   [ok (kind .levyGoods && x.liabilityFound && x.propertyInUSPossession)],
   [limit (kind .levyMoney)],
   [limit (kind .levySale)],
   [valueIf (kind .levySale) (proceeds7426 x)],
   [valueIf (kind .levySale) x.preLevyValue],
   [valueIf (kind .levySale && x.soldToUnitedStates) (proceeds7426 x)],
   [limit (kind .surplus)],
   [limit (kind .fund)],
   [limit (kind .value), valueIf (kind .value) (((substituteRelief x).bind (·.excessBondOnReview)).getD 0 : Nat)],
   [traceIf allowed "Underlying assessment conclusively valid"],
   [traceIf allowed "United States as defendant. Substitute on proper service."],
   [traceIf allowed "United States as defendant. Substitute on proper service."],
   [traceIf allowed "§7422(a) prerequisite waived"],
   [checkIf (interest7426 x).isSome "§6621 overpayment rate"],
   [day ((interest7426 x).filter (fun _ => kind .levyMoney))],
   [day ((interest7426 x).filter (fun _ => kind .levySale))],
   [day ((interest7426 x).filter (fun _ => kind .value))],
   [ratioIf allowed (extra7426 x) 100],
   [ratioIf allowed x.overlappingAwardCents 100],
   [ratioIf allowed ((x.harm.map (·.courtAllowedCostCents)).getD 0 : Nat) 100],
   [checkIf allowed "§7433(d)"],
   [checkIf allowed "31 USC §1304"],
   [checkIf allowed "§6532(c)"]]

inductive RecoverySuitsQuestion where
  | refundCourtCase (facts : TaxRefundSuit)
  | publicLienSale (facts : LienSale)
  | nondebtorRelief (facts : InjuredOwner)
  deriving Repr, ToJson, FromJson

def recoverySuitsPlan : RecoverySuitsQuestion → Plan TradeEffect
  | .refundCourtCase x => ⟨"US:7422",refundCourtCaseRows x⟩
  | .publicLienSale x => ⟨"US:7425",publicLienSaleRows x⟩
  | .nondebtorRelief x => ⟨"US:7426",nondebtorReliefRows x⟩

abbrev recoverySuitsRule := readPlan recoverySuitsPlan
theorem recoverySuits_cases (k : String) (x : RecoverySuitsQuestion) (v : Judgments TradeEffect) :
    resolve (recoverySuitsRule k) x = some v ↔ permits (recoverySuitsRule k) x v :=
  prescribed_effect _ _ _

def recoverySuitsAnswer (x : RecoverySuitsQuestion) :=
  some (match x with
    | .refundCourtCase q => refundCourtCaseValue q
    | .publicLienSale q => publicLienSaleValue q
    | .nondebtorRelief q => nondebtorReliefValue q)

def recoverySuitsCalcRule (k : String) (x : RecoverySuitsQuestion) : Option (Resolution RecoveryResponse) := do
  let ok : Bool := match x with
    | .refundCourtCase _ => k == "US:7422"
    | .publicLienSale _ => k == "US:7425"
    | .nondebtorRelief _ => k == "US:7426"
  guard ok
  let r ← recoverySuitsAnswer x
  return .onlyWhen true r r

theorem recoverySuitsCalc_exact (k : String) (x : RecoverySuitsQuestion) (r : RecoveryResponse) :
    resolve (recoverySuitsCalcRule k) x = some r ↔ permits (recoverySuitsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
