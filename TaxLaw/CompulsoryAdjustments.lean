import TaxLaw.ElectionsAndControl
namespace TaxLaw.PropertyPartnerLaw
open Lean
open FirmPartner (Delivery Adjustment Purchase alternative SpecialAdjustment)

structure Pool where
 soleIssuingBusiness : Bool
 fixedOrSimilarPrincipal : Bool
 primarilyServicedByDiscretePool : Bool
 convertibleIntoCashInFinitePeriod : Bool
 reasonableNoDispositionBelief : Bool
 deriving Repr,FromJson,ToJson

def securitized (x : Pool) :=
 x.soleIssuingBusiness && x.fixedOrSimilarPrincipal && x.primarilyServicedByDiscretePool &&
   x.convertibleIntoCashInFinitePeriod && x.reasonableNoDispositionBelief
theorem limited_pool (x : Pool) (v : Bool) :
 some (securitized x)=some v ↔ (v=true ↔
    x.soleIssuingBusiness ∧ x.fixedOrSimilarPrincipal ∧ x.primarilyServicedByDiscretePool ∧
    x.convertibleIntoCashInFinitePeriod ∧ x.reasonableNoDispositionBelief) := by
 cases v <;> simp [securitized,and_assoc]

def common (x : Delivery) :=
 if FirmPartner.validDelivery x then some (FirmPartner.adjustAfter x) else none
def lower (x : Delivery) :=
 (FirmPartner.release x).liquidationLoss + (if x.completeLiquidation then
    (FirmPartner.release x).basisIgnoringSecuritiesRule-x.insideAfter732d else 0)
def higher (x : Delivery) :=
 (FirmPartner.release x).cashGain + (if x.untaxedLowerTierInterest then 0 else
    x.insideAfter732d-(FirmPartner.release x).basisIgnoringSecuritiesRule)
theorem common_after_distribution (x : Delivery) (v : Adjustment) :
 common x = some v ↔ FirmPartner.validDelivery x ∧
    (v.requiredAbsentElection=true ↔ ¬ x.securitization ∧ lower x>250000) ∧
    ((x.election754 || v.requiredAbsentElection) → v.increasesCommonBasis=higher x ∧ v.reducesCommonBasis=lower x) ∧
    (¬x.election754 ∧ ¬v.requiredAbsentElection → v.increasesCommonBasis=0 ∧ v.reducesCommonBasis=0) := by
 have form : FirmPartner.adjustAfter x =
    (let b:= !x.securitization && lower x>250000
     if x.election754 || b then ⟨b,higher x,lower x⟩ else ⟨false,0,0⟩) := rfl
 rcases v with ⟨b,u,d⟩
 cases g:FirmPartner.validDelivery x
 · simp [common,g]
 cases h:x.election754 <;> simp [common,form,g,h] <;> grind

def supported (x : Purchase) :=
  x.saleExchangeOrDeath && x.shareOfInsideCost≤x.insideAssetCost &&
  !x.investmentElection.any (fun f => f.cashBP > 10000 || f.termMonths == 0 ||
          x.securitizationFund || (alternative f && x.election))
def personal (x : Purchase) :=
 if supported x then some (FirmPartner.special x) else none

def severeLoss (x : Purchase) :=
 ¬ x.securitizationFund ∧ ¬ x.investmentElection.any alternative ∧
 (x.insideAssetCost-x.insideMarketValue>250000 ∨ x.hypotheticalAllocatedLoss>250000)
def frozen (x : Purchase) :=
 if x.investmentElection.any alternative then
     min x.subsequentAssetLoss (x.priorUnrecoveredTransferLoss-x.distributionReduction732) else 0
theorem only_transferee (x : Purchase) (v : SpecialAdjustment) :
 personal x=some v ↔ supported x ∧
  (v.severe=true ↔ severeLoss x) ∧
  (v.required=true ↔ x.election ∨ v.severe) ∧
  v.transfereeOnly=(if v.required then (x.transfereeInterestCost:Int)-x.shareOfInsideCost else 0) ∧
  v.transfereeBasisNotReduced=frozen x ∧
  v.afterSpecialDisallowance+v.transfereeBasisNotReduced=x.subsequentAssetLoss := by
 by_cases h:supported x=true
 · have inScope:x.saleExchangeOrDeath=true := by simp [supported] at h; grind
   have s:FirmPartner.substantial x=true ↔ severeLoss x := by
      simp [FirmPartner.substantial,severeLoss];grind
   have f:frozen x≤x.subsequentAssetLoss:=by unfold frozen;split <;> omega
   have equations:FirmPartner.special x =
       (let req:=x.election || FirmPartner.substantial x
        ⟨FirmPartner.substantial x,req,if req then (x.transfereeInterestCost:Int)-x.shareOfInsideCost else 0,
         frozen x,x.subsequentAssetLoss-frozen x⟩) := by
      simp [FirmPartner.special,inScope,frozen]
   cases v
   simp only [personal,h,true_and,↓reduceIte,Option.some.injEq,equations,SpecialAdjustment.mk.injEq];grind
 · simp [personal,h]

theorem personal_consistent (x : Purchase) : personal x=(FirmPartner.checkStep x).toOption := by
 unfold FirmPartner.checkStep
 split
 · have h:supported x=false:= by simp_all [supported];grind
   rw [personal,h]; rfl
 · have h:supported x=true:= by simp_all [supported]
   rw [personal,h];rfl

end TaxLaw.PropertyPartnerLaw
