import TaxLaw.InterstateFuels
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
inductive Reason where
 | none
 | registeredBulkEntryOrRemoval (toTerminalOrRefinery allLicensed : Bool)
 | byRail (approvedEndpoints sameLicensed noDisqualifyingConnection : Bool)
 | exportSale (required shipped authorizedMeans : Bool)
 | consular (stateCard registeredWithState noPrivateGain treaty reciprocal : Bool)
 | armedForcesShipsAircraftOrOutside
 | federalSupplierSale
 | toTrainOperator (supplier railOrOffHighway holdsProperCertificate : Bool)
 | dyedTransaction (registrant removalFromTerminal approved dyedMarked : Bool)
 | blendToIndustry (fromPipelineOrVessel licensedRecipient : Bool)
 | entryOrRemovalOfBlendstock (licensed approvedRecipientSite sold notUsedToFinish validCredibleCertificate : Bool)
 | resaleBlendstock (priorEightOrNine validCredibleCertificate : Bool)
def eligible (diesel : Bool) : Reason → Bool
 | .none => false
 | .registeredBulkEntryOrRemoval destination licensed => destination && licensed
 | .byRail ends common isolated => ends && common && isolated
 | .exportSale contract shipped method => contract && shipped && method
 | .consular card registered noGain treaty reciprocal =>
   card && registered && noGain && (treaty || reciprocal)
 | .armedForcesShipsAircraftOrOutside => !diesel
 | .federalSupplierSale => diesel
 | .toTrainOperator supplier exemptUse cert => supplier && exemptUse && cert
 | .dyedTransaction licensed atTerminal approved meets => diesel && licensed && (!atTerminal || approved) && meets
 | .blendToIndustry removed licensed => !diesel && removed && licensed
 | .entryOrRemovalOfBlendstock licensed approved sold notUsed cert =>
    !diesel && licensed && (approved || (if sold then cert else notUsed))
 | .resaleBlendstock first cert => !diesel && first && cert
def ordinaryGallons (diesel : Bool) (n : Nat) (how : Movement) (grounds : List Reason) :=
 if grounds.any (eligible diesel) then 0 else (quantity n how).2
theorem no_exempted_gallons (diesel : Bool) (n : Nat) (how : Movement) (rs : List Reason)
 (q : Reason) (h : q ∈ rs) (e : eligible diesel q) : ordinaryGallons diesel n how rs = 0 := by
 have t : rs.any (eligible diesel) := List.any_eq_true.mpr ⟨q,h,e⟩
 simp [ordinaryGallons,t]
inductive EndUse where
 | farm | bus | offRoad | governmentOwnedOperated | us | other
 deriving DecidableEq
def exemptDelivery (u : EndUse) := u != .other
def dieselDelivery (u : EndUse) (g r : Nat) :=
 (if exemptDelivery u then 0 else r*g,if u = .governmentOwnedOperated then r*g else if u = .bus then 10*g else 0)
theorem government_owes_separately (g r : Nat) :
 dieselDelivery .governmentOwnedOperated g r = (0,r*g) := by simp [dieselDelivery,exemptDelivery]
def trainReport (d : Date) (other : Option Date) (accurateProper : Bool) :=
 (other.getD (quarterDue d),!accurateProper)
def motorException_7401 : Article "CA:7401" :=
  ⟨onFacts (fun q : Nat × Movement × List Reason =>
    let (n,how,grounds) := q
    ordinaryGallons false n how grounds)⟩
def dieselException_60100 : Article "CA:60100" :=
  ⟨onFacts (fun q : Nat × Movement × List Reason × EndUse =>
    let (n,how,grounds,tank) := q
    (ordinaryGallons true n how grounds,exemptDelivery tank))⟩
def blendCard_7402 : Article "CA:7402" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Option Date × Date =>
    let (authorizedSworn,unchanged,noProduction,issued,replaced,today) := q
    authorizedSworn && unchanged && noProduction && issued.stamp ≤ today.stamp && today.stamp < (ExciseReimbursement.expiration issued replaced).stamp)⟩
def trainCard_7403 : Article "CA:7403" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (authorizedSworn,unchanged,prescribedUseAndForm) := q
    authorizedSworn && unchanged && prescribedUseAndForm)⟩
def trainVendor_60106 : Article "CA:60106" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (purchaserExecuted,prescribedForm,supplierRetained) := q
    purchaserExecuted && prescribedForm && supplierRetained)⟩
def permit_7403_1 : Article "CA:7403.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (operator,permitInAdvance) := q
    operator && permitInAdvance)⟩
def permit_60106_1 : Article "CA:60106.1" :=
  ⟨permit_7403_1.rule⟩
def disclose_7403_2 : Article "CA:7403.2" :=
  ⟨onFacts (fun q : Date × Option Date × Bool =>
    let (day,other,accurateProper) := q
    trainReport day other accurateProper)⟩
def disclose_60107 : Article "CA:60107" :=
  ⟨disclose_7403_2.rule⟩
def divert_7404 : Article "CA:7404" :=
  ⟨ExciseReimbursement.misuse_60503_1.rule⟩
def divert_60106_2 : Article "CA:60106.2" :=
  ⟨divert_7404.rule⟩
def untrue_7405 : Article "CA:7405" :=
  ⟨ExciseReimbursement.falseCard_60503_2.rule⟩
def untrue_60106_3 : Article "CA:60106.3" :=
  ⟨untrue_7405.rule⟩
def government_60108 : Article "CA:60108" :=
  ⟨onFacts (fun q : Nat × Date =>
    let (exemptGallons,day) := q
    (rate true false day).map (fun r => (dieselDelivery .governmentOwnedOperated exemptGallons r).2))⟩
end TaxLaw.FuelSale
