import TaxLaw.SpecialReceipts
namespace TaxLaw.Shops
open Lean SourceReading California.Sales
inductive FactoryKind where
  | concealedOffsiteApproved | moduleOrSection | habitableCore
  | panel (completePackage : Bool)
  | cut (lumberOnlyFractionBP : Nat)
  | porchOrAwning (originalPackage : Bool)
  | mobilehome
  deriving Repr, ToJson, FromJson
def industrialDwelling : FactoryKind → Bool
  | .concealedOffsiteApproved | .moduleOrSection | .habitableCore => true
  | .panel p | .porchOrAwning p => p
  | .cut b => decide (b ≤ 5000)
  | .mobilehome => false
def reduced (price percent : Nat) := (percent*price+50)/100
structure BasePair where
  originalCents : Nat
  changeCents : Nat
  noSeparateRetailReimbursement : Bool
  deriving Repr, DecidableEq, ToJson
inductive Build where
  | school (approvedStructuralSafetyDistrictSiteAndSubstantialOffsite : Bool)
  | dwelling (kind : FactoryKind) (certifiedThenOtherUse : Bool)
  | newHome (foundation18551 : Bool) (residentialInstallationPropertyTaxedCertified : Bool)
      (dealerOrComparableManufacturerPrice : Nat) (laterNonexemptMisuse : Bool)
  | used (initialQualificationUnder18551Else18613 : Option Bool)
       (eligibleBrokerOrDealerNotOwnOrHCD : Bool) (recognizedOrAgeSizeHighest : Option Nat)
  deriving Repr, ToJson, FromJson
def buildMeasure (contractCents : Nat) : Build → Option BasePair
  | .school true => some ⟨reduced contractCents 40,0,false⟩
  | .dwelling kind misuse =>
      if industrialDwelling kind then
        let amount := reduced contractCents 40
        some ⟨amount, if misuse then contractCents-amount else 0,false⟩
      else none
  | .newHome _ true cost misuse =>
      let amount := reduced cost 75
      if misuse && amount > contractCents then none
      else some ⟨amount, if misuse then contractCents-amount else 0,true⟩
  | .used (some _) _ _ => some ⟨0,0,false⟩
  | .used none true (some guide) => some ⟨min contractCents guide,0,false⟩
  | _ => none

def school : Article "CA:6012.6" :=
  ⟨direct (fun v : Bool × Nat => v.1)
    (fun v => (buildMeasure v.2 (.school true),"retailer's §7205 place of business including installed"))⟩
def modules : Article "CA:6012.7" :=
  ⟨direct (fun x : FactoryKind × Nat × Bool => industrialDwelling x.1)
     (fun (mode,n,certifiedThenMisused) => buildMeasure n (.dwelling mode certifiedThenMisused))⟩
def qualifiesHome (foundation : Bool) : Build → Bool
  | .newHome k q _ _ => k == foundation && q
  | .used q _ _ => q == some foundation
  | _ => false
def residential (foundation : Bool) := direct (fun q : Nat × Build => qualifiesHome foundation q.2)
   (fun q => buildMeasure q.1 q.2)
def foundation : Article "CA:6012.8" := ⟨residential true⟩
def firstOccupant : Article "CA:6012.9" := ⟨residential false⟩
def guided : Article "CA:6012.2" :=
  ⟨direct (fun x : Nat × Nat × Nat => x.2.1 ≤ x.1)
     (fun (total,separateEscrow,guideValue) => min (total-separateEscrow) guideValue)⟩
theorem mobile_recapture (price cost : Nat) (k : Bool) (b : BasePair)
    (known : buildMeasure price (.newHome k true cost true) = some b) :
    b.originalCents + b.changeCents = price ∧ b.noSeparateRetailReimbursement = true := by
  simp only [buildMeasure] at known; grind

structure Manufacturing where
  category : Build
  on : Date
  confirmedJurisdictionForBoth : Location
  totalConsumerContractBeforeEscrowCents : Nat
  otherTestsCertificateCorrectUseAndSiteSingleRateEstablished : Bool
  deriving Repr, FromJson, ToJson
structure BuildingTax where
  measure : BasePair
  atSaleCents : Nat
  purchaserMisuseCents : Nat
  deriving DecidableEq, Repr, ToJson
def buildingTax (v : Manufacturing) : Except String BuildingTax := do
  if !v.otherTestsCertificateCorrectUseAndSiteSingleRateEstablished then
    throw "Classify statutory housing, taxable price to retailer/consumer and location including later use."
  let some b := buildMeasure v.totalConsumerContractBeforeEscrowCents v.category |
    throw "Not within identified partial exemption or guide method. Review the ordinary and construction-contract rules."
  let some r := locationRate v.on v.confirmedJurisdictionForBoth | throw "Resolve situs and rate."
  return ⟨b,gross b.originalCents 0 r,gross b.changeCents 0 r⟩
def homeType (k : Build) : Manufacturing :=
  ⟨k,⟨2025,6,1⟩,.verifiedCity "Los Angeles" "Los Angeles",20000000,true⟩
def mobile (changed : Bool) := homeType (.newHome true true 16000000 changed)
def rehome (initial : Bool) := homeType (.used (if initial then some true else none) true (some 18000000))
end TaxLaw.Shops
