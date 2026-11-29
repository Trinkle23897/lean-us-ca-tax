import TaxLaw.ForestProceeds
namespace TaxLaw.Utilities
open SourceReading Procedure Merchants Lean
inductive Ruling where
 | taxable | exempt | pending (received : Date)
 deriving DecidableEq,Repr,ToJson,FromJson
structure Electric where
 periodBegins : Date
 purchaseFromUtilityOrUnitedStates : Bool
 utilitySaleHere : Bool
 actuallyConsumedHere : Option Bool
 consumerIsUtility : Bool
 utilityAgreedCollection : Bool
 meteredKwh : Nat
 establishedCorrection : Option Nat
 resaleOrProcessKwh : Nat
 pooledKwhCertifiedDeduction : Nat
 producedDuringQuarter : Nat
 constitutional : Ruling
 paidStateOrRegisteredUtility : Bool
 classificationsAndMeterVerified : Bool
 deriving Repr,ToJson,FromJson
def quantity (x : Electric) := x.establishedCorrection.getD x.meteredKwh
def inState (x : Electric) :=
 x.actuallyConsumedHere.orElse (fun _ => if x.utilitySaleHere && !x.consumerIsUtility then some true else none)
def energyLiability (ruling : Ruling) (base : Nat) : Option Nat :=
 if base==0 then some 0 else
 match ruling with | .pending _ => none | .exempt => some 0 | .taxable => some (3*base)
structure Current where
 possiblyTaxableKwh : Nat
 potentialHundredthsCent : Nat
 dueHundredthsCent : Option Nat
 rulingDue : Option Date
 sellerMustCollect : Bool
 mayCollectUnderAgreement : Bool
 dischargedByPayment : Bool
 deriving Repr,DecidableEq,ToJson
def current (x : Electric) (kwh : Nat) : Current :=
 let due := energyLiability x.constitutional kwh
 let deadline := match x.constitutional with
  | .pending d => some (Stamped.plus 30 d)
  | _ => none
 let outstanding := due.any (fun n => n>0) && !x.paidStateOrRegisteredUtility && x.utilitySaleHere
 ⟨kwh,3*kwh,due,deadline,outstanding && !x.consumerIsUtility,
   outstanding && x.consumerIsUtility && x.utilityAgreedCollection,x.paidStateOrRegisteredUtility⟩
theorem collection_suspended (x : Electric) (d : Date) (n : Nat)
 (h : x.constitutional=.pending d) (k : n>0) :
 (current x n).dueHundredthsCent = none ∧ (current x n).sellerMustCollect=false := by
 simp [current,energyLiability,h,show n≠0 by omega]
theorem residence_rebuttal (x : Electric) (h : x.actuallyConsumedHere=some false) :
 inState x=some false := by simp [inState,h]
def electricity (x : Electric) : Except String Current := do
 let deductions := x.resaleOrProcessKwh+x.pooledKwhCertifiedDeduction
 if !x.periodBegins.valid2025 || !x.classificationsAndMeterVerified ||
    deductions>quantity x || (deductions>0 && !x.consumerIsUtility) ||
    x.pooledKwhCertifiedDeduction>x.producedDuringQuarter then
   throw "Verify utility status, quarterly production, deductibility and non-overlap of resale, process and pooled quantities."
 if let .pending d := x.constitutional then
   if !d.valid then throw "Verify the exemption ruling request."
 let here ← TobaccoLaw.needReview (inState x)
 return current x (if here && x.purchaseFromUtilityOrUnitedStates then quantity x-deductions else 0)
def billed (n : Nat) : Electric :=
 ⟨⟨2025,5,1⟩,true,true,none,false,false,100000,none,0,0,0,
  (if n==0 then .taxable else if n==1 then .pending ⟨2025,6,2⟩ else .exempt),false,true⟩
def corrected : Electric := {billed 0 with establishedCorrection:=some 80000}
def annual (fixed : Option Nat) (november : Nat) :=
 let r := fixed.getD november
 if r≤300 then some r else none
def title_40001 : Article "CA:40001" :=
  ⟨CivicProperty.institution "Energy Resources Surcharge Law."⟩
def charge_40003 : Article "CA:40003" :=
  ⟨CivicProperty.institution "A surcharge here is a tax levied by this State."⟩
def persons_40004 : Article "CA:40004" :=
  ⟨persons_38106.rule⟩
def authority_40005 : Article "CA:40005" :=
  ⟨CivicProperty.institution "Board and department refer to CDTFA."⟩
def territory_40006 : Article "CA:40006" :=
  ⟨onFacts (fun withinExteriorIncludingFederal : Bool => withinExteriorIncludingFederal)⟩
def sale_40007 : Article "CA:40007" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (electricalEnergyConsideration,batteryCharge,byKwh) := q
    electricalEnergyConsideration && (!batteryCharge || byKwh))⟩
def consumption_40008 : Article "CA:40008" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (usedByConsumer,utilityReceiptForResale) := q
    usedByConsumer && !utilityReceiptForResale)⟩
def consumer_40009 : Article "CA:40009" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (utilityProvided,receivedToUse,redistributeToTenants) := q
    utilityProvided && (receivedToUse || redistributeToTenants))⟩
def utility_40010 : Article "CA:40010" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (coveredSaleActivity,solelySelfOrTenantsNotOthers,boardTreatedAsConsumer) := q
    coveredSaleActivity && !(solelySelfOrTenantsNotOthers || boardTreatedAsConsumer))⟩
def annual_40016 : Article "CA:40016" :=
  ⟨onFacts (fun q : Option Nat × Nat =>
    let (adoptedMicroDollarKwh,november) := q
    annual adoptedMicroDollarKwh november)⟩
def current_40018 : Article "CA:40018" :=
  ⟨onFacts electricity⟩
def current_40019 : Article "CA:40019" :=
  ⟨current_40018.rule⟩
def current_40019_1 : Article "CA:40019.1" :=
  ⟨current_40018.rule⟩
def current_40041 : Article "CA:40041" :=
  ⟨current_40018.rule⟩
def current_40041_5 : Article "CA:40041.5" :=
  ⟨current_40018.rule⟩
def current_40043 : Article "CA:40043" :=
  ⟨current_40018.rule⟩
def current_40044 : Article "CA:40044" :=
  ⟨current_40018.rule⟩
def situs_40045 : Article "CA:40045" :=
  ⟨onFacts inState⟩
def meter_40046 : Article "CA:40046" :=
  ⟨onFacts quantity⟩
end TaxLaw.Utilities
