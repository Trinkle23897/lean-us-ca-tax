import TaxLaw.ServiceLines
namespace TaxLaw.Telephone
open SourceReading Procedure Merchants Lean
def utilityBP (statutoryBP : Nat) :=
 if statutoryBP<150 then 0 else if statutoryBP≥900 then 900
 else min 750 (150+100*((statutoryBP-150)/100))
def emergencyBP (perLineCents : Nat) :=
 if perLineCents<100 then 0 else 10*((perLineCents+2)/5)
theorem tier_bounds (r : Nat) :
 utilityBP r ≤ 900 ∧ utilityBP r ≤ r := by unfold utilityBP; split <;> grind
structure Sites where
 inPersonCalifornia : Option String
 shippingOrPickupCalifornia : Option String
 knownCaliforniaAddress : Option String
 providedCaliforniaAddress : Option String
 anyAddressAvailable : Bool
 numberCaliforniaLocation : Option String
 deriving Repr,ToJson,FromJson
def location (q : Sites) :=
 q.inPersonCalifornia.orElse fun _ => q.shippingOrPickupCalifornia.orElse fun _ =>
 q.knownCaliforniaAddress.orElse fun _ => q.providedCaliforniaAddress.orElse fun _ =>
 if q.anyAddressAvailable then none else q.numberCaliforniaLocation
theorem in_person_first (q : Sites) (s : String) (h : q.inPersonCalifornia=some s) :
 location q = some s := by simp [location,h]
inductive Combined where
 | prepaidOrBundle (separableNoncoveredFromBooksCents : Nat)
 | phone (denominatedMinutes denominatedCents : Option Nat) (deductibleDisclosedPhoneCents : Nat)
 deriving Repr,ToJson,FromJson
def base (total : Nat) : Combined → Option Nat
 | .prepaidOrBundle other => if other>total then none else some (total-other)
 | .phone minutes price exclude =>
    if exclude>total then none
    else if minutes.any (· ≤10) || price.any (· ≤500) then some 0 else some (total-exclude)
def deMinimis (directSeller : Bool) (allSitesCents : List Nat) :=
 !directSeller && allSitesCents.sum<1500000
structure Prepaid where
 purchased : Date
 retailNotResale : Bool
 sites : Sites
 cdtfaLocalAggregateBP : Nat
 localRateForStatutorySiteAndExemptionsConfirmed : Bool
 subjectConsumerNoConstitutionalBar : Bool
 localChargeApplies : Bool
 lifelineCertified : Bool
 sellerLifelineAuthorized : Bool
 priceCents : Nat
 pricing : Combined
 directSeller : Bool
 lastYearLocalSubjectSalesCents : List Nat
 voluntaryCollect : Bool
 eligibleOtherStateSurchargePaidCents : Nat
 eligibleOtherLocalPaidCents : Nat
 deriving Repr,ToJson,FromJson
def applicable (x : Prepaid) := (location x.sites).isSome && x.retailNotResale
def statePrice (x : Prepaid) :=
 if applicable x && x.subjectConsumerNoConstitutionalBar &&
    !(x.lifelineCertified && x.sellerLifelineAuthorized)
 then 49-x.eligibleOtherStateSurchargePaidCents else 0
theorem size_irrelevant_to_state (q : Prepaid) (n : List Nat) :
 statePrice {q with lastYearLocalSubjectSalesCents:=n} = statePrice q := rfl
structure Ticket where
 cityOrTaxArea : Option String
 stateCents : Nat
 shares911and988FortyNinthCents : Nat × Nat
 eligibleBaseCents : Nat
 netLocalCents : Nat
 mustCollectLocal : Bool
 collectingLocalCents : Nat
 localRetentionCapHundredthCent : Nat
 deriving Repr,DecidableEq,ToJson
def checkout (x : Prepaid) : Except String Ticket := do
 if !x.purchased.valid2025 || !x.localRateForStatutorySiteAndExemptionsConfirmed ||
     (location x.sites==some "") || x.cdtfaLocalAggregateBP>10000 then
   throw "Verify seller, address precedence, federal and local exemptions, local postings, credits and year."
 let n ← TobaccoLaw.needReview (base x.priceCents x.pricing)
 let loc := if applicable x && x.localChargeApplies then n else 0
 let due := (loc*x.cdtfaLocalAggregateBP+5000)/10000 - x.eligibleOtherLocalPaidCents
 let must := due>0 && !deMinimis x.directSeller x.lastYearLocalSubjectSalesCents
 let cash := if must || x.voluntaryCollect then due else 0
 let state := statePrice x
 return ⟨location x.sites,state,amounts state,loc,due,must,cash,if x.directSeller then 0 else 2*cash⟩
def recharge (prior : Nat) : Prepaid :=
 ⟨⟨2025,5,7⟩,true,⟨some "A",none,none,none,true,none⟩,750,true,true,true,false,false,
  10000,.prepaidOrBundle 0,false,[1000000,prior],false,0,0⟩
def device (minutes : Nat) : Prepaid :=
 {recharge 500000 with pricing:=.phone (some minutes) none 0}
def crossCredit : Prepaid :=
 {recharge 500000 with eligibleOtherStateSurchargePaidCents:=24,eligibleOtherLocalPaidCents:=100}
def prepaid_41028 : Article "CA:41028" :=
  ⟨onFacts checkout⟩
def designation_42100 : Article "CA:42100" :=
  ⟨CivicProperty.institution "Local Prepaid Mobile Telephony Services Collection Act."⟩
def directSeller_42101 : Article "CA:42101" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (providerOrSupplier,saleDirectToPrepaidConsumer,regularResale) := q
    providerOrSupplier && saleDirectToPrepaidConsumer && !regularResale)⟩
def localCharge_42101_5 : Article "CA:42101.5" :=
  ⟨onFacts checkout⟩
def localCharge_42101_6 : Article "CA:42101.6" :=
  ⟨onFacts checkout⟩
def threshold_42101_7 : Article "CA:42101.7" :=
  ⟨onFacts (fun q : Bool × List Nat =>
    let (directStore,priorBySite) := q
    deMinimis directStore priorBySite)⟩
def site_42101_8 : Article "CA:42101.8" :=
  ⟨onFacts location⟩
def price_42101_9 : Article "CA:42101.9" :=
  ⟨onFacts (fun q : Nat × Combined =>
    let (price,what) := q
    base price what)⟩
def substitute_42102 : Article "CA:42102" :=
  ⟨onFacts utilityBP⟩
def extra_42102_5 : Article "CA:42102.5" :=
  ⟨onFacts (fun q : Option Nat × Nat =>
    let (specifiedBp,dollarAmountCents) := q
    specifiedBp.getD (emergencyBP dollarAmountCents))⟩
end TaxLaw.Telephone
