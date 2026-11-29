import TaxLaw.DistributionStatus
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
def installationActive (day : Date) (amended : Option Date) :=
 !(amended.any (fun d => (following (California.Statute.plusDays 60 d) 1).stamp≤day.stamp))
inductive Relief where
 | none
 | militaryFacilityOrVA (congressionalChange : Option Date)
 | federalControl (chapter52Untaxed internalBondOrCustoms : Bool)
 | manufacturer (licensedDistributorBuyer : Bool)
 | lawEnforcement (boardAuthorized criminalInvestigation : Bool)
 | passengerService (distributorSaleToQualifyingCarrierOrAgent : Bool)
 | originalImporter (foreignMade licensedDistributorBuyer : Bool)
 | veteransCare (federalFreeDirectBond gratuitousCareIssue : Bool)
 | personal (individualBroughtHereOwnUse orOneAcquisition30102 : Bool)
 deriving Repr,ToJson,FromJson,DecidableEq
def sectionClaimed : Relief → String
 | .none => ""
 | .militaryFacilityOrVA _ => "30102" | .federalControl .. => "30102.5"
 | .manufacturer _ => "30103" | .lawEnforcement .. => "30103.5"
 | .passengerService _ => "30104" | .originalImporter .. => "30105"
 | .veteransCare .. => "30105.5" | .personal .. => "30106"
def excepted (day : Date) (event : Event) (sticks : Nat) : Relief → Bool
 | .none => false
 | .militaryFacilityOrVA change => event==.sale && installationActive day change
 | .federalControl n c => n && c
 | .manufacturer b | .passengerService b => b && event==.sale
 | .lawEnforcement auth crime => auth && crime
 | .originalImporter foreign licensed => foreign && licensed && event==.sale
 | .veteransCare free gift => free && gift
 | .personal own federal => event==.ownershipUse && sticks>0 && sticks≤400 && (own || federal)
theorem personal_limit (d : Date) (e : Event) (qty : Nat) (own fed : Bool) :
 excepted d e qty (.personal own fed) = true ↔
 e=.ownershipUse ∧ 0<qty ∧ qty≤400 ∧ (own=true ∨ fed=true) := by
 simp [excepted,and_assoc]
structure Transaction where
 day : Date
 item : TobaccoLaw.Item
 bulkMilliPounds : Nat
 federalTaxableEvent : Bool
 beforeDiscountWholesaleCents : Nat
 here : Bool
 aroseBefore : Bool
 returnWithClaim : Bool
 event : Event
 route : Relief
 factsAllExemptionsAndTotalLotVerified : Bool
 deriving Repr,ToJson,FromJson
def sticks (x : Transaction) := TobaccoLaw.stateStickCount x.item
def eventHits (x : Transaction) :=
 distributes x.here (untaxed (sticks x>0) x.aroseBefore x.returnWithClaim) x.event
def excused (x : Transaction) := excepted x.day x.event (sticks x) x.route
def lot (x : Transaction) : TobaccoLaw.Lot :=
 ⟨x.item,x.bulkMilliPounds,x.day,x.federalTaxableEvent,eventHits x && !excused x,x.beforeDiscountWholesaleCents⟩
structure Effects where
 distribution : Bool
 claimAllowedUnder : Option String
 userTax : Bool
 carrierPaysOnCASales : Bool
 charges : TobaccoLaw.Charges
 deriving Repr,ToJson,DecidableEq
def taxes (x : Transaction) : Except String Effects := do
 if !x.factsAllExemptionsAndTotalLotVerified || !(sticks x>0 || TobaccoLaw.other x.item) ||
   (x.returnWithClaim && (!x.aroseBefore || sticks x>0)) then
   throw "Verify the uniform product lot, cost before discounts, prior distribution, refund claim and statutory facts."
 let a ← TobaccoLaw.needReview (TobaccoLaw.assess (lot x))
 let exemption := eventHits x && excused x
 return ⟨eventHits x, if exemption then some (sectionClaimed x.route) else none,
     (lot x).caTaxableDistribution && x.event==.ownershipUse,
     exemption && sectionClaimed x.route=="30104",a⟩
def individual (count : Nat) : Transaction :=
 ⟨⟨2025,7,2⟩,.roll ⟨.noTobacco,true,2500,400,50⟩ count,0,true,10000,true,false,false,
   .ownershipUse,.personal true false,true⟩
def redistribute (recovery : Bool) : Transaction :=
 {individual 10 with
  item:=(TobaccoLaw.JulyLot 3001 true).item, event:=.sale,route:=.none,
  aroseBefore:=true,returnWithClaim:=recovery,federalTaxableEvent:=false}
theorem state_only (q : Transaction) (r : Relief) :
 (lot {q with route:=r}).federalTaxableEvent = (lot q).federalTaxableEvent := rfl
def underSection (s : String) :=
 direct (fun q : Transaction => sectionClaimed q.route==s) taxes
def relief_30102 : Article "CA:30102" :=
  ⟨underSection "30102"⟩
def relief_30102_5 : Article "CA:30102.5" :=
  ⟨underSection "30102.5"⟩
def relief_30103 : Article "CA:30103" :=
  ⟨underSection "30103"⟩
def relief_30103_5 : Article "CA:30103.5" :=
  ⟨underSection "30103.5"⟩
def relief_30104 : Article "CA:30104" :=
  ⟨underSection "30104"⟩
def relief_30105 : Article "CA:30105" :=
  ⟨underSection "30105"⟩
def relief_30105_5 : Article "CA:30105.5" :=
  ⟨underSection "30105.5"⟩
def relief_30106 : Article "CA:30106" :=
  ⟨underSection "30106"⟩
def consumer_30107 : Article "CA:30107" :=
  ⟨onFacts (fun q : Event × Nat =>
    let (event,due) := q
    if event==Event.ownershipUse then due else 0)⟩
def collect_30108 : Article "CA:30108" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date × Date × Nat =>
    let (engagedCaBusiness,exemptDistributionSaleOrderOrGift,licensedBuyer,veteransExemption,date,liableFrom,tax) := q
    if engagedCaBusiness && exemptDistributionSaleOrderOrGift && !(licensedBuyer || veteransExemption) then some (later date (some liableFrom),tax,true) else none)⟩
end TaxLaw.Stamped
