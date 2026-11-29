import TaxLaw.TaxableGoods
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
structure Communications where
  accessSubstantiallyAllOrConnectedService : Bool
  excludedService4252 : Bool
  pureLongDistanceOrBundled : Bool
  coinOrExemptPartyOrUse : Bool
  localBillCents : List Nat
def localPhone (q : Communications) := q.accessSubstantiallyAllOrConnectedService && !q.excludedService4252
def taxablePhone (q : Communications) := localPhone q && !q.pureLongDistanceOrBundled && !q.coinOrExemptPartyOrUse
def rateCall : Article "US:4251" := ⟨direct taxablePhone (fun q => (3*q.localBillCents.sum+50)/100)⟩
def phoneAccess : Article "US:4252" := ⟨onFacts localPhone⟩
def phoneExemption : Article "US:4253" := ⟨onFacts Communications.coinOrExemptPartyOrUse⟩
def amountCall : Article "US:4254" := ⟨direct taxablePhone (fun q => q.localBillCents.sum)⟩
structure Aircraft where
  certificatedPounds : Nat
  establishedLine : Bool
  solelySightseeing : Bool
  jetNotRotorOrPropeller : Bool
  groupOwnsOrLeasesInterMemberPayment : Bool
  availableToOutsideHire : Bool
  deriving Repr,ToJson,FromJson
def light (x : Aircraft) :=
  x.certificatedPounds≤6000 && !x.jetNotRotorOrPropeller && (!x.establishedLine || x.solelySightseeing)
def affiliate (x : Aircraft) := x.groupOwnsOrLeasesInterMemberPayment && !x.availableToOutsideHire
def lightExempt : Article "US:4281" := ⟨onFacts light⟩
def businessFlight : Article "US:4282" := ⟨onFacts affiliate⟩
structure Transit where
  plane : Aircraft
  dollarsTaxablePassengerFare : Nat
  dollarsTaxableFreight : Nat
  passengerDomesticSegments : Nat
  ruralOfThose : Nat
  taxableFullInternationalFacilityUses : Nat
  reducedAlaskaHawaiiDepartures : Nat
  taxableBasesAndCounts2025NoOtherExceptionsEstablished : Bool
  deriving Repr,ToJson,FromJson
structure Ticket where
  exceptLight : Bool
  exceptGroup : Bool
  priceRelatedCents : Nat
  segmentsCents : Nat
  facilitiesCents : Nat
  freightCents : Nat
  totalCents : Nat
  deriving Repr,DecidableEq,ToJson
def passage (x : Transit) : Ticket :=
  let l := light x.plane
  let g := affiliate x.plane
  if l || g then ⟨l,g,0,0,0,0,0⟩ else
  let pct := (15*x.dollarsTaxablePassengerFare+1)/2
  let seg := 520*(x.passengerDomesticSegments-x.ruralOfThose)
  let intl := 2290*x.taxableFullInternationalFacilityUses+1140*x.reducedAlaskaHawaiiDepartures
  let prop := (25*x.dollarsTaxableFreight+2)/4
  ⟨false,false,pct,seg,intl,prop,pct+seg+intl+prop⟩
theorem rural_keeps_fare_tax (x : Transit) (n : Nat) :
   (passage {x with ruralOfThose:=n}).priceRelatedCents = (passage x).priceRelatedCents := by
  simp only [passage]; split <;> rfl
def passengerTax : Article "US:4261" :=
  ⟨direct Transit.taxableBasesAndCounts2025NoOtherExceptionsEstablished passage⟩
def taxableJourney : Article "US:4262" :=
  ⟨onFacts (fun x : Bool × Bool × Bool × Bool =>
     let (bothUSOr225Zone,otherDomesticPortion,uninterruptedInternationalException,excludedB) := x
     (bothUSOr225Zone || (otherDomesticPortion && !uninterruptedInternationalException)) && !excludedB)⟩
def overseasPrepayment : Article "US:4263" :=
  ⟨direct (fun paidOutsideCoveredOrder : Bool => paidOutsideCoveredOrder)
    (fun _ => "Initial transportation provider collects.")⟩
def cargoTax : Article "US:4271" :=
  ⟨direct Transit.taxableBasesAndCounts2025NoOtherExceptionsEstablished (fun q => (passage q).freightCents)⟩
def freight : Article "US:4272" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (bothUS,exception4262b,continuousExportCompleted,establishedLineExcessBaggage) := q
    bothUS && !exception4262b && !continuousExportCompleted && !establishedLineExcessBaggage)⟩
def chargedToPayor : Article "US:4291" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
     (fun (_collectsTaxablePayment,_4263a) => "Recipient collects tax from payor.")⟩
def federalExemption : Article "US:4293" :=
  ⟨direct (fun q : Nat × Bool × Bool × Bool =>
    q.2.1 && ![4064,4121].contains q.1 && q.2.2.1 && q.2.2.2)
    (fun (_section,_listedCharge,_exclusiveUSUse,_officialFinding) => "Secretary may authorize exemption.")⟩
def flightCharge (x : Transit) : Except String Ticket :=
  if !x.taxableBasesAndCounts2025NoOtherExceptionsEstablished || x.plane.certificatedPounds==0 ||
    x.ruralOfThose>x.passengerDomesticSegments then .error "Use verified 2025 bases, rural airport and route classifications."
  else .ok (passage x)
def domestic (line : Bool) (n : Nat) : Transit :=
  ⟨⟨6000,line,false,false,false,false⟩,300,0,2,n,0,0,true⟩
end TaxLaw.SpecialExcise
