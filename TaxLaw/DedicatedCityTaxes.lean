import TaxLaw.DistrictOrdinance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CityProgram where
  | heffernanDistrict | avalonHospitalAndClinic
  | ownRoadRepairsOrBuilding | ownRoadMaintenance
  | publicSafety | fire | lawEnforcement | safetyWithinGov30052
  | policeFireFacilitiesFurnitureEquipment | definedPoliceService
  | generalRevenue | asOrdinancePrescribes | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive CityTax where
  | calexico | avalon | roads | visalia | clearlake | clovis | fortBragg | woodland
  | truckee | placerville | westSacramento | sebastopol | davis
  deriving DecidableEq, Repr, ToJson, FromJson
def programCities : CityTax → List String
  | .calexico => ["Calexico"] | .avalon => ["Avalon"]
  | .roads => ["Clearlake","Fort Bragg","Point Arena","Ukiah","Willits"]
  | .visalia => ["Visalia"] | .clearlake => ["Clearlake"] | .clovis => ["Clovis"]
  | .fortBragg => ["Fort Bragg"] | .woodland => ["Woodland"] | .truckee => ["Truckee"]
  | .placerville => ["Placerville"] | .westSacramento => ["West Sacramento"]
  | .sebastopol => ["Sebastopol"] | .davis => ["Davis"]
def fitsMunicipalArea (p : CityTax) : DistrictArea → Bool
  | .city name _ => (programCities p).contains name
  | _ => false
def cityRate (p : CityTax) (ppm : Nat) : Bool :=
  match p with
  | .calexico | .avalon | .truckee => ppm == 5000
  | .roads => ppm > 0 && ppm % 2500 == 0 && ppm ≤ 10000
  | .visalia => ppm == 2500
  | .clovis => ppm > 0 && ppm ≤ 3000
  | .placerville => ppm == 1250 || ppm == 2500
  | .sebastopol => ppm == 1250
  | _ => ppm == 2500 || ppm == 5000
def authorizedProgram (p : CityTax) (item : CityProgram) : Bool :=
  match p with
  | .calexico => item == .heffernanDistrict
  | .avalon => item == .avalonHospitalAndClinic
  | .roads => item == .ownRoadMaintenance || item == .ownRoadRepairsOrBuilding
  | .fortBragg | .truckee => item == .ownRoadRepairsOrBuilding
  | .visalia => [.publicSafety,.fire,.lawEnforcement,.safetyWithinGov30052].contains item
  | .clearlake => item == .safetyWithinGov30052
  | .clovis => item == .policeFireFacilitiesFurnitureEquipment
  | .placerville => item == .definedPoliceService
  | .sebastopol => item == .generalRevenue
  | .woodland => true
  | .davis | .westSacramento => item == .asOrdinancePrescribes
def programInstruction : CityTax → String
  | .calexico => "Net proceeds exclusively for Heffernan Memorial Hospital District."
  | .avalon => "Net proceeds exclusively for Avalon Municipal Hospital and Clinic."
  | .roads => "Limit net expenditures to maintenance, repair, replacement, construction or reconstruction of the city's road system."
  | .fortBragg | .truckee => "Net proceeds solely for street and road repair, replacement, construction or reconstruction."
  | .visalia => "Spend net proceeds exclusively for public safety, fire and law enforcement."
  | .clearlake => "Spend only for public safety services under Government Code §30052."
  | .clovis => "Spend only for police and fire facilities, furnishings and equipment."
  | .placerville => "Define police services in the ordinance or resolution and use all net proceeds only for them. Preserve outside police funding at the 1997–98 level."
  | .sebastopol => "Expend for general revenue purposes."
  | .woodland => "Follow Part 1.6."
  | .davis | .westSacramento => "Apply the spending terms and voter threshold determined by the ordinance."
structure GuardinoReview where
  currentlyImposed : Bool
  approvalCompliedWithGuardinoAnd53720 : Bool
  returnedToVotersForContinuationOrRescission : Bool
  deriving Repr, ToJson, FromJson
structure CityProposal where
  ordinance : TaxOrdinance
  resolutionInstead : Bool
  compliesWithGov53722 : Bool
  otherTaxesAtSubmission : List GuardinoReview
  prescribesSpending : Bool
  prescribesTwoThirds : Bool
  definesPoliceServices : Bool
  specialClovisIncrementAllowed : Bool
  asOf : Date
  netAvailable : Nat
  requestedSpending : List (CityProgram × Nat)
  outsidePoliceFunding1997_98 : Nat
  outsidePoliceFundingNow : Nat
  deriving Repr, ToJson, FromJson
def guardinoSatisfied (q : CityProposal) :=
  q.otherTaxesAtSubmission.all (fun t =>
     !t.currentlyImposed || t.approvalCompliedWithGuardinoAnd53720 || t.returnedToVotersForContinuationOrRescission)
def municipalCouncil (p : CityTax) (q : CityProposal) :=
  let needsOrdinance := [.roads,.visalia,.westSacramento,.davis].contains p
  let supermajority := [.woodland,.westSacramento,.sebastopol,.davis].contains p
  (!needsOrdinance || !q.resolutionInstead) &&
    districtBodyApproval q.ordinance (if supermajority then .twoThirds else .majority)
def municipalElectors (p : CityTax) (q : CityProposal) :=
  let o := q.ordinance
  let ordinanceSetsVote := [.westSacramento,.davis].contains p
  let supermajority := if ordinanceSetsVote then q.prescribesTwoThirds else ![.woodland,.sebastopol].contains p
  let purpose := if p == .sebastopol then !o.specificPurposes
    else if ordinanceSetsVote || p == .woodland then true else o.specificPurposes
  purpose && (!ordinanceSetsVote || q.prescribesSpending) && governmentBallot o &&
    districtBallot o (if supermajority then .twoThirds else .majority)
def municipalForm (p : CityTax) (q : CityProposal) :=
  let o := q.ordinance
  let increment := standardDistrictRate o.ratePPM || (p == .clovis && q.specialClovisIncrementAllowed)
  increment && cityRate p o.ratePPM && o.ratePPM == o.useRatePPM && !o.contraryToPart16 && withinDistrictLimit o
def municipalGrant (p : CityTax) (q : CityProposal) :=
  let o := q.ordinance
  fitsMunicipalArea p o.district && municipalCouncil p q && municipalElectors p q && municipalForm p q &&
    (p != .avalon || guardinoSatisfied q) &&
    (![.calexico,.avalon].contains p || q.compliesWithGov53722) &&
    (p != .placerville || q.definesPoliceServices) &&
    (p != .fortBragg || o.election.year < 2002) &&
    q.asOf.valid && o.election.stamp ≤ q.asOf.stamp
def municipalCollection (p : CityTax) (q : CityProposal) :=
  municipalGrant p q && (districtOperational q.ordinance).any (fun d => d.stamp ≤ q.asOf.stamp) &&
    (p != .fortBragg || q.asOf.year < 2002)
def allowableNetSpend (p : CityTax) (q : CityProposal) : Option Nat := do
  guard (municipalGrant p q && q.requestedSpending.all (fun v => v.2 == 0 || authorizedProgram p v.1))
  let started ← districtOperational q.ordinance
  guard (started.stamp ≤ q.asOf.stamp && (p != .fortBragg || started.year < 2002))
  guard (p != .placerville || q.outsidePoliceFunding1997_98 ≤ q.outsidePoliceFundingNow)
  let amount := (q.requestedSpending.map Prod.snd).sum
  guard (amount ≤ q.netAvailable)
  return amount
def municipalRows (src : String) (p : CityTax) (q : CityProposal) : Plan Effect :=
  let o := q.ordinance
  let isCity := fitsMunicipalArea p o.district
  let adopted := municipalGrant p q
  let active := municipalCollection p q
  let amount := allowableNetSpend p q
  let grant := [clause adopted False (Effect.instruction "The city or town met the legislative and electorate requirements to adopt this tax."),
     clause active False (.rate o.ratePPM 1000000),
     clause (isCity && p == .clovis && cityRate p o.ratePPM && !standardDistrictRate o.ratePPM &&
        !q.specialClovisIncrementAllowed) False (.review "Verify an exception to the Part 1.6 rate increment for the proposed levy up to 0.3%.")]
  let council := directRow (isCity && municipalCouncil p q) "Majority of all council members approved the ordinance."
  let vote := directRow (isCity && municipalElectors p q) "Two-thirds of qualified city voters voting on the ordinance approved."
  let form := directRow (isCity && municipalForm p q) "Apply Part 1.6."
  let spend := [clause adopted False (Effect.instruction (programInstruction p)),
     clause amount.isSome False (.cents (amount.getD 0)),
     clause (adopted && amount.isNone) False (.review "Verify availability, use restrictions and any funding baseline before spending.")]
  let h := directRow adopted "Treat as a special tax under Government Code Article 3.7 commencing at §53720."
  let rows := if src == "7286.21" || src == "7286.26" then [spend]
    else match p with
    | .calexico => [grant,h]
    | .avalon => [grant,h,directRow (isCity && !guardinoSatisfied q)
        "Before submitting a new tax, put every current tax lacking the required Guardino approval to voters for retention or rescission."]
    | .roads => [grant,council,vote,form,spend,directRow isCity "One of the five qualified cities. This authority is additional to Part 1.5 and other local taxes."]
    | .visalia => [grant,council,vote,spend]
    | .fortBragg => [grant,form,spend,directRow (isCity && q.asOf.valid && q.asOf.year ≥ 2002)
        "The levy ceased and this section expired January 1, 2002. Remaining net revenues retain their restrictions until exhausted."]
    | .woodland => [grant,form]
    | .davis | .westSacramento => [grant ++ spend,form]
    | _ => [grant,form,spend]
  ⟨src,rows⟩
def municipalExample (p : CityTax) (county : String) (program : CityProgram) (ppm : Nat) : CityProposal :=
  let area := DistrictArea.city ((programCities p).headD "") county
  let base := districtMeasure area (![.woodland,.sebastopol,.westSacramento,.davis].contains p)
  let actual := {base with ratePPM := ppm,useRatePPM := ppm,otherCountedPPM := [[10000]]}
  let tax := if p != .fortBragg then actual else
    {actual with
      proposalOn := ⟨1998,6,5⟩, election := ⟨1998,11,3⟩,scheduledStart := ⟨1999,4,1⟩,
      agreementSigned := some ⟨1999,1,6⟩}
  ⟨tax,false,true,[],true,false,true,false,⟨2025,4,15⟩,10000,[(program,9700)],50000,50000⟩
theorem expired_road_levy_keeps_restrictions :
    let q := municipalExample .fortBragg "Mendocino" .ownRoadRepairsOrBuilding 5000
    municipalCollection .fortBragg {q with asOf := ⟨2001,12,31⟩} ∧
    !municipalCollection .fortBragg {q with asOf := ⟨2002,1,1⟩} ∧
    allowableNetSpend .fortBragg q = some 9700 ∧
    allowableNetSpend .fortBragg {q with requestedSpending := [(.ownRoadMaintenance,1000)]} = none :=
    by decide +kernel
theorem continued_approval_and_supplement :
    let clinic := municipalExample .avalon "Los Angeles" .avalonHospitalAndClinic 5000
    let police := municipalExample .placerville "El Dorado" .definedPoliceService 1250
    !municipalGrant .avalon {clinic with otherTaxesAtSubmission := [⟨true,false,false⟩]} ∧
    municipalGrant .avalon {clinic with otherTaxesAtSubmission := [⟨true,false,true⟩]} ∧
    allowableNetSpend .placerville police = some 9700 ∧
    allowableNetSpend .placerville {police with outsidePoliceFundingNow := 49999} = none :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
