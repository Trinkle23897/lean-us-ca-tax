import TaxLaw.CompanyBusinessTests
import TaxLaw.AddedOrOnlyRestored

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

def constructionEvent (x : RealEstateLaw.ImprovementEvent) : List Finding :=
  let work := match x with | .onePart true action _ => some action | _ => none
  let r := (ReturnsAndCollectionLaw.resolve (RealEstateLaw.siteImprovement "70") x).bind fun
    | .affectedPartCents n => some n
    | _ => none
  let reason : Nat := match work with
    | some .addition => 1 | some (.alteration ..) => 2
    | some (.calamity ..) => 4 | some .undergroundTankCompliance => 5
    | some (.structureAfterRequiredTankWork ..) => 6 | _ => 0
  [centsIf r.isSome (r.getD 0) ++ instructionIf r.isSome "New construction value since last lien.",
   instructionIf (reason == 1) "Addition to land, improvements or fixtures.",
   instructionIf (reason == 2) "Major rehabilitation or different use.",
   instructionIf (reason == 2) "Substantial equivalent of new fixture or improvement counts.",
   instructionIf (reason == 4) "Timely equivalent reconstruction after calamity excluded. Reset excess under §110.1 subject to prior disaster transfer.",
   instructionIf (reason == 5) "Mandated underground tank work is normal maintenance.",
   instructionIf (reason == 6) "Exclude timely equivalent structural rebuilding required by tank work."]

def fileConstructionRecords (x : Build.Filing × Date) : List Finding :=
  let step : Nat := match x.1 with
    | .permit => 1 | .occupancyOrCompletion => 2 | .plans .. => 3 | .tentativeMap _ => 4
  let submit := fun (i : Nat) => instructionIf (x.2.valid && step == i) (Build.transmission x.1)
  [submit 1, submit 2 ++ dateIf (step == 2 && x.2.valid) (Statute.plusDays 30 x.2),
   submit 3 ++ instructionIf (step == 3) "Forward scale copy promptly after final approval.",
   submit 4 ++ instructionIf (step == 4) "County may require electronic map when available."]

/-- Systems and any first-buyer transaction occurring in 2025.
    Claims can arrive later, but a later change of ownership is
    measured by the date at which relief is being evaluated. -/
structure SiteSystemDates where
  assessed : Build.Installation
  installed : Date
  bought : Option Date := none
  claimed : Option Date := none
  reviewed : Date
  deriving Repr, ToJson, FromJson

def initialClaimValid (x : SiteSystemDates) :=
  match x.bought,x.claimed with
  | some a,some b => a.valid2025 && b.valid && a.stamp >= x.installed.stamp &&
      b.stamp >= a.stamp && b.stamp <= x.reviewed.stamp && (ISO.afterMonths a 36).valid
  | _,_ => false

def oldSystemRelief (x : SiteSystemDates) : Option (Nat × Date) := do
  let q := x.assessed
  guard (x.installed.valid2025 && x.reviewed.valid && x.reviewed.stamp >= x.installed.stamp)
  guard (Build.solarType q.kind || x.reviewed.year < 2029)
  if q.firstPurchase.isNone then return (Build.excluded2025 q,x.installed)
  guard (initialClaimValid x)
  let b ← x.bought
  let c ← x.claimed
  let starts := if Build.solarType q.kind && !Build.claimFromPurchase b c then
    Date.mk c.year 1 1 else b
  return (Build.excluded2025 q, starts)

def solarInstalled (q : SiteSystemDates) : List Finding :=
  let p := q.assessed
  let solar := Build.solarType p.kind
  let act := (oldSystemRelief q).filter (fun _ => solar)
  let allowed := (act.map Prod.fst).getD 0
  let dual := Build.share p.kind == 75
  let special := p.firstPurchase.any Build.extend
  let eligible := solar && Build.share p.kind > 0
  let buyer := (act.map Prod.snd).filter (fun _ => special && allowed > 0)
  let late := q.bought.any (fun d => q.claimed.any fun c => !Build.claimFromPurchase d c)
  let rule := instructionIf true
  let included := instructionIf eligible
  [centsIf act.isSome allowed ++ reviewIf act.isNone "Verify 2025 system, first purchase and claim dates.",
   instructionIf eligible "Thermally isolated devices collect, store or distribute solar energy.",
   instructionIf (!eligible) "Omit pool and hot-tub heaters and other ineligible equipment.",
   included "Permitted end uses include the following.",
   included "Nonexcluded water heating.",
   included "Space conditioning.",
   included "Electricity generation.",
   included "Process heat.",
   included "Solar mechanical energy.",
   rule "Use §75.12 occupancy rule.",
   rule "Spare-parts rule declaratory of prior intent.",
   rule "Electric generation through storage, conditioning and transfer before conveyance or use. Include owner or contractor dedicated spares.",
   ratioIf eligible (Build.share p.kind) 100 ++ rule "Exclusive ducts qualify in full. Dual-energy ducts at 75 percent.",
   ratioIf dual 75 100 ++ rule "Exclude auxiliary power alone.",
   instructionIf special "Initial purchase directly from unoccupying builder before builder reassessment. Deny duplicate exclusion.",
   optionalDate q.claimed ++ instructionIf p.firstPurchase.isSome "Submit valuation and rebates to either party.",
   optionalDate (if q.claimed.any (fun d => d.year >= 2027) then q.bought.map (fun d => ISO.afterMonths d 36) else none),
   optionalDate (if late then buyer else none) ++ instructionIf (late && buyer.isSome) "Late valid claim begins at filing-year lien.",
   rule "SB 710 timing clauses operate January 1, 2027.",
   centsIf buyer.isSome allowed,
   centsIf buyer.isSome (Build.share p.kind * p.assessedFullValue),
   optionalAmount (p.firstPurchase.map (·.rebatesToEither)),
   instructionIf (special && p.subsequentOwnershipChange) "First-buyer extension ends on ownership change.",
   rule "BOE prescribes forms after consultation.",
   instructionIf p.subsequentOwnershipChange "End prior exclusion.",
   rule "Specified lien dates 1999–2000 through 2025–26.",
   rule "Amendments from 2008–09 lien.",
   rule "Inoperative January 1, 2027 subject to continuation.",
   instructionIf (q.reviewed.year >= 2027 && allowed > 0) "Retain pre-2027 eligible system until next ownership change.",
   rule "§41 does not apply to this extension."]

def rainWaterInstalled (q : SiteSystemDates) : List Finding :=
  let p := q.assessed
  let rain := !Build.solarType p.kind
  let result := (oldSystemRelief q).filter (fun _ => rain)
  let possible := result.isSome && p.firstPurchase.any Build.extend
  let v := (result.map Prod.fst).getD 0
  let rule := instructionIf true
  [centsIf result.isSome v ++ reviewIf result.isNone "Check 2025 installation, initial purchase and repeal.",
   instructionIf (rain && Build.share p.kind == 100) "Capture and store runoff from roof or manmade aboveground hard surface for onsite use.",
   instructionIf possible "Installed in initial construction by owner-builder without intent to occupy or use.",
   instructionIf possible "Initial purchaser acquired before builder reassessment without earlier exclusion.",
   rule "Apply the initial purchaser procedure.",
   optionalDate q.claimed ++ rule "Provide valuation documents and all rebates to either party.",
   centsIf possible v,
   amountIf possible p.assessedFullValue,
   optionalAmount (p.firstPurchase.map (·.rebatesToEither)),
   instructionIf p.subsequentOwnershipChange "End extension on subsequent change.",
   dateIf (q.installed.stamp >= 20190101 && q.installed.year < 2029) q.installed,
   rule "Repeal January 1, 2029."]

def roofFirstSale (solar : Bool) (date : Date) : SiteSystemDates :=
  let technology : Build.SystemType := if solar then .solar true false true .shared else .rain true true
  { assessed := ⟨technology,16000,false,some ⟨true,true,false,true,1250⟩⟩,
    installed := ⟨2025,5,1⟩, bought := some ⟨2025,7,12⟩, claimed := some date, reviewed := date }

theorem late_solar_first_buyer_gets_current_lien_only :
    oldSystemRelief (roofFirstSale true ⟨2028,7,12⟩) = some (1075000,⟨2025,7,12⟩) ∧
    oldSystemRelief (roofFirstSale true ⟨2028,7,13⟩) = some (1075000,⟨2028,1,1⟩) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
