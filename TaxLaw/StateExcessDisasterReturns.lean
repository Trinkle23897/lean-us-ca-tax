import TaxLaw.CountyLossYears
import TaxLaw.CompanyBusinessTests
import TaxLaw.CompanyChecks

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Loss (ReliefCheck)
def countyCarryRows (first last : Nat) (corp : Bool) (x : ReliefCheck) : List Finding :=
  let d := x.claim
  let checked := DamageLaw.chooseOld ⟨corp,first,last⟩ x
  let r := checked.bind id
  let ok := r.isSome
  let allowed := r.any (·.electionAllowed)
  let income := if allowed then d.capacityPrior else d.capacityThen
  let year := (r.map (·.original.deductionYear)).getD 0
  let yr := countIf ok year
  let window := instructionIf (ok && d.item ≥ 15)
    "Elect on return or amended return by disaster year filing deadline including extensions."
  let current := optionalAmount (r.map (·.separateBefore2025Use))
  let claim := amountIf ok d.after165Or165c ++ reviewIf checked.isNone "Supply complete history, taxpayer class and disaster facts."
  let exclusion := amountIf ok 0 ++ instructionIf ok "Exclude this loss from the ordinary NOL computation."
  let cap := amountIf ok income ++ instructionIf ok (if corp then
      "Use §25108 member net income where apportionment applies." else "Use §1212(b)(2)(B) adjusted taxable income.")
  if first ≥ 52 then
    [claim,yr ++ window,instructionIf (r.any (·.original.protectResultingLoss)) "Protect the attributable NOL unless expressly overridden."]
  else
    let named := (if first == last then [] else List.range (last+1-first)).map
      (fun i => amountIf (ok && d.item == i+first) d.after165Or165c)
    [claim] ++ named ++
    [countIf ok (year+5) ++ ratioIf ok (if year < 1987 then 50 else Loss.rate year) 100 ++ countIf ok (year+15),
     current ++ instructionIf ok "Use earliest year first. Apply the historical percentage to the balance once after year five.",
     optionalAmount (r.map (·.original.separateExcess)) ++ amountIf ok income,
     instructionIf ok "Loss falls in the proclaimed California locality.",if corp then cap else exclusion,
     if corp then exclusion else cap,yr ++ window]
def disasterReturn (item : Nat) (company earlier : Bool) : ReliefCheck :=
  let e := fun month year cause place =>
    Loss.Event.mk ⟨year,month,1⟩ year cause place "" true true true
  let incident := match item with
    | 43 => e 5 2009 .wildfire "Santa Barbara"
    | 44 => e 1 2010 .quake "Humboldt"
    | 45 => e 4 2010 .quake "Imperial"
    | 49 => e 7 2010 .wildfire "Kern"
    | 50 => e 3 2011 .tsunami "Mendocino"
    | 51 => e 9 2010 .explosionAndFire "San Mateo"
    | 52 => e 3 2011 .storm "Santa Cruz"
    | 53 => e 11 2011 .wind "Los Angeles"
    | _ => e 5 2014 .wildfire "San Diego"
  let d : Loss.DisasterClaim := ⟨company,incident,item,200000,earlier,true,false,25000,25000,false,true⟩
  ⟨d,List.replicate (2024-(Loss.award d earlier).deductionYear) 10000⟩
structure DamageEvidence where
  appraisal : California.Date
  presidentialDeclaration : Bool
  federalLoanOrGuarantee : Bool
  recognizedUnderTreasuryGuidance : Bool
  amountEstablished : Nat
  deriving Repr, ToJson, FromJson
def evidencedLoss (x : DamageEvidence) :=
  x.appraisal.valid && Loss.usableAppraisal x.appraisal.stamp x.presidentialDeclaration
    x.federalLoanOrGuarantee x.recognizedUnderTreasuryGuidance
def evidence165Rows (x : DamageEvidence) : List Finding :=
  [amountIf (evidencedLoss x) x.amountEstablished ++
     instructionIf (evidencedLoss x) "Appraisal may establish loss amount. Apply the separate §165(i) election rules.",
   dateIf (x.appraisal.valid && x.appraisal.stamp ≥ 19970805) x.appraisal]
def proclaimedCompanyLoss (x : DamageLaw.StateLoss) : List Finding :=
  let v := DamageLaw.electedLocally true x
  let p := v.priorYearAndCeiling
  [amountIf v.governorPathApplies (min x.claim.resultingLoss x.uncompensatedWhenClaimed),
   countIf p.isSome ((p.map Prod.fst).getD 0) ++ optionalAmount (p.map Prod.snd),
   instructionIf v.governorPathApplies "The disaster election deadline applies notwithstanding §18572.",
   instructionIf v.preventDiminutionOfAttributableNOL "Protect the attributable NOL. Apply §24416 or an explicit override.",
   dateIf true ⟨2029,12,1⟩]
structure PriorDisasterCompany where
  return2025 : Corp.Corporation2025
  history : ReliefCheck
  singleClaimAndSameRegularAndAMTAmounts : Bool
  deriving Repr, ToJson, FromJson
def legacyClaimOnReturn (x : PriorDisasterCompany) : Option CompanyTaxes := do
  let prior := x.history
  let c := x.return2025
  guard (x.singleClaimAndSameRegularAndAMTAmounts && prior.claim.company && prior.claim.item ≤ 51 &&
    c.state.eligibleDisaster == 0 && c.state.eligibleAMTDisaster == 0)
  let r ← (Loss.inspectRelief prior).toOption
  let state := {c.state with
    eligibleDisaster := r.separateBefore2025Use,eligibleAMTDisaster := r.separateBefore2025Use}
  return companyTaxLines (← (Corp.calculate {c with state}).toOption)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
def oldStateLossRule (k : String) (x : PriorDisasterCompany) : Option (Resolution CompanyTaxes) :=
  let i := x.history.claim.item
  let special := if i ≤ 43 then "24347.5" else if i == 44 then "24347.7" else if i == 45 then "24347.8"
    else if i ≤ 49 then "24347.9" else if i == 50 then "24347.6" else "24347.10"
  if [special,"23151","US:11"].contains k then (legacyClaimOnReturn x).map (fun z => .onlyWhen true z z) else none
theorem oldStateLoss_cases (k : String) (x : PriorDisasterCompany) (r : CompanyTaxes) :
    resolve (oldStateLossRule k) x = some r ↔ permits (oldStateLossRule k) x r :=
  prescribed_effect _ _ _
def claimFromImperial (back : Bool) : PriorDisasterCompany := ⟨Cases.company,disasterReturn 45 true back,true⟩
def taxAfterEarthquake (back : Bool) :=
  (legacyClaimOnReturn (claimFromImperial back)).map (fun t => (t.californiaTax,t.federalTax))
set_option maxRecDepth 80000 in
theorem earlier_claim_ends_one_year_sooner :
    taxAfterEarthquake false = some (5746,19793) ∧ taxAfterEarthquake true = some (8840,19144) :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
