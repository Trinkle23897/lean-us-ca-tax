import TaxLaw.LocalAppealWindows
import TaxLaw.ExtendingSeparateLevy
import TaxLaw.AdditionalLocalMaximumRates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RollSummation where
  classes : List (List Nat)
  machine : Bool
  actedUnder2151 : Bool
  firstClass : Bool
  appliedLevies : List LevyItem
  deriving Repr, ToJson, FromJson
def rollSummationRows (src : String) (x : RollSummation) : Plan RegionalEffect :=
  let totals := CountyEqualization.perClass x.classes
  let due := (x.appliedLevies.map rollInstallments).map (fun (a,b) => a+b)
  let applyFor := fun (firstClass : Bool) =>
    let b := x.actedUnder2151 && firstClass == x.firstClass
    regionalRow b "Perform 2152 duties." ++ regionalAmount b due.sum ++
      regionalRow (b && x.machine) (if firstClass then "May use new roll without local equalization adjustments."
        else "May use new roll.")
  ⟨src,[regionalRow true "Immediately total by class, then all property. Machine entries allowed on new roll." ++
    totals.1.flatMap (regionalAmount true) ++ regionalAmount true totals.2,applyFor true,applyFor false]⟩

def studiesRows (src : String) (q : Nat × List (Nat × Nat)) : Plan RegionalEffect :=
  let annual := q.1≥1987
  let ratio := fun (p : Nat × Nat) => exactPercent (annual && p.2>0) ((100 : Rat)*p.1/p.2) ++
    seek (annual && p.2 == 0) "Check commercial and industrial market-value estimates."
  ⟨src,[regionalRow annual "Publish statewide and county ratios for locally assessed commercial and industrial real property." ++
      ratio ((q.2.map Prod.fst).sum,(q.2.map Prod.snd).sum) ++ q.2.flatMap ratio,
    regionalRow annual "Use statistically sound sales studies. BOE appraisals and new construction review may supplement.",
    regionalRow annual "BOE and delegates access all assessor records. BOE sets reporting content and format by rule."]⟩
structure MunicipalReview where
  countyOrMunicipalProperty11g : Bool
  year : Nat
  extraordinaryBillMailed : Option Date
  writtenFacts : Bool
  filedBoard : Option Date
  assessorCopy : Bool
  asOf : Date
  holidays : List Date
  deriving Repr, ToJson, FromJson
def municipalReviewRows (src : String) (x : MunicipalReview) : Plan RegionalEffect :=
  let b := x.countyOrMunicipalProperty11g
  let due := Returns.following ((x.extraordinaryBillMailed.map (California.Statute.plusDays 60)).getD ⟨x.year,11,30⟩) x.holidays
  let timely := x.writtenFacts && due.any (fun d => x.filedBoard.any (fun f => f.valid && f.stamp≤d.stamp))
  ⟨src,[deadlineOptionRow b due,regionalRow (b && !x.assessorCopy) "File copy with challenged assessor." ++
    regionalRow (b && timely) "Board affords notice and hearing under board rules." ++
    regionalRow (b && !timely && due.any (fun d => d.stamp<x.asOf.stamp)) "Relief barred under Article XIII 11(g) and this section."]⟩

inductive DistrictIdentity where
  | limitedLocalStateAgency | state | county | city | specialAssessment | improvement | countyService | metroWater | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure DistrictTaxBase where
  agency : DistrictIdentity
  year : Nat
  imposedByRollValue : Bool
  securedFullAndAssessedByCounty : List (Nat × Nat)
  countyResolutionForYear : Option Date
  districtAdopted : Option Date
  rescission : Option Date
  requiredRevenue : Nat
  fixesRates : Bool
  deriving Repr, ToJson, FromJson
def districtAuthorized (p : DistrictTaxBase) :=
  p.agency == .limitedLocalStateAgency && p.imposedByRollValue && p.securedFullAndAssessedByCounty.length>1
def districtRescinds (p : DistrictTaxBase) :=
  p.districtAdopted.any fun d => p.rescission.any (fun r => r.stamp≥(Procedure.months d 12).stamp &&
    r.stamp≤p.year*10000+131)
def districtRatesInForce (p : DistrictTaxBase) :=
  districtAuthorized p && p.districtAdopted.any (fun d => d.valid && d.stamp≤p.year*10000+131) && !districtRescinds p
def jointRevenueRows (src : String) (p : DistrictTaxBase) : Plan RegionalEffect :=
  let capable := districtAuthorized p
  let required := capable && p.countyResolutionForYear.any (fun d => d.stamp≤p.year*10000+101)
  let active := districtRatesInForce p
  let counties := p.securedFullAndAssessedByCounty
  let values := counties.map Prod.fst
  let total := values.sum
  let valid := active && total>0
  let missing := seek (active && total == 0) "Obtain estimated taxable secured full values."
  let portions := CountyEqualization.shares values p.requiredRevenue
  let amounts := fun b => portions.flatMap (fun (n : Nat) => measured (b && valid) ((n : Rat)/total))
  match src with
  | "2131" =>
    let excluded := fun agency => regionalRow (p.agency == agency) "Excluded district."
    ⟨src,[regionalRow required "County resolution requires district board adoption." ++
      regionalRow (capable && !required) "District board may opt in without county action." ++ dueOn capable ⟨p.year,1,31⟩,
      parcelTest (counties.length>1),parcelTest p.imposedByRollValue,parcelTest (p.agency == .limitedLocalStateAgency),
      excluded .state,excluded .county,excluded .city,excluded .specialAssessment,excluded .improvement,
      excluded .countyService,excluded .metroWater,regionalRow capable "District legislative or governing body acts.",
      regionalRow active "Part 3.5 effective." ++ regionalRow (capable && districtRescinds p) "Resolution ineffective."]⟩
  | "2132" => ⟨src,[regionalRow active "Board determines secured revenue and county shares.",regionalAmount active p.requiredRevenue,
      missing ++ amounts true, regionalAmount active total]⟩
  | _ =>
    let fix := valid && p.fixesRates
    ⟨src,[regionalRow (active && !p.fixesRates) "Certify each county's amount to its auditor." ++
        dueOn (active && !p.fixesRates) ⟨p.year,9,1⟩ ++ amounts (!p.fixesRates) ++ missing,
      regionalRow fix "Fix rates and immediately transmit to each auditor. Check 2134 ordinary maximum aggregate." ++
        counties.flatMap (fun (full,assessed) => revenueRate fix ((p.requiredRevenue : Rat)*full/total) assessed)]⟩
def districtOpt : DistrictTaxBase :=
  ⟨.limitedLocalStateAgency,2025,true,[(12000000,8000000),(18000000,9000000)],none,some ⟨2024,1,31⟩,none,50000,true⟩
theorem keep_district_full_year :
    districtRatesInForce {districtOpt with rescission := some ⟨2025,1,30⟩} = true ∧
    districtRatesInForce {districtOpt with rescission := some ⟨2025,1,31⟩} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
