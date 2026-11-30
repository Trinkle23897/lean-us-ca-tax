import TaxLaw.FinancePopulationBasis
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure DistrictClaims where
  current : Nat
  otherClaims : List Nat
  combined : Bool
  earlierCombinedSameMandate : Bool
  countyOrSchoolsHeadFiscalAgent : Bool
  localSpecialOrDirectServiceDistricts : Bool
  economicallyFeasible : Bool
  individuallyMinimal : Bool
  directorFindsRelatedAggregateSignificant : Bool
  deriving Repr, ToJson, FromJson
def payableClaims (x : DistrictClaims) :=
  if x.combined then x.countyOrSchoolsHeadFiscalAgent && x.localSpecialOrDirectServiceDistricts &&
    x.economicallyFeasible && LevyAuthority.threshold (x.current + x.otherClaims.sum)
  else !x.earlierCombinedSameMandate && LevyAuthority.threshold x.current
def smallDistrictRows (src : String) (x : DistrictClaims) : Plan RegionalEffect :=
  ⟨src,[regionalRow (x.individuallyMinimal && x.directorFindsRelatedAggregateSignificant)
      "Finance includes appropriation in Governor's Budget.",
    regionalRow (payableClaims x) "2229/2231 claim and payment meet amount and form requirements." ++
    regionalRow (x.combined && payableClaims x) "Agent disburses to each district. File later claims on this mandate together." ++
    regionalRow (x.combined) "County or superintendent determines economic feasibility."]⟩
def smallClaims : DistrictClaims := ⟨12000,[8000],true,false,true,true,true,true,true⟩
theorem joined_districts_need_more_than_two_hundred :
    payableClaims smallClaims = false ∧ payableClaims {smallClaims with current := 12001} = true ∧
    payableClaims {smallClaims with current := 21000, combined := false, earlierCombinedSameMandate := true} = false := by decide

structure LocalLoss where
  enactment : Date
  fiscal : Nat
  propertyChange : Bool
  class988or1152or5303or227c : Bool
  salesExemption : Bool
  loss : Nat
  unassessedOrUntaxedJan1973 : Nat
  administration7204_3 : Nat
  initialYear : Bool
  priorBudget : Nat
  estimatedLocalChangePPM : Int
  specialDistribution : Bool
  collectedAndTotal : Nat × Nat
  share30462 : Nat × Nat
  appropriated : Bool
  claims : DistrictClaims
  filed : Bool
  scheduledEnd : Option Date
  introducedOrAmended : Bool
  deriving Repr, ToJson, FromJson
def shareOfPool (b : Bool) (pool : Rat) (ratio : Nat × Nat) :=
  let valid := ratio.2>0 && ratio.1≤ratio.2
  measured (b && valid) (pool * ratio.1 / ratio.2) ++ seek (b && !valid) "Verify statutory allocation fraction."
def localLossRows (src : String) (x : LocalLoss) : Plan RegionalEffect :=
  let property := LevyAuthority.after x.enactment && x.propertyChange && !x.class988or1152or5303or227c
  let sales := LevyAuthority.after x.enactment && x.salesExemption
  let propertyYear := property && x.fiscal ≥ 1973
  let actual := x.loss - x.unassessedOrUntaxedJan1973
  let eligible := propertyYear && x.appropriated && payableClaims x.claims
  let pay := eligible && x.filed
  let salesLoss := LevyAuthority.loss2230 x.loss x.unassessedOrUntaxedJan1973 x.administration7204_3
  let pools := LevyAuthority.reimbursementPools5 salesLoss
  let normal := sales && x.appropriated && !x.specialDistribution
  let remedy := "Present noncompliance claim directly to Legislature. Government Code 905.2 and 945.4 inapplicable."
  match src with
  | "2229" =>
    let ends := x.scheduledEnd.getD x.enactment
    let half := measured pay ((x.claims.current : Rat)/2)
    ⟨src,[regionalRow propertyYear "State reimburses property classification or exemption.",
      regionalAmount propertyYear actual,
      regionalRow eligible "County auditor files with Controller." ++ dueOn eligible ⟨x.fiscal,9,30⟩ ++
        seek (pay && x.claims.current != actual) "Reconcile claimed amount against actual loss." ++
        dueOn pay ⟨x.fiscal,12,30⟩ ++ half ++ dueOn pay ⟨x.fiscal+1,4,30⟩ ++ half ++
        regionalRow (propertyYear && x.filed) "Controller may audit or request Board audit.",
      regionalRow property "Legislative Analyst reviews and reports general economic effects to Legislature." ++
        dueOn (property && x.scheduledEnd.isSome) (Procedure.months ⟨ends.year-1,ends.month,ends.day⟩ 0),
      regionalRow property remedy]⟩
  | "2230" =>
    let budget := (x.priorBudget : Rat) * (1000000 + x.estimatedLocalChangePPM) / 1000000
    ⟨src,[regionalRow sales "State reimburses annual local net loss upon appropriation.",
      regionalRow normal "County deposits its sales-collection share in transportation fund under Government Code 29530–29531." ++
        shareOfPool normal ((pools.1 : Rat)/5) x.collectedAndTotal,
      shareOfPool normal ((pools.2 : Rat)/5) x.share30462,
      regionalRow normal "Distribute to cities and counties in section 30462 time and manner.",
      regionalRow sales "Finance estimates annual loss. Appropriate first year in bill, later years in Budget indexed to Part 1.5 distributions." ++
        measured sales (if x.initialYear then salesLoss else budget),
      regionalAmount sales salesLoss, regionalRow (sales && x.specialDistribution) "Apply distribution in exempting statute.",
      regionalRow sales remedy]⟩
  | _ => ⟨src,[regionalRow x.introducedOrAmended "Counsel determines and describes reimbursement and grounds in bill digest." ++
      regionalRow (x.introducedOrAmended && (property || sales)) "Reimbursement required under 2229 or 2230.",
    regionalRow x.introducedOrAmended "Disregard any provision making reimbursement inoperative."]⟩
def compensationExample : LocalLoss :=
  ⟨⟨1976,7,1⟩,1977,true,false,true,105000,5000,1300,false,90500,12000,false,(1,5),(1,3),
   true,{smallClaims with current := 100000, combined := false},true,some ⟨1980,7,1⟩,true⟩

structure ExcessReport where
  yearEnd : Date
  localAgency95 : Bool
  realValueBased : Bool
  ratePPM : Nat
  countyOrSupervisedDistrict : Bool
  voterAuthorized : Bool
  collected : Bool
  deriving Repr, ToJson, FromJson
def excessReportRows (src : String) (x : ExcessReport) : Plan RegionalEffect :=
  let required := x.localAgency95 && x.realValueBased && x.ratePPM > 10000
  let short := x.voterAuthorized && !x.collected
  let report := regionalRow required
  let allFields := regionalRow (required && !short)
  ⟨src,[report (if x.countyOrSupervisedDistrict then "County auditor reports to Controller." else "Local agency reports to Controller.") ++
      dueOn required (California.Statute.plusDays 90 x.yearEnd),
    report "Use Controller form.", report "Describe obligation or debt.", report "Give exemption reason.",
    regionalRow (required && x.voterAuthorized) "Include date, results and copy of ballot measure.",
    allFields "State rate and expected fiscal-year receipts.",
    allFields "State any prior actual receipts and obligation expenditures.", allFields "Include other Controller-specified information.",
    regionalRow (required && short) "Report paragraphs (b)(1) through (3).",
    report "Submitting official certifies truth and accuracy to best knowledge.", report "Controller requires prescribed report.",
    regionalRow x.realValueBased "Ad valorem tax or assessment, including special assessments."]⟩
end TaxLaw.StateProcedureLaw
