import TaxLaw.AnnualPersonalPropertyStatements
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FilingMedium where
  assessorFormat : Bool
  signedPrintedForm : Bool
  incorporatesAttachments : Bool
  electronic : StatementDelivery
  substantiallySimilar : Bool
  signedSimilarForm : Bool
  deriving Repr, ToJson, FromJson
def mediumRows (src : String) (x : FilingMedium) : Plan RegionalEffect :=
  let attach := x.assessorFormat && x.signedPrintedForm && x.incorporatesAttachments
  let digital := propertyAuthentication x.electronic
  let substitute := x.substantiallySimilar && x.signedSimilarForm
  let permissible := attach || digital || substitute
  ⟨src,[regionalRow permissible "Assessor may accept alternate method.",
    parcelTest attach,parcelTest digital,parcelTest substitute,
    regionalRow permissible "May treat submission as division property statement."]⟩
structure ReportingCustodian where
  ownsClaimsPossessesControlsOrManages : Bool
  subjectToReporting : Bool
  contractualLiabilityForOthers : Bool
  othersIncludedWithAllDetails : Bool
  timely : Bool
  nominalPurchaseOptionLease : Bool
  exemptXIII3dOr3e : Bool
  filingCounty : String
  situsCounty : String
  districtOrCity : String
  deriving Repr, ToJson, FromJson
def custodianRows (src : String) (x : ReportingCustodian) : Plan RegionalEffect :=
  let yes := x.ownsClaimsPossessesControlsOrManages
  if src == "443" then
    ⟨src,[regionalRow true "Include taxable situs.",regionalRow true x.situsCounty,
      regionalRow (x.filingCounty==x.situsCounty) x.districtOrCity]⟩
  else
    ⟨src,[regionalRow (yes && x.subjectToReporting) "Include all reportable taxable property.",
      regionalRow yes "Provide required information or records for examination at any time.",
      regionalRow (x.contractualLiabilityForOthers && x.othersIncludedWithAllDetails && x.timely) "Satisfies requirements for property of others.",
      regionalRow x.nominalPurchaseOptionLease (if x.exemptXIII3dOr3e then "Lessee deemed owner. Omit on lessor statement."
        else "Report on lessor statement.")]⟩
def statementSpecRows (src : String) (y : Nat) : Plan RegionalEffect :=
  let modern := y≥2008
  let item := regionalRow modern
  ⟨src,[dueOn (y≥1968) ⟨y-1,8,31⟩ ++ regionalRow (y≥1968) "BOE specifies exact wording and approves actual county forms before use. Germane questions only.",
    item "Require use tax statements.",item "Explain use tax on taxable purchases lacking applicable sales tax.",
    item "Payment information may give CDTFA phone number and web address.",item "Advise of sharing with CDTFA.",item "Avoid local cost increases."]⟩
structure BusinessExamination where
  statementFurnished : Bool
  holdsPropertyInStatementAssessableHere : Bool
  servedIn : String
  appearanceIn : String
  localPropertyHolder : Bool
  requested : Bool
  written : Bool
  digital : Bool
  principalOfficeOutside : Bool
  reasonableOrdinaryTripCosts : List Nat
  refused441d : Bool
  falseName : Bool
  willfullyWithheldTrueName : Bool
  corporate : Bool
  convicted : Bool
  refusalDays : Nat
  deriving Repr, ToJson, FromJson
def fieldExaminationRows (src : String) (x : BusinessExamination) : Plan RegionalEffect :=
  let subject := x.statementFurnished || x.holdsPropertyInStatementAssessableHere
  let requested := x.localPropertyHolder && (x.requested || x.written)
  let written := requested && x.written
  let (offense,fine) := EscapeRoll.refusalCase x.written x.refused441d x.falseName x.willfullyWithheldTrueName
    x.corporate x.convicted x.refusalDays
  let convicted := offense && x.convicted
  match src with
  | "454" => ⟨src,[regionalRow subject "May subpoena and examine in county where found.",
      parcelTest x.statementFurnished,parcelTest x.holdsPropertyInStatementAssessableHere,
      regionalRow (subject && x.servedIn != x.appearanceIn) "Cannot compel out-of-county appearance."]⟩
  | "462" => ⟨src,[regionalRow offense "Misdemeanor after written demand.",parcelTest (offense && x.refused441d),
      parcelTest (offense && x.falseName),parcelTest (offense && x.willfullyWithheldTrueName),
      regionalRow convicted "Up to six months county jail, $1,000 fine or both.",
      regionalRow (convicted && x.corporate) "Maximum additional daily fine." ++ regionalAmount (convicted && x.corporate) (100*fine)]⟩
  | _ => ⟨src,[regionalRow requested "True copies of business records concerning county property amounts, cost and value at principal California location.",
      regionalRow written (if x.digital then "Mail or transmit electronically. Inspection retained." else "Mail. Inspection retained."),
      regionalRow written "Send within reasonable time.",
      regionalRow (requested && x.principalOfficeOutside) "May instead pay county reasonable ordinary travel and examination expenses." ++
        regionalAmount (requested && x.principalOfficeOutside) x.reasonableOrdinaryTripCosts.sum]⟩
def localFactory : BusinessExamination :=
  ⟨true,true,"Alameda","Contra Costa",true,true,true,true,true,[5000,17000],true,false,false,true,true,103⟩
structure CountyRetention where
  taxLien : Date
  firstExemptionClaim254_5_257_277 : Bool
  lastGrantedLien : Option Date
  preservedTrueImageRetrievable : Bool
  asOf : Date
  deriving Repr, ToJson, FromJson
def retentionRows (src : String) (x : CountyRetention) : Plan RegionalEffect :=
  let special := x.firstExemptionClaim254_5_257_277
  let image := x.preservedTrueImageRetrievable
  let byTerm := fun (lien : Option Date) =>
    lien.any (fun d => (Procedure.months d 72).stamp≤x.asOf.stamp)
  let permitted := fun b => regionalRow b "Assessor may destroy."
  ⟨src,[permitted (!special && (image || byTerm (some x.taxLien))),parcelTest special,
    permitted (special && byTerm x.lastGrantedLien) ++ seek (special && !image && x.lastGrantedLien.isNone) "Verify last grant lien.",
    permitted (special && image)]⟩
def publicConveyanceRows (src : String) (q : Nat × Option Date × Bool × Bool) : Plan RegionalEffect :=
  let (yr,deed,onLien,written) := q
  let conveyed := deed.any (fun d => d.year+1==yr)
  let contract := onLien && written
  ⟨src,[regionalRow (conveyed || contract) "Taxing agency files legal descriptions with situs assessor." ++ dueOn (conveyed || contract) ⟨yr,3,20⟩,
    parcelTest conveyed,regionalRow contract "Parcel statement includes buyer name and address, price and amount paid at lien."]⟩

inductive AuditResult where
  | instruction (s : String) | count (n : Nat) | byFiscalYear (startYear : Nat) | valuationCents (n : Nat)
  deriving Repr, ToJson, DecidableEq
structure AuditPoolMember where
  fixtures : Nat
  personalty : Nat
  fullyExempt : Bool
  deriving Repr, ToJson, FromJson
structure LocalBusinessAudit where
  mandatoryCountsAt400000 : Nat × Nat × Nat × Nat
  year : Nat
  subject : AuditPoolMember
  higherTiePriority : List AuditPoolMember
  lowerTiePriority : List AuditPoolMember
  oddToLargest : Bool
  lastAuditedTaxYear : Option Nat
  boeAudit15640 : Bool
  fourYearElection : Bool
  largestDoneInPeriod : Nat
  fairDoneInPeriod : Nat
  completed : Bool
  changesPriorRoll : Bool
  portionPreviouslyEqualized : Bool
  originalPreviouslyEqualized : Bool
  escapeFound : Bool
  oldValue : Nat
  correctedValue : Nat
  misvaluedOrMisclassified : Bool
  deriving Repr, ToJson, FromJson
def poolRank (x : LocalBusinessAudit) :=
  let v := x.subject.personalty+x.subject.fixtures
  let count := fun tie (ps : List AuditPoolMember) => ps.countP fun p =>
    !p.fullyExempt && (p.fixtures+p.personalty>v || (tie && p.fixtures+p.personalty==v))
  1+count true x.higherTiePriority+count false x.lowerTiePriority
def auditQuota (x : LocalBusinessAudit) :=
  let (a,b,c,d) := x.mandatoryCountsAt400000
  EscapeRoll.allowableCount (a+b+c+d)
def auditRows (src : String) (x : LocalBusinessAudit) : Plan AuditResult :=
  let count := auditQuota x
  let alternate := x.fourYearElection && x.year≥2019
  let top := count/2+if x.oddToLargest then count%2 else 0
  let poolSize := 2*count
  let eligible := !x.subject.fullyExempt
  let inPool := eligible && poolRank x≤poolSize
  let untilTaxYear := x.lastAuditedTaxYear.map (·+4)
  let excess := x.oldValue-x.correctedValue
  let reduction := x.completed && x.misvaluedOrMisclassified && excess>0
  let act := fun (on : Bool) (text : String) => [clause on False (AuditResult.instruction text)]
  let num := fun (on : Bool) (n : Nat) => [clause on False (AuditResult.count n)]
  ⟨src,[act true "Audit professional, trade and business fixtures and personalty for accurate reporting.",
    num true count,act (!eligible) "Fully exempt subject excluded.",act x.boeAudit15640 "May count BOE sample audit.",
    act (!alternate) "Annual split. Balance odd allocation over four years.",num (!alternate) top,
    act eligible "Determine largest pool by total local assessed value.",num eligible (poolRank x),num true poolSize,
    act inPool "Audit each four years. May combine years." ++ act (!inPool) "No mandatory pool cycle." ++
      [clause (inPool && untilTaxYear.isSome) False (.byFiscalYear (untilTaxYear.getD x.year))],
    num (!alternate) (count-top) ++ act true "Select fairly and equitably. Underreporting can guide choice.",
    act true "More frequent audits permitted.",
    [clause alternate False (.byFiscalYear (2022+4*((x.year-2019)/4)))] ++
      act alternate "Remaining largest-pool and fair-selection quotas for full cycle." ++
      num alternate (poolSize-x.largestDoneInPeriod) ++ num alternate (poolSize-x.fairDoneInPeriod),
    act true "Findings duties regardless of value.",act (x.completed && x.changesPriorRoll) "Give written findings.",
    act true "Prior equalization permits audit." ++ act x.portionPreviouslyEqualized "No escape on previously heard portion.",
    act (x.completed && x.escapeFound && !x.originalPreviouslyEqualized) "All original property at same location and year open to review.",
    act reduction "Notify excess and rights under 4986 and 5096." ++ [clause reduction False (.valuationCents excess)]]⟩
def tradedFixtures : LocalBusinessAudit :=
  ⟨(150,180,220,250),2025,⟨600000,300000,false⟩,[⟨800000,100000,false⟩],[⟨2000000,400000,true⟩],
    false,some 2021,false,true,206,130,true,true,false,false,true,400000,370000,true⟩
theorem qualified_audit_ranking :
    poolRank tradedFixtures = 2 ∧ auditQuota tradedFixtures = 150 := by decide +kernel
end TaxLaw.StateProcedureLaw
