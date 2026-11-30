import TaxLaw.CountyDecisionDeadline
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ValueEvidence where
  writtenToClerkAndOtherParty : Bool
  basisOfOpinion : Bool
  reliesOnSales : Bool
  identifiableSalesDatesZoningPricesKnownTerms : Bool
  reliesOnIncome : Bool
  incomeExpenseAndCapitalization : Bool
  reliesOnReplacement : Bool
  dateTypeCostObsolescenceExtraordinaryUseDepreciation : Bool
  postmarkCourierOrSubmission : Date
  deriving Repr, ToJson, FromJson
def evidenceChecklist (x : ValueEvidence) :=
  [x.basisOfOpinion,!x.reliesOnSales || x.identifiableSalesDatesZoningPricesKnownTerms,
   !x.reliesOnIncome || x.incomeExpenseAndCapitalization,
   !x.reliesOnReplacement || x.dateTypeCostObsolescenceExtraordinaryUseDepreciation]
def submittedLead (x : ValueEvidence) (hearing : Date) := civilDay hearing - civilDay x.postmarkCourierOrSubmission
def evidenceComplete (x : ValueEvidence) :=
  x.writtenToClerkAndOtherParty && x.postmarkCourierOrSubmission.valid && (evidenceChecklist x).all id
structure EvidenceExchange where
  assessorBegan : Bool
  rollValueBeforeExemptionsDollars : Nat
  hearing : Date
  first : ValueEvidence
  response : ValueEvidence
  completed : Option Date
  newMatter : Bool
  opponentConsents : Bool
  responsiveMaterial : Bool
  newMaterialPresented : Bool
  continuanceRequested : Bool
  assessingHigher : Bool
  informedOfValueAndEvidence : Option Date
  deposition : Bool
  deriving Repr, ToJson, FromJson
def exchangeAsFiled (x : EvidenceExchange) : CountyEqualization.Exchange :=
  ⟨x.assessorBegan,x.rollValueBeforeExemptionsDollars,evidenceComplete x.first && evidenceComplete x.response,
   submittedLead x.first x.hearing,submittedLead x.response x.hearing,
   civilDay x.hearing-civilDay (x.completed.getD x.hearing),x.completed.isSome,x.newMatter,x.opponentConsents,
   x.responsiveMaterial,x.continuanceRequested⟩
def assessorEvidenceAllowed (x : EvidenceExchange) :=
  !x.deposition && (CountyEqualization.exchange (exchangeAsFiled x)).sectionPermitsMatter &&
    (!x.assessingHigher || x.informedOfValueAndEvidence.any (fun d => d.valid && civilDay d+10≤civilDay x.hearing))
def exchangeEvidenceRows (src : String) (x : EvidenceExchange) : Plan RegionalEffect :=
  let info := exchangeAsFiled x
  let rights := CountyEqualization.exchange info
  let opened := rights.mayInitiate && evidenceComplete x.first && info.initiatorLeadDays≥30
  let checks := fun (b : Bool) (e : ValueEvidence) => (evidenceChecklist e).map (fun ok => parcelTest (b && ok))
  if src == "1609.4" then
    ⟨src,[regionalRow (!x.deposition) "Board may subpoena witnesses and records and take evidence." ++
      regionalRow (assessorEvidenceAllowed x) "Assessor may present new cash value evidence or 441 information under section.",
      regionalRow x.deposition "No deposition or subpoena for deposition before either board."]⟩
  else
    let allowed := rights.sectionPermitsMatter && !x.deposition
    ⟨src,[regionalRow rights.mayInitiate "May initiate written exchange with clerk and other party."] ++
      checks rights.mayInitiate x.first ++
      [parcelTest opened,regionalRow opened "Other party must supply data to initiator and clerk regardless of value."] ++
      checks opened x.response ++
      [parcelTest rights.timelyPapers,regionalRow true "Give adequate hearing notice for exchange without continuance.",
       regionalRow opened "Use best efforts to complete ten days early." ++ parcelTest (opened && rights.tenDayGoalMet),
       regionalRow allowed "Section permits the matter." ++
         regionalRow (allowed && info.alreadyExchanged && x.newMaterialPresented && x.continuanceRequested)
           "Grant other party reasonable continuance.",
       regionalRow true "Generally accepted valuation methods preserved."]⟩
def offeredEvidence (whenSent : Date) : ValueEvidence :=
  ⟨true,true,true,true,false,false,false,false,whenSent⟩
def assessorExample : EvidenceExchange :=
  ⟨true,100001,⟨2025,11,30⟩,offeredEvidence ⟨2025,10,31⟩,offeredEvidence ⟨2025,11,15⟩,
    some ⟨2025,11,17⟩,true,false,true,true,true,true,some ⟨2025,11,20⟩,false⟩
theorem new_evidence_at_ten_days :
    assessorEvidenceAllowed assessorExample = true ∧
    assessorEvidenceAllowed {assessorExample with informedOfValueAndEvidence := some ⟨2025,11,21⟩} = false ∧
    (CountyEqualization.exchange (exchangeAsFiled assessorExample)).timelyPapers = true := by decide +kernel

structure LocalHearing where
  firstClass : Bool
  newspaperPrinted : Bool
  rollDelivered : Bool
  noticeByRules : Bool
  independentEvidence : Bool
  determination : Date
  parcelDeterminations : List Nat
  writtenByStart : Bool
  reasonableCharge : Nat
  paidBeforeEnd : Nat
  abandonedAtClose : Bool
  prepared : Bool
  otherPartyRenewed : Bool
  otherPaid : Nat
  monthChanges : Bool
  enforceableLocalLandRestriction : Bool
  statementGranted : Bool
  remote : Bool
  deriving Repr, ToJson, FromJson
def localBoardRows (src : String) (x : LocalHearing) : Plan RegionalEffect :=
  match src with
  | "1601" => ⟨src,[regionalRow true "County board means equalizing supervisors or appeals board.",
    regionalRow x.firstClass "Clerk publishes meeting time in newspaper.",
    regionalRow (!x.firstClass && x.rollDelivered)
      (if x.newspaperPrinted then "Immediately publish protest period, place and meeting time in newspaper."
        else "Immediately give protest period, place and meeting time as supervisors direct.")]⟩
  | "1610.8" => ⟨src,[regionalRow x.noticeByRules "Assess escapes, correct quantity, amount and description, cancel improper or adjust individual assessments without opinion limit.",
    regionalRow true "Applicant establishes full value independently. Assessor records may be included." ++ parcelTest x.independentEvidence,
    regionalRow x.noticeByRules "Determine each appealed parcel's full value." ++
      x.parcelDeterminations.flatMap (regionalAmount x.noticeByRules)]⟩
  | "1611.5" =>
    let renewal := x.otherPartyRenewed && x.otherPaid≥x.reasonableCharge
    let (needed,refund) := CountyEqualization.requestFindings x.writtenByStart (x.paidBeforeEnd≥x.reasonableCharge)
      x.abandonedAtClose x.prepared renewal
    ⟨src,[regionalRow needed "Disclose findings on all material points and valuation methods." ++
      regionalAmount refund x.paidBeforeEnd ++
      regionalRow (needed && x.abandonedAtClose && renewal) "Oral or written renewer bears costs.",
      regionalRow true "Use weight of evidence, without limit from applicant's opinion.",
      regionalRow needed "Transmit findings with notice of transcript request deadline." ++
        dueOn needed (California.Statute.plusDays 60 x.determination)]⟩
  | "1614" =>
    let d := Procedure.months x.determination 1
    ⟨src,[regionalRow true "Record all orders and changes. Send preceding month's changes to auditor." ++
      dueOn x.monthChanges (nthMondayOnRoll d.year d.month 2), regionalRow true "More frequent transmission allowed.",
      regionalRow (!x.monthChanges) "No monthly statement required."]⟩
  | "1630" =>
    let granted := x.enforceableLocalLandRestriction && x.statementGranted
    ⟨src,[regionalRow x.enforceableLocalLandRestriction "Owner may request statement that governing body presently intends to preserve land restriction.",
      regionalRow x.enforceableLocalLandRestriction "Discretionary grant or denial." ++
        regionalAmount granted (min 1000 x.reasonableCharge),
      regionalRow granted "May present as restriction and valuation evidence.",regionalRow granted "Rebuttable presumption of continued restriction."]⟩
  | _ =>
    let active := x.determination.stamp ≥ 20200929 && (src == "1616" || CountyEqualization.active x.determination.year)
    ⟨src,[regionalRow active "Remote appearances, exchange, authentication, filing, service, interpreting and official recording permitted.",
      regionalRow (active && x.remote) "Comply with chapter and county rules under Article XIII section 16."]⟩
def renewedFindings : LocalHearing :=
  ⟨false,true,true,true,true,⟨2025,12,4⟩,[37000000,41000000],true,1500,1500,true,false,true,1500,true,true,true,true⟩
end TaxLaw.StateProcedureLaw
