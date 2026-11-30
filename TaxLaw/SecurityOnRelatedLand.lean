import TaxLaw.SharedHousingInterests

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RelatedRealty where
  fiscal : Nat
  lienDate : Date
  assessment : Date
  debtorHasSecuredRealty : Bool
  onRealty : Bool
  sameCounty : Bool
  oppositeRealtyNotation : Bool
  otherOwnersEntry : Bool
  bonaFideBuyerOn : Option Date
  buyerHeldOrControlled : Bool
  requestedAndSupervisorsApproved : Bool
  sufficiencyCertificate : Option Date
  recorded : Option Date
  separateImprovementOnOwnerRealty2188_1 : Bool
  hydrocarbonLeaseSameOwnerAndAppurtenant : Bool
  assessorSufficientForAllAndSecures : Bool
  waterDistributionDifferentAssessee : Bool
  floatingHome229 : Bool
  possessionExemptLand218 : Bool
  delinquent : Option Date
  unpaidAtDefault : Bool
  unpaidAt1973Amendment : Bool
  localLimit : Nat
  originalTax : Nat
  unpaidWithCosts : Nat
  closed : List Date
  deriving Repr, ToJson, FromJson
def relatedRealtyRows (src : String) (p : RelatedRealty) : Plan RegionalEffect :=
  let date := p.lienDate
  let ok := paidByDate p.assessment (some date) && p.localLimit≤20000
  let lien := ok && !LevyAuthority.below p.localLimit p.originalTax
  let intervened := p.bonaFideBuyerOn.any (fun d => d.valid && date.stamp<d.stamp && d.stamp<p.assessment.stamp)
  let own := p.debtorHasSecuredRealty
  let onSite := lien && LevyAuthority.onPersonal own p.onRealty p.oppositeRealtyNotation intervened p.buyerHeldOrControlled
  let certified := p.requestedAndSupervisorsApproved && paidByDate date p.sufficiencyCertificate
  let filed := paidByDate date p.recorded && p.recorded.any (fun d => paidByDate d p.sufficiencyCertificate)
  let offSite := lien && p.fiscal≥1959 && own && p.sameCounty && !p.onRealty && certified && filed
  let floatingLien := onSite || offSite || (lien && p.separateImprovementOnOwnerRealty2188_1)
  let home := src=="2189.7"
  let applies := ok && (if home then p.floatingHome229 else if src=="2189.6" then p.waterDistributionDifferentAssessee else p.possessionExemptLand218)
  let noLand := applies && !(home && floatingLien)
  let unpaid := p.unpaidWithCosts>0
  let late := unpaid && p.delinquent.any Date.valid
  let transfer := fun b => regionalRow (b && unpaid && p.unpaidAtDefault) "Transfer tax, penalties and costs to unsecured roll." ++
    regionalAmount (b && unpaid && p.unpaidAtDefault) p.unpaidWithCosts
  let common := [regionalRow applies "Secured-roll entry." ++ regionalRow (applies && !home) "Note absence of lien on underlying land.",
    regionalRow (noLand && late) "May use unsecured collection procedures.",transfer noLand]
  let lease := lien && p.hydrocarbonLeaseSameOwnerAndAppurtenant && p.assessorSufficientForAllAndSecures
  let actual := Returns.following ⟨p.fiscal,12,10⟩ p.closed
  let rows := match src with
    | "2189" => [regionalRow onSite "Personal tax secured on owner's real property." ++
        regionalRow (ok && own && p.onRealty && intervened && !p.buyerHeldOrControlled) "Protect buyer. Enter unsecured roll.",
      regionalRow (ok && !p.oppositeRealtyNotation) "Tax valid. Collect as unsecured." ++
        regionalRow (ok && p.otherOwnersEntry) "Delay delinquency penalty to 5 p.m." ++
        startsOn (ok && p.otherOwnersEntry && actual.isSome) (actual.getD date)]
    | "2189.3" => [regionalRow offSite "Judgment lien effect and priority." ++ startsOn offSite date,parcelTest certified,parcelTest filed,
      regionalRow offSite "Current secured rates and due dates." ++ regionalRow (offSite && late) "Personal property subject to §§2951–2963.",
      parcelTest (p.fiscal≥1959)]
    | "2189.5" => [regionalRow lease "Leasehold secures appurtenant personal property or improvements." ++
      regionalRow (lease && late) "Suit allowed. All three assets subject to §§2951–2962 for three years." ++
      dueOn (lease && late) (Procedure.months (p.delinquent.getD date) 36),transfer lease,
      regionalRow (lease && p.unpaidAt1973Amendment) "May transfer old delinquency to current unsecured roll."]
    | "2189.7" => common ++ [regionalRow applies "Two installments permitted regardless of county election."]
    | _ => common
  ⟨src,rows⟩
def securedElsewhere : RelatedRealty :=
  ⟨2025,⟨2025,1,1⟩,⟨2025,5,20⟩,true,false,true,false,false,none,false,true,some ⟨2024,12,28⟩,some ⟨2024,12,31⟩,
    false,false,false,false,true,false,some ⟨2026,4,11⟩,true,false,12000,95000,104500,[]⟩

structure RecorderLien where
  certificate : LevyAuthority.Certificate
  lateUnsecured : Bool
  ownedInNameAndAssessedAtFiling : Bool
  laterAcquiredInName : Option Secured.Moment
  ownedAtExtension : Bool
  executionRequested : Bool
  recordingFeesByCounty : List Nat
  paid : Nat
  releaseRecordedEachCounty : Bool
  event : LevyAuthority.Event
  specialSatisfactionRequirement : Bool
  countyCityOrDistrict : Bool
  evidenceByRealOwnerOrAssessee : Bool
  collectorFoundErroneous : Bool
  deriving Repr, ToJson, FromJson
def paidRecorderTotal (p : RecorderLien) :=
  p.certificate.principal + p.certificate.interestPenalty + p.recordingFeesByCounty.sum
def releaseCertificate (p : RecorderLien) :=
  LevyAuthority.released (p.paid≥paidRecorderTotal p) (p.event==.canceled) p.releaseRecordedEachCounty
def recorderRows (src : String) (p : RecorderLien) : Plan RegionalEffect :=
  let c := p.certificate
  let reason := c.reason
  let eligible := LevyAuthority.recordable reason && c.principal>0 && c.localLimit≤20000 && !LevyAuthority.below c.localLimit c.principal
  let unsecured := match reason with | .unsecured .. => true | _ => false
  let entry := reason==.listedUnsecuredEntry || reason==.transferred
  let release := releaseCertificate p
  let status := (LevyAuthority.certificateOn {c with discharged := c.discharged || release}).toOption
  let covered := p.ownedInNameAndAssessedAtFiling || (!c.extensions.isEmpty && p.ownedAtExtension) ||
    p.laterAcquiredInName.any (fun d => momentOk d && d.value≥c.recorded.value && d.value≤c.asOf.value)
  let active := covered && status.any (·.activeAgainstSubject)
  let send := eligible && p.lateUnsecured && momentOk c.recorded
  let invalid := p.countyCityOrDistrict && p.evidenceByRealOwnerOrAssessee && p.collectorFoundErroneous
  let rows := match src with
    | "2191.3" => [parcelTest eligible,parcelTest (eligible && !entry),parcelTest (reason==.limitedPossessory),
      parcelTest (reason==.transitNoLand),parcelTest (reason==.separateImprovements),parcelTest (reason==.noFaultPlan),
      parcelTest (eligible && unsecured),parcelTest entry,
      regionalRow eligible "May record free in any county. State debt, assessee, last address, last four SSN digits if known and true compliance. Additional to §§2951 and 3003." ++
      regionalRow send "Recorder sends certificate details to last known address." ++ dueOn send (California.Statute.plusDays 30 c.recorded.day),
      regionalRow send "Prominently display statutory unsecured-property tax lien heading."]
    | "2191.4" => [regionalRow active "Judgment lien effect and priority on covered county property." ++
      regionalAmount active (c.principal+c.interestPenalty) ++ parcelTest (status.any (·.protectedAcquirer)),
      dueOn status.isSome ((status.map (·.expirationUnlessDischarged.day)).getD c.recorded.day) ++
      regionalRow (active && p.executionRequested) "Issue judgment execution. Civil Procedure sale rules." ++
      seek status.isNone "Verify chain of filings, ten-year periods, discharge and scope in each county."]
    | "2191.6" => [regionalRow release "Remove and discharge certificate lien subject to §2191.4.",
      regionalAmount (p.event != .canceled) (paidRecorderTotal p) ++
        regionalRow (p.event != .canceled && p.paid≥paidRecorderTotal p) "Send fee and certificate to each recorder for recording.",
      regionalRow (p.event==.canceled) "Record release without fee."]
    | "2194" => [regionalRow (!p.specialSatisfactionRequirement && LevyAuthority.ended p.event) "Judgment satisfied. Remove lien.",
      parcelTest (p.event==.paid || p.event==.canceled),parcelTest (p.event==.satisfiedBySale),
      regionalRow (p.event==.certificateSold) "Certificate sale preserves tax."]
    | _ => [regionalRow invalid "Collector or deputy signs and sends Removal of Invalid Lien with supporting facts.",
      regionalRow invalid "Record and mail original to owner.",parcelTest p.countyCityOrDistrict]
  ⟨src,rows⟩
def extendedLocalLien : RecorderLien :=
  ⟨⟨.transferred,5000,140000,28000,⟨⟨2015,3,20⟩,720⟩,[⟨⟨2025,3,20⟩,710⟩],⟨⟨2026,3,22⟩,710⟩,
    true,true,true,false,false,false,false⟩,true,true,none,true,false,[1700,1700],0,false,.certificateSold,false,true,true,true⟩
theorem certificate_requires_record (p : RecorderLien) :
    releaseCertificate {p with releaseRecordedEachCounty := false} = false := LevyAuthority.record_to_release _ _
end TaxLaw.StateProcedureLaw
