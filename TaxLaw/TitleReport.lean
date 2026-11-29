import TaxLaw.Control
namespace TaxLaw.Title
open California Lean SourceReading

-- Nonnegative elapsed days after holidays, filing conventions and
-- any extensions, established for the particular office.
inductive FiledBy where
  | transferee | officer | managerOrPartner | agentOrEmployeeInWriting | other
  deriving Repr, ToJson, FromJson, DecidableEq

def validSigner (entity : Option Entity) (signer : FiledBy) : Bool :=
  match entity with
  | none => signer == .transferee
  | some e => signer == .officer || signer == .agentOrEmployeeInWriting ||
      (e != .corporation && signer == .managerOrPartner)

structure OrdinaryFiling where
  localCountyAssessedChangeAndTransfereeLocal : Bool
  interestInRealtyPassesAtDeath : Bool
  probate : Bool
  byTrust : Bool
  recordedWithStatement : Bool
  attachedToDeed : Bool
  signer : FiledBy
  entity : Option Entity
  properUSPostmarkOrCourierCertification : Option Date

inductive Deadline where
  | representativeByInventoryAndAppraisal | trusteeIn150Days | transfereeIn150Days
  | atRecording | assessorBy90Days | none
  deriving DecidableEq

def whenOrdinary (s : OrdinaryFiling) : Deadline :=
  if s.interestInRealtyPassesAtDeath then
    if s.probate then .representativeByInventoryAndAppraisal
    else if s.byTrust then .trusteeIn150Days else .transfereeIn150Days
  else if !s.localCountyAssessedChangeAndTransfereeLocal then .none
  else if s.recordedWithStatement then .atRecording else .assessorBy90Days

def contents := "Only assessment-relevant questions. Include description, parties, acquisition date, consideration including noncash, and terms."
def notice := "Important Notice prescribed text, bold title ≥12 pt and body ≥8 pt. No liability, suit or duty merely for preparation assistance."

def ordinaryNotice : Article "CA:480" :=
  ⟨direct (fun _ => true) (fun s : OrdinaryFiling =>
    (whenOrdinary s,validSigner s.entity s.signer,s.properUSPostmarkOrCourierCertification,
    [contents,notice,"Each applicable county. BOE to consult CAA. Recorder cannot deny or delay and must promptly transmit original or copy with §255.7 documents.",
     if s.attachedToDeed then "May omit notice, declaration and duplicate information supplied by recorded deed."
     else "Give notice including §69.5 and declare true under penalty of perjury."] ))⟩

def earlier (a b : Option Date) : Option Date :=
  match a,b with
  | some x, some y => some (if x.stamp ≤ y.stamp then x else y)
  | none, x | x, none => x

structure Filing where
  change : Option Date
  writtenBOERequest : Option Date
  filerType : Option Entity
  signer : FiledBy
  effectivelyFiled : Option Date
  withBOE : Bool
  perjuryAndComplete : Bool
  deriving ToJson, FromJson, Repr

def clock (x : Filing) := earlier x.change x.writtenBOERequest

def within90 (s : Filing) :=
  (clock s).any fun a => s.effectivelyFiled.any fun b =>
    a.stamp ≤ b.stamp && Home.ordinal b ≤ Home.ordinal a + 90 &&
    s.withBOE && s.perjuryAndComplete && validSigner s.filerType s.signer

def statement (buyer : Bool) :=
  direct (fun (_ : Filing) => true) (fun x => (clock x,within90 x,
    ["BOE or assessor may inspect. Make records available to BOE on request during normal business hours.",
    if buyer then "Acquirer on §64(c)" else "Entity on §64(d)",
    "File at Sacramento BOE in 90 days, including on written request without change. Declare under penalty of perjury. Officer or properly authorized signer. All counties, property, parties, date and relevant BOE data after CAA consultation.", notice]))

def acquiring : Article "CA:480.1" := ⟨statement true⟩
def owned : Article "CA:480.2" := ⟨statement false⟩

theorem county_alone (x : Filing) : within90 {x with withBOE := false} = false := by
  simp [within90]

structure Preliminary where
  day : Date
  simultaneousIntermediateConsecutiveRecording : Bool
  prescribedTrusteeForeclosureDeed : Bool
  taxDefaultPurchaser3716or3811 : Bool
  presentedForRecording : Bool
  noConcurrentReport : Bool
  filedBy : FiledBy
  bestKnowledgeTrueCorrectComplete : Bool
  feeTendered : Bool

def preliminary (s : Preliminary) :=
  let exempt := s.simultaneousIntermediateConsecutiveRecording || s.prescribedTrusteeForeclosureDeed ||
     s.taxDefaultPurchaser3716or3811
  let amount := if !exempt && s.day.stamp ≥ 19850701 && s.presentedForRecording && s.noConcurrentReport then 20 else 0
  let signed := (s.filedBy == .transferee || s.filedBy == .officer) && s.bestKnowledgeTrueCorrectComplete
  (amount,exempt,signed,s.feeTendered || exempt)

def preFile : Article "CA:480.3" :=
  ⟨direct (fun _ => true) (fun s => (preliminary s,
    "Assessor and recorder provide free form on request. Complete, may file concurrently. Fee permissive. Tender bars delay. Existing information powers retained."))⟩

def reportForm : Article "CA:480.4" := ⟨direct (fun b : Bool => b)
  (fun _ => (contents,"BOE prescribes uniform report after consulting CAA and interested parties."))⟩

def leaseFields := "Owner and holders, addresses, interests, transaction type and date, description, consideration and terms including options. Sublease or assignment also original and remaining term and underlying consideration."

def taxExemptLand : Article "CA:480.5" := ⟨direct (fun p : Bool × Bool × Bool =>
   p.1 && p.2.1 && p.2.2) (fun _ =>
    (60,"In electing county owner of exempt land to report creation, renewal, sublease or assignment conveying use to assessor.",leaseFields))⟩

def governmentLand : Article "CA:480.6" :=
  ⟨direct (fun p : Bool × Date => p.1) (fun (_,lien) =>
    ({ISO.afterMonths lien 1 with day := 15},
    "Government fee owner with taxable possessory interests files ordinary renewal reports or annual usage report. Holder need not file for renewal. No penalty or interest on holder for government default.",leaseFields))⟩

structure LifeTransfer where
  day : Date
  toOrFromDomestic10506OrForeignEquivalent : Bool
  signedBy : FiledBy
  completeInPersonOrProperPrepaidMail : Bool
  elapsedDays : Option Nat

def insurerPenalty (s : LifeTransfer) :=
  if validSigner (some .corporation) s.signedBy && s.completeInPersonOrProperPrepaidMail &&
     s.elapsedDays.any (· ≤ 45) then 0 else 1000

def insurerStatement : Article "CA:480.7" :=
  ⟨direct (fun x : LifeTransfer => x.day.stamp ≥ 19960101 && x.toOrFromDomestic10506OrForeignEquivalent)
    (fun p => (insurerPenalty p,"Additional signed county assessor statement under penalty of perjury including account, parties, date, value, contact and BOE requirements after CAA consultation. Relevant data only. Penalty is additional."))⟩

def insurerEvidence : Article "CA:487" :=
  ⟨direct (fun b : Bool => b) (fun _ => "On completing approved §10506 realty transaction file certified application copy with county assessor.")⟩

structure Development where
  residentialComplexEligibleDwellingsWithoutRecordedDeeds : Bool
  writtenRequest : Option Date
  filed : Bool
  individualRequestsSent : Bool
  unitsFailingToRespond : Nat

def followingFebruary (d : Date) : Date := ⟨if d.month = 1 then d.year else d.year+1,2,1⟩

def cooperativeReport : Article "CA:480.8" := ⟨direct (fun x : Development =>
  x.residentialComplexEligibleDwellingsWithoutRecordedDeeds && x.writtenRequest.isSome)
  (fun x => (x.writtenRequest.map followingFebruary, !x.filed,
    if !x.filed && x.individualRequestsSent then x.unitsFailingToRespond else 0,
    "Annually thereafter by Feb 1. Owners and addresses, situs/unit, acquisition date/price, certificate unless previously supplied. May ask individuals after failure. Tell nonowners to forward. §482(a) per defaulting unit."))⟩

def confidentiality : Article "CA:481" := ⟨direct (fun _ => true) (fun permitted408 : Bool =>
    ("Requests and statement data confidential. Authorized recipients hold both forms secret. Nonpublic.",permitted408))⟩
def inquiry : Article "CA:484" := ⟨direct (fun b : Bool => b)
  (fun _ => "Assessor may use §441 et seq. to obtain necessary change information, except §463 penalty.")⟩
def nonresponse : Article "CA:485" := ⟨direct (fun p : Bool × Bool => p.1 && p.2)
  (fun _ => "After assessor's written request and §480 failure, estimate from available information and promptly assess.")⟩
def successor : Article "CA:482.1" := ⟨direct (fun missed480b : Bool => missed480b)
  (fun _ => "Successor in interest subject to applicable §482 penalty.")⟩

-- Amount in tenths of cents, exact. Tax base has already been
-- prorated for §482(d)(1). Do not cumulate (a) and (b).
def penalty10ths (entity homeowner willful : Bool) (taxCents : Nat) :=
  if entity then taxCents else
    let amount := max 100000 taxCents
    if willful then amount else min amount (if homeowner then 5000000 else 20000000)

structure Failure where
  entityReport480_1or2 : Bool
  over90AfterApplicableRequestOrEntityEvent : Bool
  incompleteDespiteSecondRequest : Bool
  previouslyAssessedForThisTransfer : Bool
  taxesOnNewBaseOrCurrentIfUnchangedProratedCents : Nat
  eligibleHomeowner : Bool
  willful : Bool
  interveningPurchaserOrLienForValue : Bool

inductive Demand where
  | none | mayAdd (tenthsOfCent : Nat) | mustAdd (tenthsOfCent : Nat)
  deriving DecidableEq

def addOnce (x : Failure) : Demand :=
  let n := penalty10ths x.entityReport480_1or2 x.eligibleHomeowner x.willful
      x.taxesOnNewBaseOrCurrentIfUnchangedProratedCents
  if x.previouslyAssessedForThisTransfer then .none
  else if x.over90AfterApplicableRequestOrEntityEvent then .mustAdd n
  else if x.incompleteDespiteSecondRequest then .mayAdd n else .none

def penalties : Article "CA:482" :=
  ⟨direct (fun _ => true) (fun p : Failure => (addOnce p,
    if p.interveningPurchaserOrLienForValue then "Unsecured roll under defaulting transferee"
    else "Jan through June may use unsecured or roll being prepared. Current roll after Jan 1 needs collector approval.",
    "Ordinary clock requires mailed request. Entity clock starts with earlier written request or change. Special assessment, same delinquency charges, unsecured §2191.3 certificate permitted. Mail identifying request or penalty notice to updated address, then instrument or preliminary report, else reasonably known address."))⟩

theorem one_transfer_one_penalty (x : Failure) :
    addOnce {x with previouslyAssessedForThisTransfer := true} = .none := rfl

theorem no_entity_cap (n : Nat) (h w : Bool) : penalty10ths true h w n = n ∧
    penalty10ths false true false n ≤ 5000000 := by
  simp [penalty10ths]; omega

structure Appeal where
  entityPenalty : Bool
  countyAutomaticAbatementResolution : Bool
  completeFiledWithProperOffice : Bool
  filedWithin60OfNotice : Bool
  writtenAppealWithin60OfNotice : Bool
  boardAcceptsCauseBeyondControlCareWithoutWillfulNeglect : Bool
  assessorFoundErroneousBasisForBoardRequest : Bool
  notifiedBOEAndAssessorWithin60 : Bool

inductive Relief where | none | must | may
  deriving DecidableEq

def abate (p : Appeal) : Relief :=
  if p.entityPenalty && p.assessorFoundErroneousBasisForBoardRequest && p.notifiedBOEAndAssessorWithin60 then .must
  else if !p.completeFiledWithProperOffice then .none
  else if !p.entityPenalty && p.countyAutomaticAbatementResolution then
    if p.filedWithin60OfNotice then .must else .none
  else if p.writtenAppealWithin60OfNotice && p.boardAcceptsCauseBeyondControlCareWithoutWillfulNeglect then .may
  else .none

def abatement : Article "CA:483" :=
  ⟨direct (fun _ => true) (fun p => (abate p,"If abated, cancel or refund as erroneously charged or collected."))⟩

theorem county_rule_is_local (p : Appeal) (entity : p.entityPenalty) :
    abate {p with countyAutomaticAbatementResolution := true} = abate p := by simp [abate,entity]

end TaxLaw.Title
