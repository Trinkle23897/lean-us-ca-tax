import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.WhenFranchisePowersCease

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)
open CompanyGroupLaw (BusinessForm classAndReach actual_registration)
open CompanyLife (Notice monthEnd)

/-- These three questions all depend on the statutory source of the
    debt. A bare failure to pay does not select a statutory clock. -/
inductive DefaultEvent where
  | ordinaryTax (yearEnd due : Date) (payableAtReturnDate : Bool) (balanceAtSix : Nat)
  | noticeAndDemand (due : Date) (balanceAtSix : Nat)
  | article7 (due : Date) (balanceAtSix : Nat)
  | unfiledRequiredPart11Return (due : Date)
  | exempt23775 (yearEnd : Date) (missing23772or23774 : Bool) (unpaid23703or23772 : Nat)
  deriving Repr,ToJson,FromJson

def exemptGround : DefaultEvent → Bool
  | .exempt23775 .. => true
  | _ => false

def validDefault : DefaultEvent → Bool
  | .ordinaryTax d t .. => d.valid && t.valid
  | .noticeAndDemand d _ | .article7 d _ | .exempt23775 d .. | .unfiledRequiredPart11Return d => d.valid

structure PowerRecord where
  actor : BusinessForm
  exemptCorporation : Bool
  event : DefaultEvent
  outstandingAtAction : Bool
  mailedPreliminaryIdentifiesLawAndDate : Option Notice
  onDay : Date
  afterSixPM : Bool
  nameTransmittedOnDay : Bool
  secretaryCertificateOfStatus : Bool
  businessDuringResultingPeriod : Bool
  incomeDuringResultingPeriod : Bool
  deriving Repr,ToJson,FromJson

def recordedPower (x : PowerRecord) :=
  validDefault x.event && x.onDay.valid && x.mailedPreliminaryIdentifiesLawAndDate.all
    (fun n => n.correctPreliminaryNoticeMailed.valid && n.dateCertain.valid)

def sixElapsed (x : PowerRecord) (d : Date) :=
  d.stamp < x.onDay.stamp || (d.stamp == x.onDay.stamp && x.afterSixPM)

def AfterSix (x : PowerRecord) (d : Date) :=
  d.stamp ≤ x.onDay.stamp ∧ (x.onDay.stamp = d.stamp → x.afterSixPM)

theorem eighteen_hundred (x : PowerRecord) (d : Date) : sixElapsed x d ↔ AfterSix x d := by
  simp [sixElapsed,AfterSix]
  grind

def defaultMature (x : PowerRecord) : Bool :=
  match x.event with
  | .ordinaryTax y d atReturn n =>
      n > 0 && (atReturn || d.stamp ≤ (CompanyGroupLaw.ninth y).stamp) && sixElapsed x (monthEnd y 12)
  | .noticeAndDemand d n | .article7 d n => n > 0 && sixElapsed x (monthEnd d 11)
  | .unfiledRequiredPart11Return d => x.onDay.stamp > d.stamp
  | .exempt23775 y missing n => (missing || n > 0) && x.onDay.stamp > (monthEnd y 12).stamp

def DefaultAtAction (x : PowerRecord) :=
  match x.event with
  | .ordinaryTax y d atReturn n =>
      AfterSix x (monthEnd y 12) ∧ (d.stamp ≤ (CompanyGroupLaw.ninth y).stamp ∨ atReturn) ∧ n ≠ 0
  | .noticeAndDemand d n | .article7 d n => AfterSix x (monthEnd d 11) ∧ n ≠ 0
  | .unfiledRequiredPart11Return d => d.stamp < x.onDay.stamp
  | .exempt23775 y missing n => (monthEnd y 12).stamp < x.onDay.stamp ∧ (n ≠ 0 ∨ missing)

theorem time_of_default (x : PowerRecord) : defaultMature x ↔ DefaultAtAction x := by
  cases h : x.event <;> simp [defaultMature,DefaultAtAction,h,eighteen_hundred] <;> grind

def actualName (f : BusinessForm) := f.domestic || f.actuallyRegisteredOrQualified

def taxpayerClass (x : PowerRecord) :=
  if exemptGround x.event then x.exemptCorporation && actualName x.actor else (classAndReach x.actor).2.2

def ArticleTaxpayer (f : BusinessForm) :=
  f.corporationTaxedUnderChapter ∨ f.describedAsLLCByOrganizingStatute ∨
    f.foreignEntityIdentifiedAsLLCByRegulation

def ReachesEntity (x : PowerRecord) :=
  (x.actor.actuallyRegisteredOrQualified ∨ x.actor.domestic) ∧
   ((exemptGround x.event ∧ x.exemptCorporation) ∨ (¬exemptGround x.event ∧ ArticleTaxpayer x.actor))

theorem registered_in_fact (x : PowerRecord) : taxpayerClass x ↔ ReachesEntity x := by
  have h := (actual_registration x.actor (classAndReach x.actor)).mp rfl
  simp [taxpayerClass,actualName,ReachesEntity,ArticleTaxpayer]
  grind

def preliminaryBy (d : Date) (o : Option Notice) :=
  o.any fun n => CompanyLife.timelyNotice n && n.dateCertain.stamp ≤ d.stamp

def NoticedBy (d : Date) (o : Option Notice) :=
  ∃ n, o = some n ∧ n.dateCertain.stamp ≤ d.stamp ∧
    60 ≤ civilDay n.dateCertain - civilDay n.correctPreliminaryNoticeMailed

theorem timely_mailing (d : Date) (o : Option Notice) : preliminaryBy d o ↔ NoticedBy d o := by
  cases o <;> simp [preliminaryBy,NoticedBy,CompanyLife.timelyNotice,Home.ordinal]
  omega

def referName (x : PowerRecord) :=
  x.outstandingAtAction && taxpayerClass x && defaultMature x &&
    preliminaryBy x.onDay x.mailedPreliminaryIdentifiesLawAndDate

def NameDue (x : PowerRecord) :=
  NoticedBy x.onDay x.mailedPreliminaryIdentifiesLawAndDate ∧ DefaultAtAction x ∧
    ReachesEntity x ∧ x.outstandingAtAction

theorem prior_notice_required (x : PowerRecord) : referName x ↔ NameDue x := by
  simp [NameDue,referName,timely_mailing,time_of_default,registered_in_fact]
  grind

structure EffectOfDefault where
  transmitNameToSecretary : Bool
  ineffectiveTransmission : Bool
  statusAtTransmission : CompanyLife.Status
  secretaryCertificatePrimaFacie : Bool
  canStillFileOrPerfectExemptApplication : Bool
  canAmendNameIncludingForeignStatement : Bool
  caRealtySaleTransferOrExchangeBarred : Bool
  businessOrIncomeTaxableUnderChapter2 : Bool
  deriving Repr,ToJson,DecidableEq

def onTransmission (x : PowerRecord) : EffectOfDefault :=
  let t := x.nameTransmittedOnDay && referName x
  let status := if !t then .noAction else if x.actor.domestic then .suspended x.onDay else .forfeited x.onDay
  ⟨referName x,x.nameTransmittedOnDay && !t,status,x.secretaryCertificateOfStatus,t && !exemptGround x.event,t,t,
    t && (classAndReach x.actor).1 && (x.businessDuringResultingPeriod || x.incomeDuringResultingPeriod)⟩

def RegistryEffects (x : PowerRecord) (v : EffectOfDefault) :=
  let effective := NameDue x ∧ x.nameTransmittedOnDay
  (v.transmitNameToSecretary ↔ NameDue x) ∧
  (v.ineffectiveTransmission ↔ x.nameTransmittedOnDay ∧ ¬NameDue x) ∧
  ((v.statusAtTransmission = .noAction ∧ ¬effective) ∨
   (v.statusAtTransmission = .suspended x.onDay ∧ effective ∧ x.actor.domestic) ∨
   (v.statusAtTransmission = .forfeited x.onDay ∧ effective ∧ ¬x.actor.domestic)) ∧
  v.secretaryCertificatePrimaFacie = x.secretaryCertificateOfStatus ∧
  (v.canStillFileOrPerfectExemptApplication ↔ ¬exemptGround x.event ∧ effective) ∧
  (v.canAmendNameIncludingForeignStatement ↔ effective) ∧
  (v.caRealtySaleTransferOrExchangeBarred ↔ effective) ∧
  (v.businessOrIncomeTaxableUnderChapter2 ↔ ArticleTaxpayer x.actor ∧ effective ∧
   (x.incomeDuringResultingPeriod ∨ x.businessDuringResultingPeriod))

theorem rights_during_default (x : PowerRecord) (v : EffectOfDefault) :
    onTransmission x = v ↔ RegistryEffects x v := by
  cases v
  have h := (actual_registration x.actor (classAndReach x.actor)).mp rfl
  simp [onTransmission,RegistryEffects,ArticleTaxpayer,←prior_notice_required]
  grind

def agencyAction (x : PowerRecord) :=
  if recordedPower x then some (onTransmission x) else none

theorem only_on_referral (x : PowerRecord) (v : EffectOfDefault) :
    agencyAction x = some v ↔
      recordedPower x ∧ RegistryEffects x v := by
  simp [agencyAction,rights_during_default]

def unpaidExample : PowerRecord :=
  ⟨⟨false,true,false,true,false,true⟩,false,
    .ordinaryTax ⟨2024,12,31⟩ ⟨2025,9,15⟩ false 2500,true,
    some ⟨⟨2025,11,1⟩,⟨2025,12,31⟩⟩,⟨2025,12,31⟩,true,true,true,false,true⟩

def charityDefault : PowerRecord :=
  {unpaidExample with
    actor := ⟨false,false,false,false,true,true⟩
    exemptCorporation := true
    event := .exempt23775 ⟨2024,11,30⟩ true 0}

def powersGap := "须核实欠缴、通知和呈送的有效日期"
def defaultRule := established powersGap only_on_referral unpaidExample
def lateReturnRule := established powersGap only_on_referral
  {unpaidExample with event := .unfiledRequiredPart11Return ⟨2025,4,15⟩}
def charityDefaultRule := established powersGap only_on_referral charityDefault
structure CorporateReach where
  taxpayer : Bool
  actualDomesticOrRegisteredTaxpayer : Bool
  organizationArticlesCountAndTaxIncludesLLCLevies : Bool
  llcTaxAndFeeSectionsIncludingFormer : List Nat
  deriving Repr, ToJson, DecidableEq

def powerScope (a : BusinessForm) : CorporateReach :=
  let r := classAndReach a
  ⟨r.1,r.2.2,r.2.1,if r.2.1 then [17941,17942,23091,23092] else []⟩

theorem corporate_reach (a : BusinessForm) (v : CorporateReach) :
    some (powerScope a) = some v ↔
    (v.taxpayer ↔ ArticleTaxpayer a) ∧
    (v.actualDomesticOrRegisteredTaxpayer ↔ v.taxpayer ∧ (a.domestic ∨ a.actuallyRegisteredOrQualified)) ∧
    (v.organizationArticlesCountAndTaxIncludesLLCLevies ↔
        a.foreignEntityIdentifiedAsLLCByRegulation ∨ a.describedAsLLCByOrganizingStatute) ∧
    v.llcTaxAndFeeSectionsIncludingFormer =
      (if v.organizationArticlesCountAndTaxIncludesLLCLevies then [17941,17942,23091,23092] else []) := by
  have h := (actual_registration a (classAndReach a)).mp rfl
  cases v
  simp [powerScope,ArticleTaxpayer]
  grind

def actualEntityRule := established "实体与登记" corporate_reach ⟨false,true,false,false,true,false⟩

theorem one_day_one_minute :
    referName unpaidExample ∧
    ¬referName {unpaidExample with afterSixPM := false} ∧
    ¬referName {unpaidExample with mailedPreliminaryIdentifiesLawAndDate := some ⟨⟨2025,11,2⟩,⟨2025,12,31⟩⟩} ∧
    (onTransmission {unpaidExample with
      mailedPreliminaryIdentifiesLawAndDate := some ⟨⟨2025,11,2⟩,⟨2025,12,31⟩⟩}).statusAtTransmission = .noAction ∧
    (onTransmission {charityDefault with actor := ⟨false,false,false,false,true,false⟩}).ineffectiveTransmission ∧
    (onTransmission {charityDefault with
      actor := {charityDefault.actor with corporationTaxedUnderChapter := true}}).businessOrIncomeTaxableUnderChapter2 := by
  decide +kernel
end TaxLaw.CheckCorporate
