import TaxLaw.MarketEntries
import TaxLaw.TrustRecipients

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive FilingBody where
  | person | company | estate | misc | gatedTax
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FilingDistrict where
  | regulation | district | serviceCenter | treasury | permitted
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TreatyFile where
  | agreement | application | background | execution | confidentialExchange | outside
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AppealMedium where
  | letter | print | broadcast | phone | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TINAudience where
  | none | retail | wholesale | crop | reinsurer
  deriving Repr, DecidableEq, ToJson, FromJson

inductive IDDelivery where
  | irs | communityAgent | mail | mission | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure DistrictFacts where
  who : FilingBody
  noDistrict : Bool
  foreignAbode : Bool
  exclusion911 : Bool
  alien : Bool
  earlyAssessment : Bool
  delivered : Bool
  designatedCenter : Bool
  treasuryRequired : Bool
  allowedElsewhere : Bool
  deriving Repr, ToJson, FromJson

structure ConventionRequest where
  what : TreatyFile
  incomeOrTransfer : Bool
  otherTreaty : Bool
  entitled : Bool
  procedural : Bool
  emergency : Bool
  foreignSource : Bool
  writtenConsent : Bool
  noTaxpayer : Bool
  consultedSafe : Bool
  deriving Repr, ToJson, FromJson

structure PublishedStatistics where
  annual : Bool
  written : Bool
  specialApproved : Bool
  advocatePracticable : Bool
  identifies : Bool
  prescribedFee : Nat
  deriving Repr, ToJson, FromJson

structure CharityAppeal where
  medium : AppealMedium
  exempt : Bool
  political : Bool
  formerFiveYears : Bool
  grouped : Bool
  within170 : Bool
  religiousFraternityOnly : Bool
  exclusivelyEligible : Bool
  partlyPurchased : Bool
  intangibleReligiousOnly : Bool
  government : Bool
  normalReceipts : Nat
  personsInCampaign : Nat
  contributionCents : Nat
  valueCents : Nat
  deriving Repr, ToJson, FromJson

structure TreatyPosition where
  overrides : Bool
  returnRequired : Bool
  waived : Bool
  deriving Repr, ToJson, FromJson

structure PrisonReport where
  year : Nat
  inmates : Nat
  inUS : Bool
  additionalInformation : Bool
  deriving Repr, ToJson, FromJson

structure TaxNumberUse where
  prescribed : Bool := true
  requiredFiler : Bool := true
  regardingAnother : Bool := false
  ownTax : Bool := true
  beneficiaryTrustEstate : Bool := false
  prepared : Bool := false
  individualOrEstate : Bool := true
  ssnReplaced : Bool := false
  audience : TINAudience := .none
  authorizedMatch : Bool := false
  authorizedDisclosure : Bool := false
  sellerInterestDeducted : Bool := false
  sellerInterestReceived : Bool := false
  application : IDDelivery := .other
  abroad : Bool := false
  originalOrCertifiedFullProof : Bool := false
  issuedYear : Option Nat := none
  thirdIdleYear : Option (Date × Date) := none
  treatyOnly : Bool := false
  deriving Repr,ToJson,FromJson

def requiresSpecialDistrict (x : DistrictFacts) :=
  x.noDistrict || match x.who with
    | .person => x.foreignAbode || x.exclusion911 || x.alien || x.earlyAssessment
    | .company => x.alien || x.earlyAssessment
    | _ => false
def filingDistrict (x : DistrictFacts) : FilingDistrict :=
  if x.who == .misc || x.who == .gatedTax then .regulation
  else if x.treasuryRequired then .treasury else if x.allowedElsewhere then .permitted
  else if requiresSpecialDistrict x then .regulation
  else if x.delivered || !x.designatedCenter then .district else .serviceCenter
def protectedConventionFile (x : ConventionRequest) :=
  (x.incomeOrTransfer || x.otherTreaty) && x.what != .outside
def lawfullySharedTreaty (x : ConventionRequest) :=
  x.entitled || x.procedural ||
    (if x.emergency then !x.foreignSource || x.writtenConsent else x.noTaxpayer && x.consultedSafe)
def publishedStatistics (x : PublishedStatistics) :=
  !x.identifies && (x.annual || (x.written && x.specialApproved) || x.advocatePracticable)
def eligibleAppeal (x : CharityAppeal) :=
  x.within170 && (!x.religiousFraternityOnly || x.exclusivelyEligible)
def fundraisingPeriod (x : CharityAppeal) :=
  match x.medium with
  | .print | .broadcast => true
  | .letter | .phone => x.personsInCampaign > 10
  | .other => false
def requiredAppeal (x : CharityAppeal) :=
  x.medium != .other && ReturnsData.nonCharity
    ⟨x.exempt || x.political || x.formerFiveYears, eligibleAppeal x, x.normalReceipts,
     x.medium == .letter || x.medium == .phone, x.personsInCampaign⟩
def quidPayment (x : CharityAppeal) :=
  x.partlyPurchased && !x.intangibleReligiousOnly
def quidNotice (x : CharityAppeal) :=
  x.within170 && !x.government && quidPayment x && x.contributionCents > 7500
def fundraisingLetter : CharityAppeal :=
  ⟨.letter,false,true,false,false,false,false,false,true,false,false,110000,11,7700,4200⟩
def numbersToExchange (x : TaxNumberUse) :=
  x.prescribed && ((x.regardingAnother && !x.ownTax) || x.beneficiaryTrustEstate)
def applicationProofs (x : TaxNumberUse) :=
  x.originalOrCertifiedFullProof && x.application != .other && (x.abroad || x.application != .mission)
def oldNumberExpiry (issued : Nat) : Date :=
  ⟨if issued < 2008 then 2017 else if issued == 2008 then 2018
   else if issued ≤ 2010 then 2019 else 2020,1,1⟩
/-- The caller supplies the last year end and return due date of the first three qualifying idle years. -/
def statutoryIDExpiry (x : TaxNumberUse) : Option Date := do
  let issued ← x.issuedYear
  if issued < 2013 then
    let old := oldNumberExpiry issued
    if let some (ending,due) := x.thirdIdleYear then
      if ending.stamp > 20151218 && due.stamp < old.stamp then return due
    return old
  let (ending,due) ← x.thirdIdleYear
  guard (ending.year ≥ issued+2)
  some (California.Statute.plusDays 1 due)
def idExpirationExample : TaxNumberUse :=
  {issuedYear := some 2018, thirdIdleYear := some (⟨2025,12,31⟩,⟨2026,4,15⟩)}

inductive AdministrativeNotice where
  | whereTo (district : FilingDistrict)
  | barTreatyFile (barred : Bool)
  | statistics (provide : Bool) (fee : Nat)
  | identifying (own exchange preparer seller applicationReady : Bool) (expiration : Option Date)
  | contribution (statement : Bool) (excessCents : Option Nat)
  | treatyNotice (onReturn independent : Bool)
  | prison (deadline : Option Date) (people : Nat)
  deriving Repr,DecidableEq,ToJson

def filingDestinationValue (x : DistrictFacts) : AdministrativeNotice :=
  .whereTo (filingDistrict x)

def conventionSecrecyValue (x : ConventionRequest) : AdministrativeNotice :=
  .barTreatyFile (protectedConventionFile x && !lawfullySharedTreaty x)

def statisticsReleaseValue (x : PublishedStatistics) : AdministrativeNotice :=
  .statistics (publishedStatistics x)
    (if x.written && x.specialApproved && publishedStatistics x then x.prescribedFee else 0)

def identifierNoticeValue (x : TaxNumberUse) : AdministrativeNotice :=
  .identifying (x.prescribed && x.requiredFiler) (numbersToExchange x)
    (x.prescribed && x.prepared) (x.sellerInterestDeducted || x.sellerInterestReceived)
    (applicationProofs x) (statutoryIDExpiry x)

def appealNoticeValue (x : CharityAppeal) : AdministrativeNotice :=
  .contribution (requiredAppeal x) none

def overridingTreatyValue (x : TreatyPosition) : AdministrativeNotice :=
  .treatyNotice (x.overrides && !x.waived && x.returnRequired)
    (x.overrides && !x.waived && !x.returnRequired)

def purchasedContributionValue (x : CharityAppeal) : AdministrativeNotice :=
  .contribution (quidNotice x)
    (if quidNotice x then some (x.contributionCents-x.valueCents) else none)

def prisonListDueValue (x : PrisonReport) : AdministrativeNotice :=
  .prison (if x.year ≥ 2012 && x.inUS then some ⟨x.year,9,15⟩ else none)
    (if x.year ≥ 2012 && x.inUS then x.inmates else 0)

theorem letter_campaign_threshold :
    requiredAppeal fundraisingLetter ∧
    !requiredAppeal {fundraisingLetter with personsInCampaign := 10} ∧
    !requiredAppeal {fundraisingLetter with normalReceipts := 100000} := by decide +kernel
theorem mixed_gift_threshold :
    let gift := {fundraisingLetter with within170 := true, political := false}
    purchasedContributionValue gift = .contribution true (some 3500) ∧
    !quidNotice {gift with contributionCents := 7500} := by decide +kernel
theorem idle_identifier_deadline :
    statutoryIDExpiry idExpirationExample = some ⟨2026,4,16⟩ ∧
    statutoryIDExpiry {idExpirationExample with issuedYear := some 2010} = some ⟨2019,1,1⟩ := by decide +kernel
def filingDestinationRows (x : DistrictFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let p := x.who == .person
  let c := x.who == .company
  let a := x.who == .estate
  let d := filingDistrict x
  let q := requiresSpecialDistrict x

  [[traceIf (d == .regulation) "Secretary designates"],
   [ok (p || c || a)],
   [ok (p && !q)],
   [ok (p && d == .district)],
   [ok (p && d == .serviceCenter)],
   [ok (p && !q)],
   [ok (p && q)],
   [ok (p && x.noDistrict)],
   [ok (p && x.foreignAbode)],
   [ok (p && x.exclusion911)],
   [ok (p && x.alien)],
   [ok (p && x.earlyAssessment)],
   [ok (p && q)],
   [ok (c && !q)],
   [ok (c && d == .district)],
   [ok (c && d == .serviceCenter)],
   [ok (c && q)],
   [ok (c && x.noDistrict)],
   [ok (c && x.alien)],
   [ok (c && x.earlyAssessment)],
   [ok (c && q)],
   [ok (a && !q)],
   [ok (a && d == .district)],
   [ok (a && d == .serviceCenter)],
   [ok (a && q)],
   [ok (x.delivered && d == .district)],
   [ok (d == .treasury || d == .permitted)],
   [ok (x.who == .gatedTax)]]

def conventionSecrecyRows (x : ConventionRequest) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := protectedConventionFile x
  let b := lawfullySharedTreaty x

  [[traceIf (a && !b) "Confidential"],
   [ok (a && b)],
   [ok (a && x.entitled)],
   [ok (a && x.procedural)],
   [ok (a && x.emergency && (!x.foreignSource || x.writtenConsent))],
   [ok (a && !x.entitled && !x.procedural && !x.emergency && b)],
   [ok a],
   [ok a],
   [ok (a && x.what == .agreement)],
   [ok (a && x.what == .application)],
   [ok (a && x.what == .background)],
   [ok (a && x.what == .execution)],
   [ok (a && x.what == .confidentialExchange)],
   [ok a],
   [ok x.incomeOrTransfer],
   [ok x.otherTreaty],
   [checkIf (a && !b) "Sections 7213 and 7431"]]

def statisticsReleaseRows (x : PublishedStatistics) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok (x.annual && publishedStatistics x)],
   [val (x.written && x.specialApproved && publishedStatistics x) x.prescribedFee],
   [traceIf x.identifies "Disclosure prohibited"],
   [ok (x.advocatePracticable && publishedStatistics x)]]

def identifierNoticeRows (x : TaxNumberUse) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let y := x.issuedYear.getD 2013
  let older := y < 2013
  let u := x.audience == .retail || x.audience == .wholesale
  let h := x.audience == .crop || x.audience == .reinsurer

  List.flatten
    [[[ok x.prescribed],
      [ok (x.prescribed && x.requiredFiler)],
      [traceIf (numbersToExchange x) "Furnish and include other person's TIN"],
      [traceIf (numbersToExchange x) "Furnish and include other person's TIN"],
      [ok (x.prescribed && x.prepared)],
      [ok (x.individualOrEstate && !x.ssnReplaced)],
      [ok (x.ownTax && !x.beneficiaryTrustEstate)],
      [ok x.beneficiaryTrustEstate],
      [ok (x.application != .other)],
      [ok (x.individualOrEstate && !x.ssnReplaced)],
      [traceIf false "Deleted"],
      [ok u],
      [ok (u && x.authorizedMatch)],
      [traceIf u "Restricted EIN access"],
      [traceIf u "Restricted EIN access"],
      [checkIf (u && !x.authorizedDisclosure) "7213 applies"],
      [traceIf h "Restricted crop insurance records"],
      [traceIf h "Restricted crop insurance records"],
      [checkIf (h && !x.authorizedDisclosure) "7213 applies"],
      [ok x.sellerInterestDeducted],
      [ok x.sellerInterestReceived],
      [ok (x.sellerInterestDeducted || x.sellerInterestReceived)],
      [ok (x.sellerInterestDeducted || x.sellerInterestReceived)],
      [ok (applicationProofs x)],
      [ok (applicationProofs x && !x.abroad)],
      [ok (applicationProofs x && !x.abroad && x.application != .mail)],
      [ok (applicationProofs x && !x.abroad && x.application == .mail)],
      [ok (applicationProofs x && x.abroad)]],
     List.replicate 3 [ok (applicationProofs x)],
     [[day (if older then none else statutoryIDExpiry x)],
      [day (if older then statutoryIDExpiry x else none)],
      [dateIf older (oldNumberExpiry y)],
      [day (if older then statutoryIDExpiry x else none)],
      [dateIf older (oldNumberExpiry y)],
      [dateIf (older && y < 2008) (oldNumberExpiry y)],
      [dateIf (older && y == 2008) (oldNumberExpiry y)],
      [dateIf (older && (y == 2009 || y == 2010)) (oldNumberExpiry y)],
      [dateIf (older && y ≥ 2011) (oldNumberExpiry y)],
      [traceIf x.treatyOnly "Restrict use to treaty benefits"]]]

def appealNoticeRows (x : CharityAppeal) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[traceIf (requiredAppeal x) "Conspicuous nondeductibility statement"],
   [ok (!eligibleAppeal x && (x.exempt || x.political || x.formerFiveYears))],
   [ok x.exempt],
   [ok x.political],
   [ok x.formerFiveYears],
   [ok (x.normalReceipts ≤ 100000)],
   [val x.grouped x.normalReceipts],
   [ok (x.religiousFraternityOnly && x.exclusivelyEligible)],
   [ok (fundraisingPeriod x)],
   [ok (fundraisingPeriod x)],
   [ok (fundraisingPeriod x && (x.medium == .letter || x.medium == .print))],
   [ok (x.medium == .broadcast)],
   [ok (fundraisingPeriod x && x.medium == .phone)],
   [ok ((x.medium == .phone || x.medium == .letter) && x.personsInCampaign ≤ 10)]]

def overridingTreatyRows (x : TreatyPosition) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.overrides && !x.waived)],
   [ok (x.overrides && !x.waived && x.returnRequired)],
   [ok (x.overrides && !x.waived && !x.returnRequired)],
   [ok x.waived]]

def purchasedContributionRows (x : CharityAppeal) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[ok (quidNotice x)],
   [pay (quidNotice x) (x.contributionCents-x.valueCents)],
   [pay (quidNotice x) x.valueCents],
   [ok (quidPayment x)]]

def prisonListDueRows (x : PrisonReport) : TradeRows :=
  let a := x.year ≥ 2012 && x.inUS

  List.flatten
    [[[dateIf a ⟨x.year,9,15⟩]],
     List.replicate 10 [countIf a x.inmates],
     [[countIf (a && x.additionalInformation) x.inmates],
      [traceIf a "Prescribed electronic format"]]]

inductive AddressesAndNoticesQuestion where
  | filingDestination (facts : DistrictFacts)
  | conventionSecrecy (facts : ConventionRequest)
  | statisticsRelease (facts : PublishedStatistics)
  | identifierNotice (facts : TaxNumberUse)
  | appealNotice (facts : CharityAppeal)
  | overridingTreaty (facts : TreatyPosition)
  | purchasedContribution (facts : CharityAppeal)
  | prisonListDue (facts : PrisonReport)
  deriving Repr, ToJson, FromJson

def addressesAndNoticesPlan : AddressesAndNoticesQuestion → Plan TradeEffect
  | .filingDestination x => ⟨"US:6091",filingDestinationRows x⟩
  | .conventionSecrecy x => ⟨"US:6105",conventionSecrecyRows x⟩
  | .statisticsRelease x => ⟨"US:6108",statisticsReleaseRows x⟩
  | .identifierNotice x => ⟨"US:6109",identifierNoticeRows x⟩
  | .appealNotice x => ⟨"US:6113",appealNoticeRows x⟩
  | .overridingTreaty x => ⟨"US:6114",overridingTreatyRows x⟩
  | .purchasedContribution x => ⟨"US:6115",purchasedContributionRows x⟩
  | .prisonListDue x => ⟨"US:6116",prisonListDueRows x⟩

abbrev addressesAndNoticesRule := readPlan addressesAndNoticesPlan
theorem addressesAndNotices_cases (k : String) (x : AddressesAndNoticesQuestion) (v : Judgments TradeEffect) :
    resolve (addressesAndNoticesRule k) x = some v ↔ permits (addressesAndNoticesRule k) x v :=
  prescribed_effect _ _ _

def addressesAndNoticesAnswer (x : AddressesAndNoticesQuestion) :=
  some (match x with
    | .filingDestination q => filingDestinationValue q
    | .conventionSecrecy q => conventionSecrecyValue q
    | .statisticsRelease q => statisticsReleaseValue q
    | .identifierNotice q => identifierNoticeValue q
    | .appealNotice q => appealNoticeValue q
    | .overridingTreaty q => overridingTreatyValue q
    | .purchasedContribution q => purchasedContributionValue q
    | .prisonListDue q => prisonListDueValue q)

def addressesAndNoticesCalcRule (k : String) (x : AddressesAndNoticesQuestion) : Option (Resolution AdministrativeNotice) := do
  let ok : Bool := match x with
    | .filingDestination _ => k == "US:6091"
    | .conventionSecrecy _ => k == "US:6105"
    | .statisticsRelease _ => k == "US:6108"
    | .identifierNotice _ => k == "US:6109"
    | .appealNotice _ => k == "US:6113"
    | .overridingTreaty _ => k == "US:6114"
    | .purchasedContribution _ => k == "US:6115"
    | .prisonListDue _ => k == "US:6116"
  guard ok
  let r ← addressesAndNoticesAnswer x
  return .onlyWhen true r r

theorem addressesAndNoticesCalc_exact (k : String) (x : AddressesAndNoticesQuestion) (r : AdministrativeNotice) :
    resolve (addressesAndNoticesCalcRule k) x = some r ↔ permits (addressesAndNoticesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
