import TaxLaw.LevyProceeds
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
structure Advertised where
  promptRequiredNotices : Bool
  daysSincePublicNotice : Nat
  sameCountyOrSpecialOrder : Bool
  minimum : Nat
  highestBid : Option Nat
  ownerRequestedAllowedDays : Option Nat
  timelyAdverseInterestDeterminationAndNotice : Bool
def saleTerms (x : Advertised) :=
  (x.promptRequiredNotices && x.sameCountyOrSpecialOrder &&
      10≤x.daysSincePublicNotice && x.daysSincePublicNotice≤40,
   x.highestBid.filter (· ≥ x.minimum),
   if x.timelyAdverseInterestDeterminationAndNotice then none else x.ownerRequestedAllowedDays.map (max 60))
def auction : Article "US:6335" := ⟨onFacts saleTerms⟩
def perishable : Article "US:6336" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1)
    (fun (_foundPerishable,readilyLocated,paidAppraisedOrBondTimely) =>
      ("Appraise",readilyLocated,if paidAppraisedOrBondTimely then "Return" else "Prompt public sale"))⟩
structure PropertySale where
  cash : Proceeds
  day : Date
  daysLater : Nat
  real : Bool
  qualifiedRedeemer : Bool
  enoughReceivedByProperPersonToday : Bool
  certificateSurrendered : Bool
  lienHasPriorityOverClaim : Bool
  validPrivateSalePaidInFullOnSaleDayNoPriorRedemptionOrExtension : Bool
  deriving Repr,ToJson,FromJson
def within (x : PropertySale) := x.real && x.daysLater≤180 && x.qualifiedRedeemer
def priceCents (x : PropertySale) :=
  let n := x.cash.collectedExcludingRefusalPenalty*100
  n + Reciprocal.interestCents n [⟨x.daysLater,2000,false⟩]
def mustDeed (x : PropertySale) := x.real && x.daysLater>180 && x.certificateSurrendered
def conveyance (real deed certificate junior : Bool) :=
  let transfers := if real then deed else certificate
  (transfers, transfers && junior)
def redemption : Article "US:6337" :=
  ⟨onFacts (fun q : Sum Bool PropertySale =>
    match q with
    | .inl paidAllBeforeSale => (paidAllBeforeSale,none)
    | .inr x => (within x && x.enoughReceivedByProperPersonToday, if within x then some (priceCents x) else none))⟩
def paidAuction : Article "US:6338" :=
  ⟨direct PropertySale.validPrivateSalePaidInFullOnSaleDayNoPriorRedemptionOrExtension
    (fun x => ("Issue sale certificate",mustDeed x))⟩
def priorityOfSale : Article "US:6339" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (real,executedSubstantialCompliance,personalCertificate,usPriorToClaim) := q
    conveyance real executedSubstantialCompliance personalCertificate usPriorToClaim)⟩
theorem no_premature_deed (x : PropertySale) (w : within x) : mustDeed x = false := by
  simp [within] at w
  simp [mustDeed,show ¬ x.daysLater>180 by omega]
structure Outcome where
  proceeds : PaidFromSale
  nominalRedemptionEnd : Option Date
  priceTodayCents : Option Nat
  redeemedUnder6337b : Bool
  deedDueUponSurrenderToday : Bool
  releasesClaimIfInstrumentDeliveredNow : Bool
  deriving DecidableEq,Repr,ToJson
def realtySeizure (x : PropertySale) : Except String Outcome := do
  if !x.validPrivateSalePaidInFullOnSaleDayNoPriorRedemptionOrExtension || !x.day.valid2025 ||
    x.cash.collectedExcludingRefusalPenalty==0 || x.daysLater>365 then
    throw "Review extensions, dates, deferred price, tender and prior redemption."
  return ⟨distribute x.cash,if x.real then some (days 180 x.day) else none,
     if within x then some (priceCents x) else none, within x && x.enoughReceivedByProperPersonToday,
     mustDeed x,(conveyance x.real (mustDeed x) true x.lienHasPriorityOverClaim).2⟩
def purchased (real : Bool) (n : Nat) (proved : Bool) : PropertySale :=
  ⟨⟨190000,2100,0,87500,proved⟩,⟨2025,1,9⟩,n,real,true,true,n>180,true,true⟩
structure Reconsider where
  paidOrLimitations : Bool
  facilitatesCollection : Bool
  installment : Bool
  agreementContraryOrPriorityJeopardized : Bool
  determinedHardship : Bool
  excessValuePartialHarmless : Bool
  essentialBusinessEquipmentPreventsOperation : Bool
  wagesAgreedUncollectible : Bool
def mustRelease (x : Reconsider) :=
  x.paidOrLimitations || x.facilitatesCollection ||
    (x.installment && !x.agreementContraryOrPriorityJeopardized) ||
    x.determinedHardship || x.excessValuePartialHarmless || x.wagesAgreedUncollectible
def releaseLevy : Article "US:6343" :=
  ⟨onFacts (fun x : Reconsider =>
    (mustRelease x,x.essentialBusinessEquipmentPreventsOperation,x.wagesAgreedUncollectible))⟩
theorem agreement_does_not_block_hardship (x : Reconsider) (h : x.determinedHardship) :
    mustRelease x = true := by simp [mustRelease,h]
def distraint : Article "US:6344" :=
  ⟨Remedy.references ["6502(a)","6503(a)(1)","7804(c)","6807","7506"]⟩
end TaxLaw.DueProcess
