import TaxLaw.MarketEntries
import TaxLaw.DerivativeAssessment
import TaxLaw.AmericanOffer

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TransferTax where
  | income | estate | gift | liquidation | reorganization | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AppealOrigin where
  | none | audit | appeals | agreement | offer
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExemptionIssue where
  | none | charitable | foundation | operating
  deriving Repr, DecidableEq, ToJson, FromJson

deriving instance Repr, ToJson, FromJson for Disputes.Estate
deriving instance Repr, ToJson, FromJson for TraderRights.Closing

structure TransfereeReview where
  deadline : Disputes.Successive
  kind : TransferTax
  lawfulUnderlyingLiability : Nat
  notifiedFiduciary : Bool := false
  noticeTerminating : Bool := false
  servedLastAddress : Bool := true
  agreementOn : Option California.Date := none
  taxCourtPetitioner : Bool := false
  appliedForExamination : Bool := false
  deriving Repr, ToJson, FromJson
def isReceiver6901 (x : TransfereeReview) :=
  match x.deadline.kind with | .fiduciary _ _ => false | _ => true
def transferLiability6901 (x : TransfereeReview) :=
  let ordinary := x.kind == .income || x.kind == .estate || x.kind == .gift
  ordinary || (isReceiver6901 x && (x.kind == .liquidation || x.kind == .reorganization))
def longerLookback (x : TransfereeReview) :=
  if x.deadline.validWrittenAgreementEnd.isSome then
    ((x.agreementOn.map (fun t => civilDay t - civilDay x.deadline.rootExpiration)).getD 0)
  else 0
def derivativeExample : TransfereeReview :=
  {deadline := ⟨.initial,⟨2025,4,15⟩,false,none,none,0⟩, kind := .income, lawfulUnderlyingLiability := 50000,
   taxCourtPetitioner := true, appliedForExamination := true}
structure ExecutorDischarge where
  kind : TransferTax
  qualifiedInUS : Bool
  filing : Disputes.Estate
  deriving Repr, ToJson, FromJson
def dischargedOn (x : ExecutorDischarge) : Option California.Date := do
  guard (x.qualifiedInUS && (x.kind == .income || x.kind == .gift))
  let t := x.filing
  guard (t.qualifyingApplicationReceivedAfterFiling.valid &&
    t.liabilityNotice.all (fun d => d.valid && d.stamp ≥ t.qualifyingApplicationReceivedAfterFiling.stamp) &&
    t.noticedTaxPaid.all California.Date.valid)
  Disputes.executorRelease t
structure CompromiseTerms where
  offer : TraderRights.Offer
  tenderedCents : Nat
  paidUnderDealCents : Nat
  assessedTaxCents : Nat
  statutoryExtrasCents : Nat
  liabilityOnly : Bool
  regulatoryPaymentWaiver : Bool
  deriving Repr, ToJson, FromJson
def oicTerms (x : CompromiseTerms) :=
  let t := TraderRights.terms x.offer
  if x.regulatoryPaymentWaiver then
    {t with tenderCents := 0, subsequentDefaultMayBeWithdrawal := false}
  else t
def feeAdjusted (x : CompromiseTerms) :=
  x.offer.unpaidAssessmentAndAdditionsCents-(oicTerms x).feeCents
structure DisputeRoute where
  unresolvedAfter : AppealOrigin
  taxpayerRequests : Bool
  appealsRequests : Bool
  claimed501c : Bool
  adverse : ExemptionIssue
  conferenceRequested : Bool
  deriving Repr, ToJson, FromJson
def afterAttempt (x : DisputeRoute) :=
  x.unresolvedAfter != .none && x.unresolvedAfter != .audit
def mediationRequest (x : DisputeRoute) :=
  afterAttempt x && (x.taxpayerRequests || x.appealsRequests)
def jointArbitration (x : DisputeRoute) :=
  afterAttempt x && x.taxpayerRequests && x.appealsRequests
def adverse501 (x : DisputeRoute) :=
  x.claimed501c && x.adverse != .none
inductive DerivativeAndOffer where
  | liable (amount : Nat) (last : Option California.Date) (extraLookbackDays : Nat)
  | examine (burdenOnSecretary recordsAccess : Bool)
  | fiduciary (powersActive lastAddressSafe : Bool)
  | release (day : Option California.Date)
  | binding (yes : Bool)
  | settlement (terms : TraderRights.OfferResult) (afterFeeCents : Nat) (mayReturn noStatement : Bool)
  | appeal (earlyReferral mediation pilotArbitration exemptAppeal conference : Bool)
  deriving Repr, DecidableEq, ToJson
def unnotifiedExecutor : ExecutorDischarge := ⟨.gift,true,⟨⟨2025,3,10⟩,none,none⟩⟩
def payableOIC : CompromiseTerms := ⟨TraderRights.patient 0 5,360000,0,5000000,0,false,false⟩

def transfereePeriodsValue (x : TransfereeReview) : DerivativeAndOffer :=
  if transferLiability6901 x then
    .liable x.lawfulUnderlyingLiability (Disputes.latest true x.deadline) (longerLookback x)
  else .liable 0 none 0

def transfereeCourtValue (x : TransfereeReview) : DerivativeAndOffer :=
  let b := isReceiver6901 x && x.taxCourtPetitioner
  .examine b (b && x.appliedForExamination)

def actingFiduciaryValue (x : TransfereeReview) : DerivativeAndOffer :=
  let acting := x.notifiedFiduciary && !x.noticeTerminating
  .fiduciary acting (!acting && x.servedLastAddress)

def executorLiabilityValue (x : ExecutorDischarge) : DerivativeAndOffer :=
  .release (dischargedOn x)

def closingFederalValue (x : TraderRights.Closing) : DerivativeAndOffer :=
  .binding (TraderRights.conclusive x)

def compromiseFederalValue (x : CompromiseTerms) : DerivativeAndOffer :=
  .settlement (oicTerms x) (feeAdjusted x)
    (x.tenderedCents < (oicTerms x).tenderCents) x.liabilityOnly

def appealsProcessValue (x : DisputeRoute) : DerivativeAndOffer :=
  .appeal (x.unresolvedAfter == .audit && x.taxpayerRequests) (mediationRequest x)
    (jointArbitration x) (adverse501 x) (adverse501 x && x.conferenceRequested)


theorem beneficiary_timing :
    dischargedOn unnotifiedExecutor = some ⟨2025,12,10⟩ ∧
    dischargedOn {unnotifiedExecutor with filing := ⟨⟨2025,3,10⟩,some ⟨2025,12,9⟩,none⟩} = none :=
  by decide +kernel
theorem offer_fee_reduces_liability :
    feeAdjusted payableOIC = 4979500 ∧ (oicTerms payableOIC).tenderCents = 360000 :=
  by decide +kernel

def transfereePeriodsRows (x : TransfereeReview) : TradeRows :=
  let t := x.deadline
  let initialOrNext := isReceiver6901 x
  let tx := transferLiability6901 x
  let fid := x.notifiedFiduciary && !x.noticeTerminating
  let ok (b : Bool) := traceIf b "Applicable"
  let first := match t.kind with | .initial => true | _ => false
  let endDate := Disputes.latest true t
  let due (b : Bool) (q : Option California.Date) := dateIf (b && q.isSome) (q.getD t.rootExpiration)
  let amt (b : Bool) := valueIf b x.lawfulUnderlyingLiability

  [[amt tx],
   [ok (initialOrNext && tx)],
   [ok (initialOrNext && x.kind == .income)],
   [ok (initialOrNext && x.kind == .estate)],
   [ok (initialOrNext && x.kind == .gift)],
   [ok (initialOrNext && tx)],
   [amt (!initialOrNext && tx)],
   [amt (initialOrNext && (x.kind == .liquidation || x.kind == .reorganization))],
   [amt tx],
   [due tx endDate],
   [due (tx && first) endDate],
   [due (tx && initialOrNext && !first) endDate],
   [due (tx && initialOrNext && t.qualifyingSuitBeganBeforeExpiration) endDate],
   [due (tx && !initialOrNext) endDate],
   [due tx t.validWrittenAgreementEnd],
   [countIf tx (longerLookback x)],
   [dateIf tx t.rootExpiration],
   [countIf tx t.effectiveNonoverlappingSuspensionDays],
   [ok (!fid && x.servedLastAddress)],
   [ok initialOrNext],
   [checkIf tx "§7508"]]

def transfereeCourtRows (x : TransfereeReview) : TradeRows :=
  let initialOrNext := isReceiver6901 x

  [[traceIf (initialOrNext && x.taxCourtPetitioner) "Secretary proves derivative liability only"],
   [traceIf (initialOrNext && x.taxCourtPetitioner && x.appliedForExamination) "Preliminary examination. Court may subpoena necessary domestic records."]]

def actingFiduciaryRows (x : TransfereeReview) : TradeRows :=
  let fid := x.notifiedFiduciary && !x.noticeTerminating

  [[traceIf fid "Assume tax powers and duties. Collect from estate unless otherwise provided."],
   [checkIf (x.notifiedFiduciary || x.noticeTerminating) "Regulated notice"]]

def executorLiabilityRows (x : ExecutorDischarge) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let d := dischargedOn x

  [[dateIf d.isSome (d.getD x.filing.qualifyingApplicationReceivedAfterFiling), traceIf d.isSome "Entitled to written discharge"],
   [ok x.qualifiedInUS],
   [checkIf (x.kind == .estate) "§2204"]]

def closingFederalRows (x : TraderRights.Closing) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.writtenByProperAuthorityForPersonOrRepresentedEstate],
   [ok (TraderRights.conclusive x)],
   [traceIf (TraderRights.conclusive x) "No agency reopening or modification"],
   [traceIf (TraderRights.conclusive x) "Binding in proceedings"]]

def compromiseFederalRows (x : CompromiseTerms) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let q := x.offer
  let z := oicTerms x
  let writing := !q.referredToJustice && z.treasuryOpinionIfCompromisedBySecretary
  let lump := q.countOfPayments ≤ 5
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[traceIf true z.agency],
   [ok writing],
   [pay writing x.assessedTaxCents],
   [pay writing x.statutoryExtrasCents],
   [pay writing x.paidUnderDealCents],
   [traceIf (!q.referredToJustice && !writing) "Civil exception. Subject to quality review."],
   [pay lump z.tenderCents],
   [ok lump],
   [pay (!lump) z.tenderCents],
   [ok z.subsequentDefaultMayBeWithdrawal],
   [traceIf (x.tenderedCents > 0) "Taxpayer may designate application"],
   [pay true (feeAdjusted x)],
   [ok x.regulatoryPaymentWaiver],
   [pay z.individualWaiver z.feeCents, pay z.individualWaiver z.tenderCents],
   [checkIf true "Adequacy guidelines"],
   [checkIf true "National and local schedules, individualized basic living needs"],
   [checkIf true "National and local schedules, individualized basic living needs"],
   [traceIf z.individualWaiver "Amount alone insufficient for rejection"],
   [traceIf z.individualWaiver "Amount alone insufficient for rejection"],
   [ok x.liabilityOnly],
   [traceIf x.liabilityOnly "No rejection solely for missing IRS return file"],
   [traceIf x.liabilityOnly "No financial statement"],
   [ok (x.tenderedCents < z.tenderCents)],
   [traceIf (!q.entireOfferDisregardedUnder7122g) "Independent review before rejection"],
   [traceIf (!q.entireOfferDisregardedUnder7122g) "Independent review before rejection"],
   [traceIf (!q.entireOfferDisregardedUnder7122g) "Appeals after rejection"],
   [dateIf true z.nominalExtendedAnniversary, traceIf z.deemedAcceptedHere "Deemed accepted"],
   [traceIf q.entireOfferDisregardedUnder7122g "Disregarded portion without review"]]

def appealsProcessRows (x : DisputeRoute) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let m := mediationRequest x
  let a := jointArbitration x
  let e := adverse501 x

  [[ok (x.unresolvedAfter == .audit && x.taxpayerRequests)],
   [traceIf m "Nonbinding mediation"],
   [ok (m && x.unresolvedAfter == .appeals)],
   [ok (m && x.unresolvedAfter != .appeals)],
   [checkIf a "Binding arbitration pilot"],
   [ok (a && x.unresolvedAfter == .appeals)],
   [ok (a && x.unresolvedAfter != .appeals)],
   [traceIf e "Administrative appeal, including requested conference"],
   [ok e],
   [ok (e && x.adverse == .charitable)],
   [ok (e && x.adverse == .foundation)],
   [ok (e && x.adverse == .operating)]]

inductive SuccessorDisputesQuestion where
  | transfereePeriods (facts : TransfereeReview)
  | transfereeCourt (facts : TransfereeReview)
  | actingFiduciary (facts : TransfereeReview)
  | executorLiability (facts : ExecutorDischarge)
  | closingFederal (facts : TraderRights.Closing)
  | compromiseFederal (facts : CompromiseTerms)
  | appealsProcess (facts : DisputeRoute)
  deriving Repr, ToJson, FromJson

def successorDisputesPlan : SuccessorDisputesQuestion → Plan TradeEffect
  | .transfereePeriods x => ⟨"US:6901",transfereePeriodsRows x⟩
  | .transfereeCourt x => ⟨"US:6902",transfereeCourtRows x⟩
  | .actingFiduciary x => ⟨"US:6903",actingFiduciaryRows x⟩
  | .executorLiability x => ⟨"US:6905",executorLiabilityRows x⟩
  | .closingFederal x => ⟨"US:7121",closingFederalRows x⟩
  | .compromiseFederal x => ⟨"US:7122",compromiseFederalRows x⟩
  | .appealsProcess x => ⟨"US:7123",appealsProcessRows x⟩

abbrev successorDisputesRule := readPlan successorDisputesPlan
theorem successorDisputes_cases (k : String) (x : SuccessorDisputesQuestion) (v : Judgments TradeEffect) :
    resolve (successorDisputesRule k) x = some v ↔ permits (successorDisputesRule k) x v :=
  prescribed_effect _ _ _

def successorDisputesAnswer (x : SuccessorDisputesQuestion) :=
  some (match x with
    | .transfereePeriods q => transfereePeriodsValue q
    | .transfereeCourt q => transfereeCourtValue q
    | .actingFiduciary q => actingFiduciaryValue q
    | .executorLiability q => executorLiabilityValue q
    | .closingFederal q => closingFederalValue q
    | .compromiseFederal q => compromiseFederalValue q
    | .appealsProcess q => appealsProcessValue q)

def successorDisputesCalcRule (k : String) (x : SuccessorDisputesQuestion) : Option (Resolution DerivativeAndOffer) := do
  let ok : Bool := match x with
    | .transfereePeriods _ => k == "US:6901"
    | .transfereeCourt _ => k == "US:6902"
    | .actingFiduciary _ => k == "US:6903"
    | .executorLiability _ => k == "US:6905"
    | .closingFederal _ => k == "US:7121"
    | .compromiseFederal _ => k == "US:7122"
    | .appealsProcess _ => k == "US:7123"
  guard ok
  let r ← successorDisputesAnswer x
  return .onlyWhen true r r

theorem successorDisputesCalc_exact (k : String) (x : SuccessorDisputesQuestion) (r : DerivativeAndOffer) :
    resolve (successorDisputesCalcRule k) x = some r ↔ permits (successorDisputesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
