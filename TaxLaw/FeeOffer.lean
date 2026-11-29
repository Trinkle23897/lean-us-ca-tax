import TaxLaw.RevenueOffense
namespace TaxLaw.TraderRights
open SourceReading Procedure Lean Merchants
structure Compete where
  whenMade : Nat
  through : Nat
  rejectionDay : Option Nat
  inWritingToUnitedStatesByPartyDesignatedAndSpecifiesLiability : Bool
  centsExInterest : Nat
  deriving Repr, FromJson, ToJson
structure CourtDates where
  firstProposedAllowingAppeals : Nat
  dateFirstSetForTrial : Nat
  trialBegan : Option Nat
  concludedBySettlement : Bool
  liabilityAmountAtIssue : Bool
  judgedCentsExInterest : Nat
  offersInChronologicalOrder : List Compete
  deriving Repr, ToJson, FromJson
def sufficientDays (d : CourtDates) (q : Compete) :=
  let last := q.whenMade+90
  min last (min (d.trialBegan.getD last) (q.rejectionDay.getD last))
def qualifies (d : CourtDates) (q : Compete) :=
  q.inWritingToUnitedStatesByPartyDesignatedAndSpecifiesLiability &&
   q.whenMade ≥ d.firstProposedAllowingAppeals && q.whenMade+30 ≤ d.dateFirstSetForTrial &&
   q.through ≥ sufficientDays d q && q.whenMade ≤ sufficientDays d q
def lastOffer (q : CourtDates) :=
  q.offersInChronologicalOrder.reverse.find? (qualifies q)
def byOffer (q : CourtDates) : Option Nat :=
  if q.concludedBySettlement || !q.liabilityAmountAtIssue then none
  else (lastOffer q).bind fun c =>
    if q.judgedCentsExInterest ≤ c.centsExInterest then some c.whenMade else none
theorem settlement_blocks_offer (q : CourtDates) (s : q.concludedBySettlement) :
    byOffer q = none := by simp [byOffer,s]
inductive TaxCase where
  | irs | ftb (officialIndexedCapCents : Nat) | sales
  deriving Repr, ToJson, FromJson, DecidableEq
def standardRate : TaxCase → Nat
  | .irs => 25000 | .ftb r => r | .sales => 7500
structure Session where
  eventDay : Nat
  hourlyCentsReasonableAndAdmissible : Nat
  wholeHours : Nat
  governmentAllocatedAndNotUnreasonablyProtracted : Bool
  otherPermittedLitigationCents : Nat
  deriving Repr, ToJson, FromJson
structure Party where
  jurisdiction : TaxCase
  statutoryProceedingAndVenue : Bool
  courtFindsRemediesExhausted : Bool
  sovereignOrCreditor : Bool
  declaratory : Bool
  prevailedOnAmountOrSignificantIssues : Bool
  governmentEstablishedSubstantialJustification : Bool
  taxpayerProvedUnjustified : Bool
  federal2412Requirements : Bool
  timing : CourtDates
  courtDeterminedSpecialHigherRateCents : Option Nat
  sessions : List Session
  costsDuring2025OnlyProofOfRatesAndAmounts : Bool
  deriving ToJson, FromJson, Repr
def courtOpen (p : Party) := p.statutoryProceedingAndVenue && p.courtFindsRemediesExhausted &&
  !p.sovereignOrCreditor && !(p.declaratory && p.jurisdiction == .sales) &&
  (p.jurisdiction != .irs || p.federal2412Requirements)
def conventional (p : Party) := p.prevailedOnAmountOrSignificantIssues &&
  if p.jurisdiction == .sales then p.taxpayerProvedUnjustified else !p.governmentEstablishedSubstantialJustification
def since (x : Party) : Option Nat :=
  if !courtOpen x then none
  else if conventional x then some 0
  else if x.jurisdiction == .irs then byOffer x.timing else none
def permittedItem (start rate : Nat) (i : Session) :=
  if i.governmentAllocatedAndNotUnreasonablyProtracted && i.eventDay ≥ start then
    min rate i.hourlyCentsReasonableAndAdmissible * i.wholeHours + i.otherPermittedLitigationCents else 0
structure Costs where
  fromDay : Option Nat
  ceilingPerHourCents : Nat
  discretionaryMaximumCents : Nat
  deriving Repr, DecidableEq, ToJson
def awardLimit (p : Party) : Costs :=
  let rate := p.courtDeterminedSpecialHigherRateCents.getD (standardRate p.jurisdiction)
  ⟨since p,rate,((since p).map fun d => (p.sessions.map (permittedItem d rate)).sum).getD 0⟩
def recoverFederal : Article "US:7430" :=
  ⟨direct (fun x => x.jurisdiction == .irs && x.costsDuring2025OnlyProofOfRatesAndAmounts) awardLimit⟩
def recoverSales : Article "CA:7156" := ⟨direct (fun x => x.jurisdiction == .sales) awardLimit⟩
def recoverIncome : Article "CA:19717" :=
  ⟨direct (fun x => match x.jurisdiction with | .ftb n => n > 0 | _ => false) awardLimit⟩
end TaxLaw.TraderRights
