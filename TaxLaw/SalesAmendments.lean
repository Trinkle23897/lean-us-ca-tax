import TaxLaw.SalesDuties
namespace TaxLaw.SalesAct
open SourceReading California Lean

-- §6052 concerns liability for sales tax; §6201.55 concerns
-- collecting use tax. §6052 expressly excepts insurers.
structure Digital where
  year : Nat
  remoteOrElectronic : Bool
  insurerArticleXIII28 : Bool
  thresholdCertifiedCents : Option Nat
  priorOnePairCents : Nat
  currentOnePairIncludingTransactionCents : Nat
  departmentGrantedEfficientWaiver : Bool
  applicationIncludingLocations : Bool
  furnishedLocationsToRetailer : Bool
  deemedOutside6010_5 : Bool
  reasonableAddressEffortProven : Bool

def threshold (p : Digital) :=
  if p.year ≤ 2031 then some 500000000 else p.thresholdCertifiedCents

-- CPI multiplier expressed as an index ratio, relative to 2026-10-01.
-- Confirm the Department's figure independently.
def candidateLimitDollars (year cpiThen now : Nat) : Option (Nat × Nat × Nat) :=
  if year < 2031 || (year-2031)%5 != 0 || cpiThen == 0 then none else
  some (year+1,year+5,1000000*((10*now+cpiThen)/(2*cpiThen)))

inductive Party where
  | inactive | requireReview | unaffected | buyerSelfAssessWithPermit | retailerAfterWaiver
  deriving DecidableEq

def remote (sales : Bool) (x : Digital) : Party :=
  if x.year < 2027 then .inactive
  else if !x.remoteOrElectronic || (sales && x.insurerArticleXIII28) then .unaffected
  else match threshold x with
  | none => .requireReview
  | some limit =>
    if x.currentOnePairIncludingTransactionCents ≤ limit &&
       (x.year < 2028 || x.priorOnePairCents ≤ limit) then .unaffected
    else if x.departmentGrantedEfficientWaiver then
      if x.applicationIncludingLocations && x.furnishedLocationsToRetailer then .retailerAfterWaiver
      else .requireReview
    else .buyerSelfAssessWithPermit

def shift (sales : Bool) := direct (fun x => x.year ≥ 2027) (fun x =>
   (remote sales x,"If shifted, self-pay including crossing transaction, Parts 1, 1.5 and applicable 1.6/1.7. Permit per §7051.3. If waived use supplied places of first use. Reindex by Oct. 1 of 2031 then every 5 years."))
def remoteSale : Article "CA:6052" := ⟨shift true⟩
def remoteUse : Article "CA:6201.55" := ⟨shift false⟩
def remoteEffort : Article "CA:6054" := ⟨direct (fun p : Digital => p.year ≥ 2027 &&
  p.remoteOrElectronic && p.deemedOutside6010_5 && p.reasonableAddressEffortProven)
  (fun _ => "Retailer relieved of sales liability or use collection.")⟩

theorem no_remote_2025 (x : Digital) (sales : Bool) (y : x.year = 2025) :
    remote sales x = .inactive := by simp [remote,y]

-- Lender-owned debt and later collections. When a replacement
-- election is made, it too must be retained and signed by both.
inductive Payee where
  | retailer | affiliate | lender
  deriving Repr, ToJson, FromJson, DecidableEq

structure Election where
  recognizedDirectHolderAffiliateOrAssignee : Bool
  retainedElectionBothSigned : Bool
  irrevocablyTransferred : Bool
  noDeductionClaimedOrAllowed : Bool
  electLender : Bool
  validClaim : Bool
  deriving Repr, ToJson, FromJson

structure Debt where
  claimed : Date
  writtenOff : Date
  worthlessIncomeReturnOrNonfilerGAAP : Bool
  retailerTaxReportedPaid : Option Date
  heldBy : Payee
  election : Option Election
  chargeOffBaseCents : Nat
  laterCollectionOnSameBaseCents : Nat
  originalRatePPM : Nat
  deriving Repr, ToJson, FromJson

def lenderElection (p : Debt) (e : Election) :=
  e.recognizedDirectHolderAffiliateOrAssignee && e.retainedElectionBothSigned &&
    e.irrevocablyTransferred && e.noDeductionClaimedOrAllowed && e.validClaim &&
    p.writtenOff.year < 2025 && p.claimed.year < 2028 &&
    p.retailerTaxReportedPaid.any (fun d => 2000 ≤ d.year && d.stamp ≤ p.claimed.stamp)

def claimant (p : Debt) : Option Payee :=
  if !p.worthlessIncomeReturnOrNonfilerGAAP || p.claimed.stamp < p.writtenOff.stamp then none else
  match p.heldBy with
  | .retailer => some .retailer
  | .affiliate => if p.claimed.year < 2025 then some .affiliate else none
  | .lender => p.election.bind fun e =>
      if lenderElection p e then some (if e.electLender then .lender else .retailer) else none

structure BadDebt where
  who : Option Payee
  unpaidTaxReliefCents : Nat
  claimBaseAlreadyPaidCents : Nat
  reliefOnPaidCents : Nat
  dueOnLaterCollectionCents : Nat
  lender6451 : Bool
  firstRetailReturnAfterCollection : Bool
  deriving ToJson, Repr, DecidableEq

def deduction (p : Debt) : BadDebt :=
  let who := claimant p
  let cost := if who.isSome then p.chargeOffBaseCents else 0
  let amount := ppm cost p.originalRatePPM
  let paid := p.retailerTaxReportedPaid.isSome
  let later := ppm (min cost p.laterCollectionOnSameBaseCents) p.originalRatePPM
  let bank := who == some .lender
  ⟨who,if paid then 0 else amount, if paid then cost else 0,if paid then amount else 0,
    later,bank && later > 0, !bank && later > 0⟩

def expiring := direct (fun p => p.claimed.year < 2028) deduction
def replacement := direct (fun p => p.claimed.year ≥ 2028) deduction
def saleOld : Article "CA:6055" := ⟨expiring⟩
def saleNew : Article "CA:6055" := ⟨replacement⟩
def useOld : Article "CA:6203.5" := ⟨expiring⟩
def useNew : Article "CA:6203.5" := ⟨replacement⟩

theorem lender_cutoff (p : Debt) (e : Election) (late : p.writtenOff.year ≥ 2025) :
    lenderElection p e = false := by simp [lenderElection,Nat.not_lt.mpr late]

theorem affiliate_claim_cutoff (p : Debt) (aff : p.heldBy = .affiliate)
    (d : p.claimed.year ≥ 2025) : claimant p = none := by
  simp [claimant,aff,Nat.not_lt.mpr d]

def debtClaim (p : Debt) : Except String BadDebt := do
  if !p.claimed.valid2025 || !p.writtenOff.valid || p.writtenOff.stamp > p.claimed.stamp ||
    p.retailerTaxReportedPaid.any (fun d => !d.valid || d.stamp > p.claimed.stamp) ||
    (p.heldBy != .lender && p.election.isSome) || p.chargeOffBaseCents < p.laterCollectionOnSameBaseCents ||
    p.originalRatePPM > 1000000 then
    throw "Verify bad debt ownership, dates, original tax and taxable share of subsequent recoveries"
  return deduction p

def lenderCase (dec : Bool) : Debt :=
  ⟨⟨2025,2,4⟩,if dec then ⟨2024,12,31⟩ else ⟨2025,1,1⟩,true,some ⟨2024,3,1⟩,
    .lender,some ⟨true,true,true,true,true,true⟩,1000000,100000,72500⟩

end TaxLaw.SalesAct
