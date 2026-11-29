import TaxLaw.DistrictCart
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
def invalidated : Article "CA:7267" :=
  ⟨asRule ⟨(fun finalAndSFEFA : Bool × Bool => finalAndSFEFA.1),Prod.snd,
    fun _ => "Transfer revenues needed including §6907 interest. Segregate. Apply chapter 4 to extent feasible.",
    fun _ => "Use collected tax revenues then SFUSD and SFCCD under original distribution method."⟩⟩
def repayInvalid : Article "CA:7275" :=
  ⟨direct (fun conformingUnconstitutionalFinalDate : Bool × Date => conformingUnconstitutionalFinalDate.1)
     (fun p => (California.Statute.plusDays 10 p.2,"Court orders deposit. Board administers impounded refunds."))⟩
def remedyBase (final : Date) := if civilDay final < civilDay ⟨1993,10,11⟩ then ⟨1993,10,11⟩ else final
def firstCredit (d : Date) := qNext (California.Statute.plusDays 120 (remedyBase d))
def notifiedCredit : Article "CA:7276" :=
  ⟨direct (fun finalDueEligibleOpenNotices : Date × Date × Bool =>
    finalDueEligibleOpenNotices.2.2 &&
      civilDay (firstCredit finalDueEligibleOpenNotices.1) ≤ civilDay finalDueEligibleOpenNotices.2.1)
    (fun _ => (7500,"Report full. Remit and collect no more than net. Properly credited amounts deemed paid."))⟩
structure CreditClaim where
  finalXIIIA4UnconstitutionalNonappealable : Date
  impoundedByBoard : Bool
  qualifyingBuyerPaidOrReimbursed : Bool
  aggregatePurchaseCents : Nat
  writtenGroundAndAllRequiredProofIncludingUsePeriods : Bool
  filed : Date
  deriving ToJson, Repr, FromJson
def openClaims (q : CreditClaim) := qNext (remedyBase q.finalXIIIA4UnconstitutionalNonappealable)
def lastFile (q : CreditClaim) := quarterEnd (months (openClaims q) 9)
def isClaim (q : CreditClaim) := q.impoundedByBoard && q.qualifyingBuyerPaidOrReimbursed &&
  q.aggregatePurchaseCents ≥ 500000 && q.writtenGroundAndAllRequiredProofIncludingUsePeriods &&
    civilDay (openClaims q) ≤ civilDay q.filed && civilDay q.filed ≤ civilDay (lastFile q)
def refundPurchase : Article "CA:7277" :=
  ⟨direct isClaim (fun _ => "Eligible claim with §6907 interest, subject to chapter limits")⟩
theorem below_floor (q : CreditClaim) (lt : q.aggregatePurchaseCents < 500000) :
    isClaim q = false := by simp [isClaim,Nat.not_le.mpr lt]
def availableInvalid : Article "CA:7279" :=
  ⟨onFacts (fun impoundEarnedPriorReserveAdmin : Nat × Nat × Nat × Nat × Nat =>
    let (fund,earned,prior,reserve,permittedDeducted) := impoundEarnedPriorReserveAdmin
    fund+earned-prior-reserve-permittedDeducted)⟩
def planEvidence : Article "CA:7279.5" :=
  ⟨onFacts (fun courtFindsCompliance : Bool =>
    ("Board may file chapter. Judicial notice required.",
    if courtFindsCompliance then some "Order beneficiary fees and costs from levy plus earned interest" else none))⟩
def judicialReview : Article "CA:7279.6" :=
  ⟨direct (fun arbitraryAndCapriciousImplementation : Bool => arbitraryAndCapriciousImplementation)
    (fun _ => "Reviewable by writ")⟩
end TaxLaw.Local
