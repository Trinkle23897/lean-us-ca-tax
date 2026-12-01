import TaxLaw.ReviewFederalBasics
import TaxLaw.AccessToDistrictCourt
import TaxLaw.JudicialRefundAndLevy

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (RapidProceeding hearing7429 heardPromptly InjuredOwner extra7426 injuredLot)
open TraderRights (Harm)

def reviewRequested (x : RapidProceeding) (throughDate : Date) :=
  x.administrative.actionOrStateNotice.stamp ≤ x.administrative.administrativeRequest.stamp &&
    x.administrative.administrativeRequest.stamp ≤ throughDate.stamp

def assessmentIssues (x : RapidProceeding) : Findings :=
  withFact "Notice, request and District of Columbia holiday calendar" (hearing7429 x) fun t =>
    let requested := reviewRequested x t.requestThrough
    let listed := !x.earlyLevy &&
      [BusinessCreditsLaw.ImmediateGround.termination,.jeopardy,.otherTax].contains x.action.kind
    let assess := requested && listed
    let political := !x.earlyLevy && x.action.kind == .political
    let suit := requested && t.timely && (x.earlyLevy || listed || political)
    [whenTrue assess (.duty "Secretary determines whether making the assessment was reasonable"),
     whenTrue assess (.duty "Secretary separately determines whether the amount assessed or demanded was appropriate"),
     whenTrue (requested && x.earlyLevy) (.duty "Secretary determines whether the early levy was reasonable"),
     whenTrue (requested && political)
       (.conflict "§6852 is listed in §7429(a)(1) and (g) but omitted from (a)(3)(A) and (b)(3)(A)"),
     whenTrue suit (.duty "In court the Secretary bears the burden as to reasonableness"),
     whenTrue (suit && !x.earlyLevy)
       (.duty "Secretary states basis of amount in writing. Taxpayer bears burden as to amount")]

def assessmentReview : Rule := follow "Assessment or levy and administrative and judicial dates"
  assessmentIssues heardPromptly

theorem levy_has_no_assessment_amount_issue :
    ((assessmentIssues heardPromptly).map judge)[1]? =
      some (.enacted (.duty "Secretary separately determines whether the amount assessed or demanded was appropriate")) ∧
    ((assessmentIssues {heardPromptly with earlyLevy := true}).map judge)[1]? = some .unmet :=
  by decide +kernel

def districtCalendar (last : Date) (legalHolidaysDC : List Date) : Option Date := do
  guard (last.valid && legalHolidaysDC.all Date.valid)
  Returns.following last legalHolidaysDC

def dcDeadlines : Rule := follow "Nominal last day and DC legal holiday calendar"
  (fun (last,holidays) => reportedDate "Valid nominal date and holiday calendar" (districtCalendar last holidays))
  ((⟨2025,5,24⟩ : Date),[⟨2025,5,26⟩])

theorem memorial_day_after_weekend :
    districtCalendar ⟨2025,5,24⟩ [⟨2025,5,26⟩] = some ⟨2025,5,27⟩ ∧
    districtCalendar ⟨2025,5,23⟩ [⟨2025,5,26⟩] = some ⟨2025,5,23⟩ := by decide +kernel

inductive DistrictBasis where
  | residence (district : String)
  | corporate (principalBusinessOfficeOrAgencyDistricts : List String)
    (districtReceivingReturn : Option String)
  deriving Repr, ToJson, FromJson

def venueList : DistrictBasis → List String
  | .residence x => [x]
  | .corporate [] ret => [ret.getD "District of Columbia"]
  | .corporate districts _ => districts

def reviewVenue : Rule := follow "Filing district and residence or corporate offices. No return uses null"
  (fun (x,d) =>
    let districts := venueList x
    if districts.contains "" || d.isEmpty then [give (.missing "Judicial district")]
    else [test "Proper initial district under 28 USC §1402(a)" (districts.contains d)])
  (DistrictBasis.corporate [] none,"District of Columbia")

theorem corporate_office_preempts_return_district (d : String) (ret : Option String) :
    venueList (.corporate [d] ret) = [d] ∧
    venueList (.corporate [] (some d)) = [d] ∧
    venueList (.corporate [] none) = ["District of Columbia"] := ⟨rfl,rfl,rfl⟩

/-- The award is an input, not the plaintiff's demand or the statutory cap. -/
structure FederalAward where
  finalMonetaryJudgmentAwardOrAuthorizedCompromise : Bool
  payableUsingAgencyAppropriation : Bool
  certifiedByTreasury : Bool
  principalCents : Nat
  authorizedInterestAndCostsCents : Nat
  deriving Repr, ToJson, FromJson

def fundEligible (x : FederalAward) :=
  x.finalMonetaryJudgmentAwardOrAuthorizedCompromise && !x.payableUsingAgencyAppropriation &&
    x.certifiedByTreasury

def fundTerms (taxCourtLitigation : Bool) (x : FederalAward) : Findings :=
  [whenTrue taxCourtLitigation (.duty "Pay Tax Court litigation costs in the same manner as district court costs"),
   give (.reference "31 USC 1304(a)"),
   test "Eligible for payment out of the Judgment Fund" (fundEligible x),
   whenTrue (fundEligible x) (.cents (x.principalCents + x.authorizedInterestAndCostsCents))]

def judgmentFund (taxCourtLitigation : Bool) : Rule :=
  follow "Award under this provision, alternative funding and Treasury certification"
    (fundTerms taxCourtLitigation) ⟨true,false,true,950000,5000⟩

theorem alternative_appropriation_precludes_payment (x : FederalAward)
    (h : x.payableUsingAgencyAppropriation) :
    fundEligible x = false := by simp [fundEligible,h]

def wrongfulLevy (x : InjuredOwner) : Findings :=
  withFact "Accrual, suit, exhaustion, finding of negligence or greater fault, direct loss and mitigation" x.harm fun h =>
    if !(h.accrues.valid && h.brought.valid && h.accrues.stamp ≤ h.brought.stamp) then
      [give (.missing "Valid accrual and filing dates in order")]
    else
      [give (.date (Procedure.months h.accrues 24)),
       test "§7433(d) two-year period" (Procedure.withinMonths h.accrues 24 h.brought),
       test "Court finds administrative remedies exhausted" h.courtFindsExhaustion,
       give (.cents (extra7426 x))]

def thirdPartyLoss : InjuredOwner :=
  let h : Harm := {TraderRights.damagesCase .irsCollectionNegligent with
    accrues := ⟨2023,9,15⟩, actualDirectEconomicCents := 400000,
    mitigatableOrCaliforniaJudicialReductionCents := 50000, courtAllowedCostCents := 10000}
  {injuredLot with harm := some h, overlappingAwardCents := 40000}

def levyDamages : Rule := follow "Third-party relief under §7426 and IRS misconduct damages"
  wrongfulLevy thirdPartyLoss

theorem two_year_window_and_no_double_recovery :
    extra7426 thirdPartyLoss = 320000 ∧
    extra7426 {thirdPartyLoss with
      harm := thirdPartyLoss.harm.map (fun h => {h with courtFindsExhaustion := false})} = 0 ∧
    extra7426 {thirdPartyLoss with
      harm := thirdPartyLoss.harm.map (fun h => {h with brought := ⟨2025,9,16⟩})} = 0 :=
  by decide +kernel

inductive ClaimSignature where
  | taxpayer | representative (permittedToPractice writtenPowerOfAttorney : Bool) | unsigned
  deriving Repr, ToJson, FromJson
def signedClaim : ClaimSignature → Bool
  | .taxpayer => true
  | .representative p w => p && w
  | .unsigned => false

structure LienClaim where
  writtenToDistrictDirectorAttentionSpecialProcedures : Bool
  currentResidenceDistrict : Bool
  lienNoticeFilingDistrict : Bool
  nameAddressContactAndTaxId : Bool
  lienCopyAvailable : Bool
  lienCopyAttached : Bool
  priorReleaseRequest : Bool
  copyOfRequest : Bool
  detailedGroundsAndAvailableEvidence : Bool
  injuriesAndAvailableEvidence : Bool
  amountIncludingForeseeableDamagesAndEvidence : Bool
  signature : ClaimSignature
  deriving Repr, ToJson, FromJson

def notice7432 (x : LienClaim) :=
  x.writtenToDistrictDirectorAttentionSpecialProcedures &&
  (x.currentResidenceDistrict || x.lienNoticeFilingDistrict) && x.nameAddressContactAndTaxId &&
  (!x.lienCopyAvailable || x.lienCopyAttached) && (!x.priorReleaseRequest || x.copyOfRequest) &&
  x.detailedGroundsAndAvailableEvidence && x.injuriesAndAvailableEvidence &&
  x.amountIncludingForeseeableDamagesAndEvidence && signedClaim x.signature

def lienExample : LienClaim :=
  ⟨true,false,true,true,false,false,true,true,true,true,true,.representative true true⟩

def lienNotice : Rule :=
  rule (fun f : Option LienClaim =>
    [give (.duty "Secretary prescribes reasonable procedures for notifying failure to release")] ++
    withFact "Delivery, contents and signature of written administrative claim" f fun x =>
      [test "Administrative claim counts as notice under 26 CFR 301.7432-1(g)" (notice7432 x)])
    (some lienExample)

theorem unavailable_copy_and_authority :
    notice7432 lienExample ∧
    notice7432 {lienExample with lienCopyAvailable := true} = false ∧
    notice7432 {lienExample with signature := .representative true false} = false := by decide +kernel

def paymentStatements :=
  ["6041(a)","6041(b)","6042(a)(1)","6044(a)(1)","6049(a)","6050A(a)",
    "6050N(a)","6051(d)","6050R","110(d)"]

structure PaymentStatement where
  requiredUnder : String
  statesAmountOfPaymentsToAnother : Bool
  deriving Repr, ToJson, FromJson

def in7434 (x : PaymentStatement) :=
  x.statesAmountOfPaymentsToAnother && paymentStatements.contains x.requiredUnder

def informationStatement : Rule := follow "Exact reporting subsection and statement of payment amount"
  (fun x => [test "§6724(d)(1)(A) statement within §7434(f)" (in7434 x)])
  ⟨"6051(d)",true⟩

theorem payment_statement_narrower_than_all_returns :
    in7434 ⟨"6051(d)",true⟩ ∧ in7434 ⟨"6045(a)",true⟩ = false ∧
    in7434 ⟨"6041(a)",false⟩ = false := by decide +kernel

end TaxLaw.ReviewFederal
