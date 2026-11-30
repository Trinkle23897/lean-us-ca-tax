import TaxLaw.MarketEntries
import TaxLaw.HomeownersAndCommonProperty
import TaxLaw.TypesOfPoliticalFunds
import TaxLaw.ElectionsAndPublicTreasury
import TaxLaw.ElectionContinuityForS
import TaxLaw.RedemptionPlan

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure CampaignDate where
  year : Nat
  period : Nat
  scheduledElection : Bool
  scheduledGeneral : Bool
  monthly : Bool
  electionTransaction : Bool
  general : Bool
  ballot : Option California.Date
  deriving Repr, ToJson, FromJson

structure LocalDisclosure where
  onlyLocal : Bool
  publicMandate : Bool
  reportsPublic : Bool
  compliantOrCorrected : Bool
  federalControl : Bool
  solicitationExceptUnsolicitedTrivial : Bool
  federalDirectsDisbursements : Bool
  spendingMinimum : Nat
  donorMinimum : Nat
  deriving Repr, ToJson, FromJson

structure CampaignReports where
  calendar : CampaignDate
  status : EntityIncomeLaw.CommitteeNotice
  stateFiling : Option LocalDisclosure
  active : Bool
  independentExpense : Bool
  expenditure : Bool
  previousReport : Bool
  includedCorrectly : Bool
  reliefForCause : Bool
  principalCommittee : Bool
  payeeAnnual : Nat
  undisclosed : Nat
  waivedCents : Nat
  submittedHour : Option Nat
  deriving Repr, ToJson, FromJson

def localReporting (s : LocalDisclosure) :=
  s.onlyLocal && s.publicMandate && s.reportsPublic && s.compliantOrCorrected &&
    !s.federalControl && !s.solicitationExceptUnsolicitedTrivial && !s.federalDirectsDisbursements &&
    s.spendingMinimum ≤ 800 && s.donorMinimum ≤ 500

def regularDisclosure (r : CampaignDate) : Option California.Date := do
  let p := r.period
  let y := r.year
  if r.monthly then
    guard (p > 0 && p ≤ 12 && !(r.scheduledGeneral && (p == 10 || p == 11)))
    if p == 12 then return ⟨y+1,1,if r.scheduledGeneral then 31 else 20⟩
    return ⟨y,p+1,20⟩
  if r.scheduledElection then
    guard (p > 0 && p ≤ 4)
    return if p == 4 then ⟨y+1,1,31⟩ else ⟨y,3*p+1,15⟩
  guard (p == 1 || p == 2)
  return if p == 1 then ⟨y,7,31⟩ else ⟨y+1,1,31⟩

def priorBallot (n : Nat) (d : California.Date) :=
  (List.range n).foldl (fun y _ => OwnerRedemption.dayBefore y) d

structure FiledCampaign where
  qualifiedLocal : Bool
  required : Bool
  disclose : Bool
  regularDue : Option California.Date
  preCutoff : Option California.Date
  preDue : Option California.Date
  postalDay : Option California.Date
  postCutoff : Option California.Date
  postDue : Option California.Date
  publicationHour : Option Nat
  penaltyCents : Nat
  deriving Repr, DecidableEq, ToJson

def committeeReport (s : CampaignReports) : FiledCampaign :=
  let eligible := s.stateFiling.any localReporting
  let file := s.active && EntityIncomeLaw.subject527i s.status && !eligible
  let r := s.calendar
  let pre := if file && (if r.monthly then r.scheduledGeneral && r.general
    else r.scheduledElection && r.electionTransaction) then r.ballot else none
  let post := if file && r.general && (if r.monthly then r.scheduledGeneral else r.scheduledElection)
    then r.ballot else none
  let disclose := file && !s.previousReport &&
      (if s.expenditure then !s.independentExpense && s.payeeAnnual ≥ 500 else s.payeeAnnual ≥ 200)
  let amount := if disclose && !s.includedCorrectly then 21*s.undisclosed else 0
  ⟨eligible,file,disclose,if file then regularDisclosure r else none,
    pre.map (priorBallot 20), pre.map (priorBallot 12), pre.map (priorBallot 15),
    post.map (California.Statute.plusDays 20), post.map (California.Statute.plusDays 30),
    s.submittedHour.map (·+48), amount-(if s.reliefForCause then s.waivedCents else 0)⟩

def sourceLine527 : EntityIncomeLaw.PoliticalReceipt → Nat
  | .contribution => 1 | .membershipDuesFeesAssessment => 2
  | .eventOrMaterials _ => 3 | .bingoOnlyMeeting513f => 4 | .other => 5

def excluded527 (i : Nat) (y : EntityIncomeLaw.PoliticalYear) :=
  ((y.items.filter fun t => EntityIncomeLaw.excludedItem false t &&
    (i == 0 || sourceLine527 t.source == i)).map EntityIncomeLaw.FundItem.received).sum

structure CommunityAccounts where
  accounts : Option EntityIncomeLaw.PoliticalYear := none
  report : Option CampaignReports := none
  organizationUse : Option EntityIncomeLaw.PoliticalUse := none
  outgoing : Option EntityIncomeLaw.FundAction := none
  hoa : Option EntityIncomeLaw.HOA := none
  deriving Repr, FromJson, ToJson

structure CommunityFindings where
  federal : Option TaxExempt.Assessment
  state : Option TaxExempt.Assessment
  used : Option Nat
  spendingTaxCents : Option Nat
  cashTransfer : Option EntityIncomeLaw.PoliticalProcedure
  timely : Option (Bool × Option Bool)
  calendar : Option FiledCampaign
  associationUS : Option TaxExempt.Assessment
  associationCA : Option TaxExempt.Assessment
  deriving Repr, DecidableEq, ToJson

def computeCommunity (x : CommunityAccounts) : CommunityFindings :=
  { federal := x.accounts.bind (EntityIncomeLaw.politicalIncome false)
    state := x.accounts.bind (EntityIncomeLaw.politicalIncome true)
    used := x.organizationUse.map (EntityIncomeLaw.politicalUse)
    spendingTaxCents := x.organizationUse.map (fun z => 21*(EntityIncomeLaw.politicalUse z-100))
    cashTransfer := x.outgoing.bind (EntityIncomeLaw.stateFund)
    timely := x.report.bind fun r => EntityIncomeLaw.politicalDeadlines r.status
    calendar := x.report.map committeeReport
    associationUS := x.hoa.bind (EntityIncomeLaw.memberAssociation false)
    associationCA := x.hoa.bind (EntityIncomeLaw.memberAssociation true) }

def applyComputeCommunity (x : CommunityAccounts) := some (computeCommunity x)
def communityExample (publicSite : Bool) : CommunityAccounts :=
  { hoa := some (EntityIncomeLaw.neighborhood publicSite), accounts := some (EntityIncomeLaw.party false true) }

def donorDisclosure (n : Nat) : CampaignReports :=
  ⟨⟨2025,1,false,false,false,false,false,none⟩,⟨false,25000,false,false,some 24,none,none,true⟩,
    none,true,false,false,false,false,false,false,n,n,0,some 200⟩

theorem donor_aggregate_inclusive :
    (committeeReport (donorDisclosure 199)).penaltyCents = 0 ∧
    (committeeReport (donorDisclosure 200)).penaltyCents = 4200 := by decide +kernel

theorem governmental_property_test :
    (computeCommunity (communityExample true)).associationUS.isSome = true ∧
    (computeCommunity (communityExample true)).associationCA.isSome = false := by decide +kernel

theorem smaller_amount_before_specific_deduction :
   (computeCommunity {organizationUse := some ⟨true,500,280,0,0,80⟩}).spendingTaxCents = some 2100 := by decide +kernel

def campaignIncomeRows (x : CommunityAccounts) : TradeRows :=
  let v := computeCommunity x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let source (i : Nat) := cashProjection x.accounts (fun y => excluded527 i y)
  let paid (k : EntityIncomeLaw.FundsTo) := cashProjection (x.outgoing.filter fun a => a.recipientHere == k) (fun a => a.payment)
  let locale := x.report.bind CampaignReports.stateFiling
  let within (p : LocalDisclosure → Bool) := ok (locale.any p)
  let duty (p : EntityIncomeLaw.CommitteeNotice → Bool) := ok (x.report.any fun r => p r.status)
  let cut (p : FiledCampaign → Option California.Date) := day (v.calendar.bind p)
  let newsletter := x.accounts.any (fun y => EntityIncomeLaw.forNewsletter y.category)

  List.flatten
    [[[cashProjection v.federal (fun z => z.regular)],
      [cashProjection v.federal (fun z => z.regular)],
      [cashProjection v.federal (fun z => z.taxable)],
      [cashProjection v.federal (fun z => z.includedGross)],
      [cashProjection x.accounts (fun z => ((z.items.map fun a => (EntityIncomeLaw.fundEarnings false a).costs).sum))],
      [cashProjection x.accounts (fun z => EntityIncomeLaw.specialFundDeduction false z)],
      [cashProjection x.accounts (fun z => EntityIncomeLaw.specialFundDeduction false z)],
      [traceIf x.accounts.isSome "Exclude NOL and Part VIII corporate special deductions"],
      [traceIf x.accounts.isSome "Exclude NOL and Part VIII corporate special deductions"],
      [source 0],
      [source 1],
      [source 2],
      [source 3],
      [source 4],
      [source 0],
      [cashProjection v.cashTransfer (fun z => z.nondeductibleNondiversion)],
      [paid .exemptPolitical],
      [paid .exemptPublic509a1or2],
      [paid .generalFundUSStateOrLocal],
      [cashProjection v.cashTransfer (fun z => z.nondeductibleNondiversion)]],
     List.replicate 3 [ok (x.accounts.any (fun z => EntityIncomeLaw.politicalStatus z.category))],
     [[checkIf x.report.isSome "Include agreements, contracts, transfers at 271(b) amounts"],
      [checkIf x.report.isSome "Include agreements, contracts, transfers at 271(b) amounts"],
      [ok (v.calendar.any (fun z => z.qualifiedLocal))],
      [within LocalDisclosure.onlyLocal]],
     List.replicate 4 [within LocalDisclosure.publicMandate],
     [[within LocalDisclosure.reportsPublic],
      [traceIf locale.isSome "Listed differences in required state data do not disqualify"],
      [within (fun z => z.spendingMinimum ≤ 800 && z.donorMinimum ≤ 500)]],
     List.replicate 8 [traceIf locale.isSome "Listed differences in required state data do not disqualify"],
     [[within LocalDisclosure.compliantOrCorrected],
      [within localReporting],
      [within LocalDisclosure.federalControl],
      [within LocalDisclosure.solicitationExceptUnsolicitedTrivial],
      [within LocalDisclosure.federalDirectsDisbursements],
      [cashProjection v.used (fun z => z)],
      [cashProjection x.organizationUse (fun z => ((z.investmentProceedsOutside511+(z.dispositionGains-z.dispositionLosses)-z.deductionsDirectlyRelated) : Nat))],
      [cashProjection x.organizationUse (fun z => z.directOrIndirectPoliticalExpenditures)],
      [cashProjection x.organizationUse (fun z => ((z.investmentProceedsOutside511+(z.dispositionGains-z.dispositionLosses)-z.deductionsDirectlyRelated) : Nat))],
      [cashProjection x.organizationUse (fun z => z.investmentProceedsOutside511+((z.dispositionGains-z.dispositionLosses) : Nat))],
      [cashProjection x.organizationUse (fun z => z.deductionsDirectlyRelated)],
      [traceIf x.organizationUse.isSome "Exclude 511 amounts"],
      [ok (x.accounts.any (fun z => match z.category with | .segregatedFund .. => true | _ => false))]],
     List.replicate 3 [ok newsletter],
     [[val newsletter 0]],
     List.replicate 3 [ok newsletter],
     List.replicate 8 [ok (x.report.any (fun z => z.principalCommittee))],
     [[duty EntityIncomeLaw.subject527i],
      [ok (v.timely.any (fun z => z.1))],
      [cashProjection x.accounts (fun z => (((z.items.filter EntityIncomeLaw.FundItem.inPeriodOfFailedRequiredFederalNotice).map EntityIncomeLaw.FundItem.received).sum))],
      [ok (v.timely.any (fun z => z.1 && z.2.getD true))]],
     List.replicate 7 [duty EntityIncomeLaw.CommitteeNotice.informationCompleteAndElectronic],
     [[cashProjection x.accounts (fun z => (((z.items.filter EntityIncomeLaw.FundItem.inPeriodOfFailedRequiredFederalNotice).map EntityIncomeLaw.FundItem.received).sum))],
      [duty EntityIncomeLaw.subject527i],
      [duty EntityIncomeLaw.CommitteeNotice.solely501cSpending],
      [duty (fun r => r.highestGrossReasonablyExpected < 25000)],
      [duty EntityIncomeLaw.CommitteeNotice.stateOrLocalCandidateCommitteeOrPartyUnit],
      [duty EntityIncomeLaw.CommitteeNotice.reportsCommitteeUnderFECA]],
     List.replicate 4 [centProjection v.calendar (fun z => z.penaltyCents)],
     [[ok (v.calendar.any (fun z => z.required))],
      [ok (x.report.any (fun z => z.calendar.scheduledElection))],
      [cut FiledCampaign.regularDue],
      [cut FiledCampaign.preCutoff, cut FiledCampaign.preDue, cut FiledCampaign.postalDay],
      [cut FiledCampaign.postCutoff, cut FiledCampaign.postDue],
      [cut FiledCampaign.regularDue],
      [cut FiledCampaign.regularDue],
      [ok (v.calendar.any (fun z => z.disclose))],
      [ok (x.report.any (fun z => z.expenditure && !z.independentExpense && z.payeeAnnual ≥ 500))],
      [ok (x.report.any (fun z => !z.expenditure && z.payeeAnnual ≥ 200))],
      [ok (x.report.any (fun z => z.previousReport))],
      [checkIf x.report.isSome "Include agreements, contracts, transfers at 271(b) amounts"],
      [ok (v.calendar.any (fun z => z.required))],
      [duty EntityIncomeLaw.CommitteeNotice.reportsCommitteeUnderFECA],
      [duty EntityIncomeLaw.CommitteeNotice.stateOrLocalCandidateCommitteeOrPartyUnit],
      [ok (v.calendar.any (fun z => z.qualifiedLocal))],
      [duty (fun r => r.highestGrossReasonablyExpected < 25000)],
      [duty EntityIncomeLaw.CommitteeNotice.solely501cSpending],
      [ok (x.report.any (fun z => z.independentExpense))]],
     List.replicate 5 [day (x.report.bind fun r => r.calendar.ballot)],
     [[ok (v.calendar.any (fun z => z.required))],
      [num (v.calendar.bind FiledCampaign.publicationHour)]],
     List.replicate 9 [traceIf (v.calendar.any FiledCampaign.required) "Publish downloadable searchable disclosure fields"],
     [[ok (x.report.any (fun z => z.reliefForCause))],
      [checkIf x.report.isSome "Separately establish any tax waiver for failure of notice"],
      [centProjection v.calendar (fun z => z.penaltyCents)],
      [ok (x.report.any (fun z => z.reliefForCause))]]]

def associationTaxRows (x : CommunityAccounts) : TradeRows :=
  let v := computeCommunity x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let dues (taxable : Bool) (k : TaxExempt.Residential) := cashProjection (x.hoa.filter fun z => z.kind == k) (fun z => EntityIncomeLaw.duesCount false taxable z)
  let costs (k : EntityIncomeLaw.AssociationProperty) := cashProjection x.hoa (fun z => ((z.spending.filter (fun p => p.property == k && EntityIncomeLaw.countsExpense false z.kind p)).map EntityIncomeLaw.Project.outlay).sum)

  [[cashProjection v.associationUS (fun z => z.regular)],
   [cashProjection v.associationUS (fun z => z.regular)],
   [ok v.associationUS.isSome],
   [ok v.associationUS.isSome],
   [ok (x.hoa.any (fun z => z.requiredPurposeAndDefinitionForEachReturn))],
   [ok (x.hoa.any (fun z => 5*EntityIncomeLaw.duesCount false false z ≥ 3*EntityIncomeLaw.totalGross z))],
   [dues false .condo],
   [dues false .homes],
   [dues false .timeshare],
   [ok (x.hoa.any (fun z => 10*EntityIncomeLaw.allowedOutlay false z ≥ 9*EntityIncomeLaw.spent z))],
   [ok (x.hoa.any (fun z => z.noInurementExceptPropertyActivitiesOrDuesRebate))],
   [ok (x.hoa.any (fun z => z.elected528ForThisYear))],
   [dues false .condo],
   [dues false .homes],
   [dues false .timeshare],
   [cashProjection x.hoa (fun z => EntityIncomeLaw.allowedOutlay false z)],
   [costs .heldByAssociation],
   [costs .heldInCommon],
   [costs .heldPrivatelyWithin],
   [costs .governmentalForResidents],
   [costs .timeshareRecordedRights, costs .memberActivities],
   [cashProjection v.associationUS (fun z => z.taxable)],
   [cashProjection v.associationUS (fun z => z.includedGross)],
   [cashProjection x.hoa (fun z => z.authorizedConnectedCostsFederalNetOfDisallowed172AndPartVIII)],
   [val v.associationUS.isSome 100],
   [val v.associationUS.isSome 100],
   [cashProjection x.hoa (fun z => z.authorizedConnectedCostsFederalNetOfDisallowed172AndPartVIII)],
   [cashProjection x.hoa (fun z => z.authorizedConnectedCostsFederalNetOfDisallowed172AndPartVIII)],
   [cashProjection x.hoa (fun z => EntityIncomeLaw.duesCount false true z)],
   [dues true .condo],
   [dues true .homes],
   [dues true .timeshare]]

def specialCommunityIncomeCalcRule (k : String) (x : CommunityAccounts) : Option (Resolution CommunityFindings) := do
  guard (["US:527","US:528"].contains k)
  let r ← applyComputeCommunity x
  return .onlyWhen true r r

theorem specialCommunityIncomeCalc_exact (k : String) (x : CommunityAccounts) (r : CommunityFindings) :
    resolve (specialCommunityIncomeCalcRule k) x = some r ↔ permits (specialCommunityIncomeCalcRule k) x r :=
  prescribed_effect _ _ _

inductive SpecialCommunityIncomeQuestion where
  | campaignIncome (facts : CommunityAccounts)
  | associationTax (facts : CommunityAccounts)
  deriving Repr, ToJson, FromJson

def specialCommunityIncomePlan : SpecialCommunityIncomeQuestion → Plan TradeEffect
  | .campaignIncome x => ⟨"US:527",campaignIncomeRows x⟩
  | .associationTax x => ⟨"US:528",associationTaxRows x⟩

abbrev specialCommunityIncomeRule := readPlan specialCommunityIncomePlan
theorem specialCommunityIncome_cases (k : String) (x : SpecialCommunityIncomeQuestion) (v : Judgments TradeEffect) :
    resolve (specialCommunityIncomeRule k) x = some v ↔ permits (specialCommunityIncomeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
