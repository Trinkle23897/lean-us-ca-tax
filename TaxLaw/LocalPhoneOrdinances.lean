import TaxLaw.MarketEntries
import TaxLaw.PrepaidSellerBilling
import TaxLaw.MobileOffsets

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive LocalMobileChange where
  | annual | newCharge | increase | decrease | eliminated | correction
  deriving Repr, DecidableEq, ToJson, FromJson

inductive MobileContractDuty where
  | allocation | audit | response | other
  deriving Repr, DecidableEq, ToJson, FromJson
def revisedMTS : LocalMobileChange → Bool
  | .decrease | .eliminated | .correction => true
  | _ => false

def nextMobileRate (kind : LocalMobileChange) (notice : California.Date) : Option California.Date :=
  if !notice.valid || notice.stamp ≤ 20150901 then none else
  let due := if revisedMTS kind then some (SalesAct.nextQuarter (California.Statute.plusDays 60 notice))
    else if notice.month < 12 || notice.day == 1 then some ⟨notice.year+1,4,1⟩ else none
  due.filter (fun d => 20160101 ≤ d.stamp && d.stamp < 20310101)

structure PrepaidOrdinanceData where
  utilityOrdinanceBP : Nat := 0
  emergencyCents : Nat := 0
  chargedAndReceived : Nat := 0
  refunds : Nat := 0
  expenses : Nat := 0
  quartersBack : Nat := 0
  emergencyFixedBP : Option Nat := none
  agencyNotice : Option California.Date := none
  posted : Option California.Date := none
  correctionSuperseded : Option California.Date := none
  electionDate : Option California.Date := none
  loanReceived : Option California.Date := none
  newBudget : Option California.Date := none
  enactedRepayment : Option California.Date := none
  cashNeeded : Option California.Date := none
  contractIncludesIndemnityAndRates : Bool := false
  contractExecuted : Bool := false
  certifiedRatePosting : Bool := false
  individualPosting : Bool := false
  sellerReliedPosting : Bool := false
  legalResaleDocumentation : Bool := false
  mandatoryEFT : Bool := false
  depositsQuarterly : Bool := false
  trustOnly : Bool := false
  ruleEmergency : Bool := false
  auditWithinScope : Bool := false
  reportRequested : Bool := false
  confidentialRestrictionsSatisfied : Bool := false
  availableRecords : Bool := false
  acceptsDisclosureLaw : Bool := false
  contingentFee : Bool := false
  directorApproved : Bool := false
  fullPayment : Bool := false
  ordinanceChallenged : Bool := false
  claimFiled : Bool := false
  localClaimRules : Bool := false
  swornActualLocation : Bool := false
  exemptUnderOrdinance : Bool := false
  invalidityRefundOrder : Bool := false
  allocationCorrection : Bool := false
  validClaimOrSuit : Bool := false
  change : LocalMobileChange := .annual
  thirdPartyRole : MobileContractDuty := .other
  taxArea : String := ""
  cdtfaPublishedBP : Option Nat := none
  counter : Option PrepaidAccounts := none
  deriving Repr, FromJson, ToJson

structure PrepaidOrdinanceEffects where
  agreement : Bool
  utilityTier : Nat
  emergencyBP : Nat
  combinedBP : Nat
  starts : Option California.Date
  postedRateSelected : Bool
  remittance : Option PrepaidEarnings
  debt : Option MobileDebt
  direct : Bool
  availableForDistrict : Nat
  contractPermitted : Bool
  recordsDuty : Bool
  refundJurisdiction : Bool
  adjustDistricts : Bool
  lastLoanDay : Option California.Date
  timelyRepaid : Bool
  postedBP : Option Nat
  deriving Repr, DecidableEq, ToJson

def localPhoneSchedule (x : PrepaidOrdinanceData) : PrepaidOrdinanceEffects :=
  let approved := x.contractIncludesIndemnityAndRates && x.contractExecuted
  let utility := Telephone.utilityBP x.utilityOrdinanceBP
  let emergency := x.emergencyFixedBP.getD (Telephone.emergencyBP x.emergencyCents)
  let aggregate := if x.change == .eliminated then 0 else utility+emergency
  let start := (x.agencyNotice.bind (nextMobileRate x.change)).filter fun d =>
    approved && x.posted.any (fun p => p.valid && p.stamp ≤ d.stamp &&
      (revisedMTS x.change || p.stamp ≤ (d.year-1)*10000+1201))
  let current := x.certifiedRatePosting && x.taxArea != "" && x.counter.any fun c =>
    c.sale.any fun p => Telephone.location p.sites == some x.taxArea && p.purchased.valid &&
      start.any (fun d => d.stamp ≤ p.purchased.stamp && p.purchased.stamp < 20310101 &&
        (revisedMTS x.change || p.purchased.stamp < (Procedure.months d 12).stamp) &&
        !x.correctionSuperseded.any (fun t => t.stamp ≤ p.purchased.stamp))
  let account := x.counter.map fun c =>
    let sale := c.sale.map (fun p => if current then {p with cdtfaLocalAggregateBP := x.cdtfaPublishedBP.getD aggregate} else p)
    remitPrepaid {c with sale}
  let direct := account.any (·.direct)
  let debt := account.bind (·.localDebt)
  let allocated := x.chargedAndReceived-x.refunds-x.expenses
  let contractor := !direct && x.thirdPartyRole != .other && x.acceptsDisclosureLaw && !x.contingentFee
  let claim := x.claimFiled && x.localClaimRules && (x.swornActualLocation || x.exemptUnderOrdinance)
  let loan := x.loanReceived.filter fun d =>
    x.directorApproved && d.valid && d.stamp ≥ 20150701 && d.stamp ≤ 20160630
  let deadline := loan.map fun _ =>
    let maximum := (x.newBudget.map fun t => Procedure.months t 6).getD ⟨2016,6,30⟩
    if let some t := x.cashNeeded then if t.stamp < maximum.stamp then t else maximum else maximum
  { agreement := approved
    utilityTier := utility
    emergencyBP := emergency
    combinedBP := aggregate
    starts := start
    postedRateSelected := current
    remittance := account
    debt := debt
    direct := direct
    availableForDistrict := allocated
    contractPermitted := contractor
    recordsDuty := x.reportRequested && x.confidentialRestrictionsSatisfied && x.availableRecords
    refundJurisdiction := claim || x.invalidityRefundOrder
    adjustDistricts := x.allocationCorrection && x.quartersBack ≤ 2
    lastLoanDay := deadline
    timelyRepaid := x.fullPayment && loan.any (fun d => x.enactedRepayment.any (fun t => t.valid && d.stamp ≤ t.stamp && deadline.any (fun e => t.stamp ≤ e.stamp)))
    postedBP := if current then some (x.cdtfaPublishedBP.getD aggregate) else none }

def applyLocalPhoneSchedule (x : PrepaidOrdinanceData) := some (localPhoneSchedule x)
def localHandset (rate : Nat) : PrepaidOrdinanceData :=
  {utilityOrdinanceBP := rate, taxArea := "A", agencyNotice := some ⟨2024,12,1⟩,
   posted := some ⟨2024,12,1⟩, counter := some {sale := some (Telephone.recharge 500000)},
   contractExecuted := true, contractIncludesIndemnityAndRates := true, certifiedRatePosting := true}

theorem local_tier_and_strict_quarter :
    (localPhoneSchedule (localHandset 149)).debt.map (·.billCents) = some 0 ∧
    (localPhoneSchedule (localHandset 150)).debt.map (·.billCents) = some 150 ∧
    nextMobileRate .decrease ⟨2025,1,30⟩ = some ⟨2025,4,1⟩ ∧
    nextMobileRate .decrease ⟨2025,1,31⟩ = some ⟨2025,7,1⟩ := by decide +kernel

def districtPhone42102Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let district := v.agreement
  let remitted := fractionProjection v.debt (fun a => (a.unpaidHundredths,10000))
  let tier (n : Nat) := ratioIf (v.utilityTier == n) n 10000

  [[ratioIf district v.utilityTier 10000],
   [tier 0],
   [tier 150],
   [tier 250],
   [tier 350],
   [tier 450],
   [tier 550],
   [tier 650],
   [tier 750],
   [tier 900],
   [traceIf district "Self-executing tax rate suspension"],
   [ratioIf district x.utilityOrdinanceBP 10000],
   [ok district],
   [ok district],
   [remitted],
   [ok v.postedRateSelected],
   [ratioIf district v.utilityTier 10000],
   [traceIf district "General authority of local jurisdictions preserved"]]

def districtPhone42103Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let task (k : MobileContractDuty) := ok (v.contractPermitted && x.thirdPartyRole == k)

  [[ok (!v.direct)],
   [ok (!v.direct && x.mandatoryEFT)],
   [val (!v.direct && x.depositsQuarterly && x.trustOnly) v.availableForDistrict],
   [traceIf (!v.direct) "Administration and distribution rulemaking"],
   [ok x.ruleEmergency],
   [ok x.legalResaleDocumentation],
   [ok (!v.direct && x.auditWithinScope)],
   [ok v.recordsDuty],
   [ok v.contractPermitted],
   [task .allocation],
   [task .audit],
   [task .response],
   [ok v.contractPermitted],
   [ok x.acceptsDisclosureLaw],
   [ok (!x.contingentFee)],
   [ok v.direct]]

def districtPhone42104Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok v.lastLoanDay.isSome],
   [ok v.timelyRepaid],
   [day v.lastLoanDay],
   [day x.cashNeeded]]

def districtPhone42105Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let district := v.agreement

  [[ok district],
   [ok x.ordinanceChallenged],
   [traceIf district "Local interpretation except provisions displaced by this part"],
   [ok v.refundJurisdiction],
   [ok x.contractIncludesIndemnityAndRates],
   [ok v.adjustDistricts],
   [ok v.direct],
   [ok (v.refundJurisdiction && x.swornActualLocation)],
   [ok (v.refundJurisdiction && x.exemptUnderOrdinance)],
   [traceIf (x.validClaimOrSuit || x.invalidityRefundOrder) "Sole necessary defendant is local agency, which bears ordered refund"]]

def districtPhone42101_5Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let district := v.agreement
  let beginAt (k : LocalMobileChange) := day (v.starts.filter fun _ => x.change == k)
  let retained := fractionProjection v.debt (fun a => (a.retentionHundredths,10000))

  [[ok district],
   [retained],
   [beginAt .newCharge],
   [beginAt .increase],
   [day (v.starts.filter fun _ => revisedMTS x.change)],
   [ok (x.electionDate.any (fun d => d.valid && d.stamp ≤ 20151231))]]

def districtPhone42101_6Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let district := v.agreement
  let retained := fractionProjection v.debt (fun a => (a.retentionHundredths,10000))
  let remitted := fractionProjection v.debt (fun a => (a.unpaidHundredths,10000))

  [[ratioIf district (v.postedBP.getD v.combinedBP) 10000, day v.starts],
   [ok x.individualPosting],
   [day (v.starts.filter fun _ => revisedMTS x.change)],
   [ok x.sellerReliedPosting],
   [ok (!v.direct), remitted],
   [retained],
   [ok (x.counter.any (fun z => v.direct && z.separateLocalRemittance))],
   [ok (v.direct && v.postedRateSelected)],
   [ok (x.counter.any (fun z => z.localStatement))],
   [centProjection v.debt (fun z => z.sellerGrossCents)],
   [centProjection v.debt (fun z => z.refundCents)],
   [centProjection v.debt (fun z => z.consumerDebtCents)],
   [centProjection v.debt (fun z => z.billCents)],
   [centProjection v.debt (·.deductionCents), centProjection v.debt (·.recoveredNextReturnCents)],
   [traceIf district "Department uncollectible-account rule authority"]]

def districtPhone42102_5Rows (x : PrepaidOrdinanceData) : TradeRows :=
  let v := localPhoneSchedule x
  let ok (b : Bool) := traceIf b "Applicable"
  let district := v.agreement

  [[ratioIf district v.emergencyBP 10000],
   [ok (x.emergencyFixedBP.isNone && x.emergencyCents < 100)],
   [ratioIf (x.emergencyFixedBP.isSome || x.emergencyCents ≥ 100) v.emergencyBP 10000],
   [traceIf district "Automatic rate adjustment"],
   [ratioIf district v.combinedBP 10000]]

def mobileOrdinancesCalcRule (k : String) (x : PrepaidOrdinanceData) : Option (Resolution PrepaidOrdinanceEffects) := do
  guard (["CA:42102@RTC42102.20148859","CA:42103@RTC42103.20201798","CA:42104@RTC42104.20152556","CA:42105@RTC42105.202017911","CA:42101.5@RTC42101.5.20201793","CA:42101.6@RTC42101.6.20201794","CA:42102.5@RTC42102.5.20148859"].contains k)
  let r ← applyLocalPhoneSchedule x
  return .onlyWhen true r r

theorem mobileOrdinancesCalc_exact (k : String) (x : PrepaidOrdinanceData) (r : PrepaidOrdinanceEffects) :
    resolve (mobileOrdinancesCalcRule k) x = some r ↔ permits (mobileOrdinancesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MobileOrdinancesQuestion where
  | districtPhone42102 (facts : PrepaidOrdinanceData)
  | districtPhone42103 (facts : PrepaidOrdinanceData)
  | districtPhone42104 (facts : PrepaidOrdinanceData)
  | districtPhone42105 (facts : PrepaidOrdinanceData)
  | districtPhone42101_5 (facts : PrepaidOrdinanceData)
  | districtPhone42101_6 (facts : PrepaidOrdinanceData)
  | districtPhone42102_5 (facts : PrepaidOrdinanceData)
  deriving Repr, ToJson, FromJson

def mobileOrdinancesPlan : MobileOrdinancesQuestion → Plan TradeEffect
  | .districtPhone42102 x => ⟨"CA:42102@RTC42102.20148859",districtPhone42102Rows x⟩
  | .districtPhone42103 x => ⟨"CA:42103@RTC42103.20201798",districtPhone42103Rows x⟩
  | .districtPhone42104 x => ⟨"CA:42104@RTC42104.20152556",districtPhone42104Rows x⟩
  | .districtPhone42105 x => ⟨"CA:42105@RTC42105.202017911",districtPhone42105Rows x⟩
  | .districtPhone42101_5 x => ⟨"CA:42101.5@RTC42101.5.20201793",districtPhone42101_5Rows x⟩
  | .districtPhone42101_6 x => ⟨"CA:42101.6@RTC42101.6.20201794",districtPhone42101_6Rows x⟩
  | .districtPhone42102_5 x => ⟨"CA:42102.5@RTC42102.5.20148859",districtPhone42102_5Rows x⟩

abbrev mobileOrdinancesRule := readPlan mobileOrdinancesPlan
theorem mobileOrdinances_cases (k : String) (x : MobileOrdinancesQuestion) (v : Judgments TradeEffect) :
    resolve (mobileOrdinancesRule k) x = some v ↔ permits (mobileOrdinancesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
