import TaxLaw.QualifyingFundPortfolios

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds California

/-- One jurisdiction or bond class. Taxes actually passed exclude §901(k)
    or (l) taxes before the shareholder proportion and statement caps. -/
structure ForeignTaxTransfer where
  election : PassThrough
  excluded901kl : Nat
  foreignDividendPart : Nat
  reportForeignSourceMax : Nat
  deriving Repr, ToJson, FromJson

def partnerForeignTax (x : ForeignTaxTransfer) : List Finding :=
  let p := x.election
  let approved := EntityIncomeLaw.fundPassthrough true p
  let ok := approved.isSome
  let n := (approved.map (·.2)).getD 0
  [instructionIf ok "RIC passthrough eligibility.",
   ratioIf (p.closingAssets > 0) p.foreignSecuritiesClosing p.closingAssets ++ instructionIf p.qualifiedFundOfFunds "Apply §852(g) fund-of-funds exception.",
   instructionIf p.distributionEligible852a "Qualifying distribution.",
   instructionIf p.elected "Elect annual treatment of qualifying foreign and possession income, war and excess profits taxes.",
   instructionIf ok "Effects of election.",
   instructionIf ok "Owner company treatment.",
   instructionIf ok "Deny company §§164(a) deduction and 901 credit.",
   amountIf ok p.totalPassable,
   instructionIf ok "Shareholder treatment.",
   amountIf ok n,
   amountIf ok (min x.reportForeignSourceMax (n+x.foreignDividendPart)),
   instructionIf ok "Statement caps.",
   amountIf ok p.writtenReportMax,
   amountIf ok x.reportForeignSourceMax,
   instructionIf ok "Limit to respective amounts reported in writing.",
   instructionIf ok "Elect under Treasury rules.",
   amountIf ok x.excluded901kl,
   instructionIf ok "Use shareholder §§164 and 901 rules.",
   instructionIf ok "Foreign corporation under §7701(a)(5)."]

structure CreditBondDistribution where
  election : PassThrough
  outstandingEligibleIssue : Bool
  applicableDate : Date
  selectedDate : Date
  selectedUnder855 : Bool
  interestIncludibleAbsentElection : Nat
  stripped : Bool
  deriving Repr, ToJson, FromJson

def bondCreditQualifies (x : CreditBondDistribution) :=
  x.outstandingEligibleIssue && x.election.ownsEligibleCreditBond &&
    x.applicableDate.valid2025 && x.selectedDate.valid &&
    x.applicableDate.stamp <= x.selectedDate.stamp &&
    (x.selectedDate.year == 2025 || (x.selectedDate.year == 2026 && x.selectedUnder855))

def distributedBondCredit (x : CreditBondDistribution) : List Finding :=
  let p := x.election
  let eligible := bondCreditQualifies x
  let received := EntityIncomeLaw.fundPassthrough false p
  let ok := eligible && received.isSome
  let n := (received.map (·.2)).getD 0
  [instructionIf ok "Tax credit election available.",
   instructionIf eligible "Eligible direct or indirect credit interest.",
   instructionIf p.distributionEligible852a "§852(a) distribution requirements.",
   instructionIf p.elected "Elect annual passthrough.",
   instructionIf ok "Election effects.",
   instructionIf ok "Fund consequences.",
   instructionIf ok "Credits barred to company.",
   amountIf ok x.interestIncludibleAbsentElection,
   amountIf ok x.interestIncludibleAbsentElection,
   amountIf ok p.totalPassable ++ dateIf ok x.selectedDate,
   instructionIf ok "Shareholder allocation.",
   amountIf ok n,
   amountIf ok n ++ instructionIf ok "Subject to limits on underlying credits.",
   amountIf ok p.writtenReportMax,
   instructionIf ok "Treasury time and manner.",
   instructionIf ok "Definitions.",
   instructionIf ok "Eligible credit bonds subject to issuance and repeal transitions.",
   instructionIf ok "Former §54A(d).",
   instructionIf ok "Former §54AA(d) excluding §54AA(g).",
   instructionIf ok "Other subpart H credit bond.",
   dateIf eligible x.applicableDate,
   instructionIf ok "Credit allowance date.",
   instructionIf ok "Build America interest payment date.",
   instructionIf x.stripped "Use credit instrument instead of underlying bond.",
   instructionIf ok "Implement by regulation."]

/-- Reported amounts must satisfy both fund-wide and holder-level caps.
    The relevant reported shareholder dividends are per eligible holder. -/
structure ReportedDividends where
  capitalDividend : Bool
  meets852 : Bool
  holderDividend : Nat
  holderReport243 : Nat
  holderReportQDI : Nat
  aggregateReported243 : Nat
  aggregateReportedQDI : Nat
  domestic243AfterLimitations : Nat
  qdiReceived : Nat
  preRegimeEP : Nat
  grossOtherThanDispositions : Nat
  stockShortGain : Nat
  stockLongLoss : Nat
  deriving Repr, ToJson, FromJson

def denominator854 (x : ReportedDividends) :=
  x.grossOtherThanDispositions + (x.stockShortGain - x.stockLongLoss)

def shareholderClassifications (x : ReportedDividends) : Option (Nat × Nat) := do
  guard (x.meets852 && x.aggregateReported243 <= x.domestic243AfterLimitations &&
    x.aggregateReportedQDI <= x.qdiReceived+x.preRegimeEP &&
    x.holderReport243 <= x.aggregateReported243 && x.holderReportQDI <= x.aggregateReportedQDI &&
    x.qdiReceived <= x.grossOtherThanDispositions)
  EntityIncomeLaw.ownerLimits ⟨x.capitalDividend,x.holderDividend,x.holderReport243,
    x.holderReportQDI,denominator854 x,x.qdiReceived⟩

def eligibility854 (x : ReportedDividends) : List Finding :=
  let rule := instructionIf true
  let gross := denominator854 x
  let r := shareholderClassifications x
  let ok := r.isSome
  [reviewIf (!ok) "Check RIC eligibility, gross income and total reports." ++
   instructionIf x.capitalDividend "Exclude capital gain dividends from §243 and §1(h)(11).",
   rule "Corporate holder.",
   rule "Noncapital RIC dividend.",
   instructionIf x.meets852 "Distribution requirements.",
   optionalAmount (r.map (·.1)) ++ instructionIf ok "Use reported amount as dividend from other than twenty-percent-owned.",
   rule "Individual holder.",
   rule "Noncapital dividend received.",
   instructionIf x.meets852 "Distribution requirements.",
   ratioIf ok x.qdiReceived gross,
   optionalAmount (r.map (·.2)),
   amountIf ok (x.stockShortGain - x.stockLongLoss),
   amountIf ok x.stockShortGain,
   amountIf ok x.stockLongLoss,
   amountIf ok x.domestic243AfterLimitations,
   amountIf ok (x.qdiReceived+x.preRegimeEP),
   amountIf ok x.qdiReceived,
   amountIf ok x.preRegimeEP,
   rule "Dividend definition.",
   rule "Domestic issuers only for corporate deduction.",
   rule "Exceptions.",
   rule "Omit corporations exempt this or preceding year under §501 or §521.",
   rule "Omit qualifying REITs.",
   rule "Reapply through nested RICs.",
   rule "Count only otherwise deductible amounts.",
   rule "Apply §243 hypothetically to recipient RIC.",
   rule "Apply §246 other than income limit.",
   rule "Apply §246A debt-financing rule.",
   rule "QDI as defined by §1(h)(11)(B)."]

def fundSpillover (s : Spill) : List Finding :=
  let valid := validSpill s
  let use := valid && inTime false s
  let r := attributes false s
  [instructionIf valid "RIC spillover.",
   dateIf valid s.declaration, dateIf valid ⟨2026,9,15⟩,dateIf valid s.returnDueWithExtension,
   dateIf use s.payment ++ instructionIf use "Pay by first payment of that dividend type within twelve months.",
   amountIf valid r.1,countIf valid r.2,
   countIf (use && !s.deemedDecemberOnRecordDateRule) s.payment.year ++
     instructionIf (use && !s.deemedDecemberOnRecordDateRule) "Shareholder §853 amounts follow distribution year."]

def trustSpillover (s : Spill) : List Finding :=
  let valid := validSpill s
  let use := valid && inTime true s
  let r := attributes true s
  [instructionIf valid "REIT spillover.",dateIf valid s.returnDueWithExtension ++
      instructionIf valid "Declare before filing deadline including extensions.",
   dateIf use s.payment ++ instructionIf use "Pay by first regular payment within twelve months.",
   amountIf valid r.1,countIf valid r.2,
   dateIf (use && !s.deemedDecemberOnRecordDateRule) ⟨2027,1,30⟩ ++
     instructionIf (use && !s.deemedDecemberOnRecordDateRule) "Give required notice by this date or mail with annual report."]

def calendarREIT (s : Funds.Period) : List Finding :=
  let p := Funds.calendar s
  [instructionIf p.1 "Meets REIT year test.",
   instructionIf (s.changingPeriod && !s.usesCalendarYear) "Calendar year required on change.",
   instructionIf (!s.usesCalendarYear && !s.reitOnOrBefore19761004) "Election barred.",
   instructionIf s.reitOnOrBefore19761004 "Older REIT excepted from initial calendar requirement.",
   instructionIf p.2 "Calendar change on election without §442 consent."]

structure DividendRemedy where
  facts : Determination
  determined : Date
  reit : Bool
  overpaid : Bool
  jeopardy : Bool
  deriving Repr, ToJson, FromJson

def correctingFundPayment (x : DividendRemedy) : List Finding :=
  let rule := instructionIf true
  let z := x.facts
  let ok := x.determined.valid && z.qualifiedFundDetermination
  let filed := ok && z.filesAfter <= 120
  let allowed := ok && deductionAvailable z
  let claim := Statute.plusDays (min z.filesAfter 120) x.determined
  let a := Funds.adjust z
  let total := a.ordinaryAllowed+a.capitalAllowed
  [amountIf allowed total,
   rule "Eligible entities.",
   instructionIf (!x.reit) "Regulated investment company.",
   instructionIf x.reit "Real estate investment trust.",
   rule "Calculate interest, additions and additional amounts.",
   amountIf allowed total ++ instructionIf allowed "Deemed increase to tax after deduction equal to deduction itself.",
   rule "Deem increase due at original §6601(b) date.",
   dateIf allowed claim,
   dateIf (allowed && x.overpaid) (ISO.afterMonths x.determined 24),
   rule "Adjustments.",
   instructionIf (!x.reit) "RIC changes.",
   amountIf (!x.reit) z.increaseOrdinary,
   amountIf (!x.reit) z.increaseCapital,
   amountIf (!x.reit) z.deductionDecrease,
   instructionIf x.reit "REIT changes.",
   amountIf x.reit z.increaseOrdinary,
   rule "Ordinary REIT taxable income before dividends deduction.",
   rule "Foreclosure net less tax.",
   amountIf x.reit z.increaseCapital,
   amountIf x.reit z.deductionDecrease,
   rule "Determination forms.",
   rule "Final Tax Court or other court order.",
   rule "§7121 closing agreement.",
   rule "Signed authorized agreement.",
   rule "Statement accompanying amended or supplemental return.",
   dateIf ok (Statute.plusDays 90 x.determined) ++ instructionIf allowed "Eligible §561 payment after or on determination and before claim.",
   amountIf ok a.ordinaryLimit ++ amountIf allowed a.ordinaryAllowed,
   amountIf ok (z.increaseOrdinary-z.deductionIncrease),
   amountIf ok z.deductionDecrease,
   amountIf ok a.capitalLimit ++ amountIf allowed a.capitalAllowed,
   rule "Exclude from payment year's deduction.",
   rule "Bar §§855,858 carryback.",
   dateIf ok (Statute.plusDays 120 x.determined),
   dateIf filed (ISO.afterMonths x.determined 24) ++ instructionIf filed "Suspend assessment and collection limitations.",
   rule "Deficiency collection.",
   dateIf (ok && !x.jeopardy) (Statute.plusDays 120 x.determined),
   instructionIf filed "Further stay for outstanding part pending determination of disallowance. Collect only disallowed part.",
   rule "While stayed no distraint or judicial collection.",
   instructionIf z.fraudOrWillfulFailureToFile "Bar deduction for fraud or willful failure."]

def passEligibleTaxes (foreign : Nat) : ForeignTaxTransfer :=
  ⟨EntityIncomeLaw.passport foreign,1300,2000,2450⟩
def bondStillEligible : CreditBondDistribution :=
  ⟨EntityIncomeLaw.passport 300,true,⟨2025,6,15⟩,⟨2025,7,1⟩,false,50000,true⟩
def qualifiedFundDistribution (longLoss : Nat) : ReportedDividends :=
  ⟨false,true,2400,1000,1800,32000,56000,74000,95000,0,98000,4000,longLoss⟩
def fundDelinquency (paidOnDay : Nat) : DividendRemedy :=
  ⟨deficient paidOnDay,⟨2025,8,8⟩,false,true,false⟩
def calendarSwitch : Funds.Period := ⟨true,false,true,true⟩

theorem stock_netting_crosses_ninety_five_percent_qdi_threshold :
    shareholderClassifications (qualifiedFundDistribution 1999) = some (1000,1800) ∧
    shareholderClassifications (qualifiedFundDistribution 2000) = some (1000,2400) := by decide +kernel

theorem extended_due_date_includes_ric_declaration_excludes_reit_declaration :
    previousYear false (Funds.later 15) = 50000 ∧
    previousYear true (Funds.later 15) = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
