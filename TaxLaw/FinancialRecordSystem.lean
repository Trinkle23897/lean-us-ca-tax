import TaxLaw.InstitutionMatching
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw

def financialRecordRows (src : String) (x : FinancialRecordExchange) : Plan Effect :=
  let row := directRow
  let a := x.account
  let p := x.participant
  let c := x.costs
  let t := a.exchangeDate
  let operates := t.valid && t.stamp ≥ systemOperativeOn.stamp
  let exchange := t.valid && t.stamp ≥ 20120401
  let agency := debtorAgency a.origin
  let outside := agency == 1 || agency == 2
  let joined := t.valid && t.stamp ≥ 20130101 && outside && delinquentMatch a
  let supplied := joined && x.suppliedByAgency
  let group := institutionGroup p.category
  let covered := operates && group != 0 && p.businessInCalifornia
  let participates := exchange && participating p
  let reporting := participates && matchedDebtor a && (agency == 3 || supplied)
  let provided := x.informationProvidedUnderSystem
  let listed := useForListedCollection x
  let confidential := provided && !x.customerDisclosureRequiredByOtherLaw
  let immunity := covered && (x.furnishedAsRequired || (provided && x.withheldCustomerDisclosure) || x.otherGoodFaithComplianceAction)
  let penalty := institutionRecordPenalty c
  let reimburse := exchangeReimbursements c
  let system := [
    row operates "FTB operates the Financial Institution Record Match System jointly with financial institutions, automating exchanges to the maximum extent feasible.",
    row operates "FTB must issue necessary or appropriate rules covering the following methods and exceptions.",
    row participates "The institution or its processor receives FTB debtor files and compares accounts.",
    row (participates && (!p.ableProcess || !p.ableRetainProcessor))
      "The institution may instead send all accountholders with taxpayer numbers for FTB to match.",
    row (covered && p.insufficientRevenueFinding) "FTB may exempt the institution for insufficient expected yield.",
    row (covered && p.writtenSupervisoryCapitalNotice325_103Or702_102)
      "Supervisory notice of qualifying undercapitalization is protected under section 19542. FTB may temporarily suspend participation.",
    row operates "Government Code Chapter 20 limitations do not apply to this system." ++
      row (prohibitedMatchUse x) "This use of nonaddress data violates section 19542." ++
      row (provided && x.addressOnly) "Address data falls outside this particular restriction. Check other applicable law."]
  let exchangeRows := [
    row (listed && agency == 1) "Permitted purpose for a listed Board liability.",
    row (listed && agency == 2) "Permitted purpose for an EDD liability or referred debt.",
    row (listed && agency == 3) "Permitted purpose for a listed FTB liability or referred debt.",
    row reporting "Quarterly supply name, address of record and other addresses, taxpayer number and other identifying information to FTB.",
    row exchange "Initial FTB file limit 600,000 records. Add at most 600,000 beyond the previous file until all eligible debtors are included." ++
      row (exchange && x.thisFileRecords > exchangeFileLimit x) "Proposed file exceeds the permitted count.",
    row confidential "Do not inform a depositor, account owner or joint holder of receipt or transmission of debtor data.",
    row immunity "Institution incurs no obligation or liability to any person arising from this action.",
    row (covered && x.furnishedAsRequired) "Protected required disclosure to FTB.",
    row (covered && provided && x.withheldCustomerDisclosure) "Protected omission of notice to depositor or account owner.",
    row (covered && x.otherGoodFaithComplianceAction) "Other good-faith compliance action protected.",
    row operates "FTB may enforce this section by civil proceedings.",
    row (participates && penalty > 0) "Assess on FTB notice and demand and collect as tax." ++
      [clause (participates && c.ftbNoticeAndDemand) False (.cents (penalty*100)),
       clause (participates && c.assessedEarlierThisCalendarYearDollars > 100000) False
         (.review "Reconcile the statutory ceiling and earlier assessments.")]]
  let definitions := [
    row operates "Use the following definitions.",
    row (a.account != .other) "Account within the enumerated types, whether or not interest-bearing.",
    row (group != 0) "Financial institution for this section.",
    row (group == 1) "Depository institution.",
    row (group == 2) "Institution-affiliated party.",
    row (group == 3) "State or federal credit union or affiliated party.",
    row (group == 4) "Authorized benefit association, insurer, safe deposit company, money-market fund or similar entity.",
    row (delinquentMatch a) "Delinquent tax debtor.",
    row (delinquentMatch a && agency == 1) "Board balance unpaid beyond 30 days from demand. Installments are not current.",
    row (delinquentMatch a && agency == 2) "EDD balance or referred debt without timely approved installments.",
    row (delinquentMatch a && agency == 3) "FTB balance unpaid beyond 30 days from demand. Section 19008 installments are not current."]
  ⟨src,system ++ exchangeRows ++ definitions ++ [
    row covered "Reimburse actual implementation expense on receipt of an invoice." ++
      [clause (covered && (c.alreadyReimbursedStartupCents > min 250000 c.incurredStartupCents ||
        c.alreadyReimbursedQuarterCents > min 25000 c.matchingCostsThisQuarterCents)) False
        (.review "Reconcile actual incurred costs and prior reimbursements.")],
    [clause (covered && c.invoiceReceived) False (.cents reimburse.1)],
    [clause (covered && c.invoiceReceived) False (.cents reimburse.2)],
    row exchange "Earliest data exchange date has been reached." ++
      row (!exchange) "No exchange before April 1, 2012.",
    row operates "Operative for persons delinquent on or after July 22, 2011." ++
      [clause (!t.valid) False (.review "Check exchange date.")],
    row joined "Board and EDD must supply debtor data quarterly as FTB directs.",
    row supplied "FTB must include the supplied debtor data in its matching file.",
    row (supplied && matchedDebtor a && provided) "Forward matched account information to the originating Board or EDD.",
    row joined "The originating Board or EDD reimburses FTB's attributable implementation and administration costs." ++
      [clause joined False (.cents c.attributableFTBExpensesCents)],
    row provided "AB 1411 amendments reach information supplied before, on and after the effective date."]⟩
end TaxLaw.StateProcedureLaw
