import TaxLaw.TendersForCountyBills
import TaxLaw.CollectorBooks

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def nthMondayOnRoll (year month which : Nat) : Date :=
  ⟨year,month,1+7*(which-1)+(7-civilDay ⟨year,month,1⟩%7)%7⟩
structure TaxRollCopy where
  year : Nat
  machineRoll : Bool
  electronicOnly : Bool
  machineBills : Bool
  preparedByAuditor : Bool
  collectorConsents : Bool
  boardApproves : Bool
  taxTotals : List Nat
  deriving Repr, ToJson, FromJson
def auditorCopyRows (src : String) (p : TaxRollCopy) : Plan RegionalEffect :=
  let roll := p.machineRoll || p.electronicOnly
  let bills := roll && p.machineBills && (p.electronicOnly || p.preparedByAuditor) && p.collectorConsents && p.boardApproves
  let print := bills && !p.electronicOnly
  let data := bills && p.electronicOnly
  let september := nthMondayOnRoll p.year 9 4
  let dates := fun b => dueOn b september ++ dueOn b ⟨p.year,10,16⟩
  let affidavit := fun b => regionalRow b "Swear accurate BOE-corrected reproduction and taxes computed with columns totaled."
  if src=="2601" then ⟨src,[regionalRow (!roll) "Signed affidavit with secured roll to collector." ++ dueOn (!roll) september,
    regionalRow (!roll) "Swear receipt with assessor affidavit, BOE correction, taxes computed and columns totaled.",
    regionalRow (roll && !bills) "Assessment roll to assessor. Extended roll with affidavit to collector." ++ dueOn (roll && !bills) september,
    affidavit (roll && !bills),regionalRow print "Assessment roll to assessor, extended roll with affidavit to collector." ++ dates print,
    affidavit print,regionalRow data "Assessment roll to assessor, bills with affidavit to collector." ++ dates data,
    regionalRow data "Swear bills computed from BOE-corrected roll. State total." ++ regionalAmount data p.taxTotals.sum]⟩
  else ⟨src,[regionalRow true "Publish notice." ++ dueOn true ⟨p.year,11,1⟩,
    regionalRow true "Secured taxes due dates.",regionalRow true "Delinquency times.",regionalRow true "Penalties and costs.",
    regionalRow true "Full payment permitted when first installment due.",regionalRow true "Payment times and places."]⟩
structure RollBill where
  issued : Date
  qualifiesSchoolExemption : Bool
  countyCollectsSchoolTax : Bool
  schoolInformation : Option Date
  reduction96_8 : Bool
  reimbursableExemptions : Bool
  parcelCharge : Bool
  boardExcusesDetail : Bool
  defaultAndCurrentCombined : Bool
  separateValuationRequested : Option Date
  cash : Bool
  requestedReceiptOnPayment : Bool
  unsecured : Bool
  paid : Nat
  fiscal : Nat
  assessment : Nat
  assistanceAndPostponementFundedOnLienDate : Bool
  deriving Repr, ToJson, FromJson
def schoolURL (p : RollBill) :=
  p.issued.valid && p.issued.year≥2020 && p.qualifiesSchoolExemption && p.countyCollectsSchoolTax &&
    p.schoolInformation.any (fun d => d.valid && civilDay d+90≤civilDay p.issued)
def rollBillRows (src : String) (p : RollBill) : Plan RegionalEffect :=
  let always := regionalRow true
  let active := p.issued.valid && p.issued.year≥2020
  let r := regionalRow active
  let needed := p.cash || p.requestedReceiptOnPayment
  let receipt := regionalRow needed
  let unsecured := p.unsecured && needed
  let rows := match src with
    | "2611" => [always "Print unpaid consequences on all tax bills.",always "Delinquency penalties.",always "Costs.",
      always "Redemption penalties.",always "Redemption fee."]
    | "2611.2" => [always "Discharge application contents.",always "Nature of debt.",always "Each liable person and amount.",
      always "Estimated collection cost.",regionalRow (!p.boardExcusesDetail) "Additional supporting facts."]
    | "2611.6" => [r "On paper or electronic bill or accompanying statement.",
      r "Full local value including irrigation assessments.",r "Article XIII A rate.",
      r "Rate or amount above 1% for approved pre-July 1978 debt or qualifying realty bonds approved by two-thirds from June 4, 1986.",
      r "Special taxes and assessments.",regionalRow (active && p.reduction96_8) "Show reduction and jurisdiction.",
      r "Exemption amounts." ++ regionalRow (active && p.reimbursableExemptions) "Separately state reimbursable exemptions.",
      r "Total taxes payable.",r "Tender instructions and collector name and address.",
      regionalRow (active && p.parcelCharge) "Special parcel tax billing under Government Code §53087.4.",
      r "Explain review.",r "Contact assessor for informal review.",r "If unresolved, next-year board application and filing period.",
      r "Clerk address for forms.",r "Formal or informal penalty relief limited to value difference for covered year.",
      regionalRow (schoolURL p) "School exemption information available at collector website. Include homepage URL.",
      parcelTest (schoolURL p) ++ r "Exclude invalid school links.",startsOn true ⟨2020,1,1⟩]
    | "2612.5" => [always "Separate bills for defaulted and nondelinquent property.",
      regionalRow p.defaultAndCurrentCombined "May request separate values. Assessor values each and notifies auditor." ++
        dueOn (p.defaultAndCurrentCombined && p.separateValuationRequested.any Date.valid)
          (California.Statute.plusDays 10 (p.separateValuationRequested.getD p.issued))]
    | "2615" => [receipt "Give payer receipt.",regionalAmount needed p.paid,receipt "State year and installment.",
      receipt "Describe property.",receipt "Free of charge."]
    | "2615.6" => [regionalRow p.assistanceAndPostponementFundedOnLienDate "Attach FTB senior assistance and postponement notice.",
      always "Suspend on unfunded lien dates and resume on first funded lien date."]
    | "2910.5" => [regionalRow unsecured "Give payer receipt.",regionalRow unsecured "Assessee name.",
      regionalAmount unsecured p.assessment,regionalAmount unsecured p.paid,
      startsOn unsecured ⟨p.fiscal,7,1⟩ ++ dueOn unsecured ⟨p.fiscal+1,6,30⟩]
    | _ => [regionalRow p.unsecured "Record payment and date by either method.",
      regionalRow p.unsecured "Mark opposite tax on unsecured roll.",regionalRow p.unsecured "Machine-prepared list or electronic record."]
  ⟨src,rows⟩
def annualSchoolBill : RollBill :=
  ⟨⟨2025,11,1⟩,true,true,some ⟨2025,8,3⟩,true,true,true,false,true,some ⟨2025,9,1⟩,false,true,true,8400,2025,750000,true⟩
theorem school_information_ninetieth_day :
    schoolURL annualSchoolBill = true ∧ schoolURL {annualSchoolBill with schoolInformation := some ⟨2025,8,4⟩} = false ∧
    nthMondayOnRoll 2025 9 4 = ⟨2025,9,22⟩ := by decide +kernel

def cashDifferenceRows (src : String) (p : BillPayment.Difference × Bool) : Plan RegionalEffect :=
  let b := BillPayment.amounts p.1
  let excess := p.1.paid-p.1.amountDue
  let small := excess>0 && excess≤2000
  ⟨src,[regionalRow (b.fundCredit>0) "Credit from authorized fund. Record name and shortfall." ++ regionalAmount true b.fundCredit,
    regionalRow true "Automated entries and electronic transfers may replace paper reports and warrants." ++
      regionalRow p.2 "Approved replenishment from general fund by entry or EFT.",
    regionalRow small "Overage account then required refund." ++ regionalAmount small b.retainedInOverage ++
      regionalAmount small (excess-b.retainedInOverage)]⟩
structure ConsolidatedBill where
  boardMemo : Bool
  recordedMemo : Bool
  writtenRequestedOn : Date
  firstLevyYear : Nat
  requestedYear : Nat
  securedAssesseeNumbers : List String
  requestedNumbers : List String
  competingAsseesseeOnAny : Bool
  fee : Nat
  recoveryLimit : Nat
  deriving Repr, ToJson, FromJson
def consolidatedBillRows (src : String) (p : ConsolidatedBill) : Plan RegionalEffect :=
  let adopted := p.boardMemo && p.recordedMemo
  let limit : Date := ⟨p.firstLevyYear,9,1⟩
  let timely := paidByDate limit (some p.writtenRequestedOn) && p.firstLevyYear≤p.writtenRequestedOn.year+1
  let allNums := !p.securedAssesseeNumbers.isEmpty && p.securedAssesseeNumbers.all p.requestedNumbers.contains
  let period := p.firstLevyYear≤p.requestedYear && p.requestedYear<p.firstLevyYear+5
  let ok := adopted && timely && allNums && !p.competingAsseesseeOnAny && period
  ⟨src,[regionalRow adopted "Print request rights, fees and conditions annually on bill backs." ++ dueOn adopted limit ++
      regionalRow ok "Issue statement for all secured properties of this assessee.",
    parcelTest timely,parcelTest allNums,parcelTest (!p.competingAsseesseeOnAny),parcelTest period,
    regionalAmount (adopted && timely) (min p.fee p.recoveryLimit),regionalRow ok "Underlying bills remain operative.",
    regionalRow ok "Collector incurs no statement liability.",parcelTest adopted]⟩
structure AuditorSettlement where
  fiscalYear : Nat
  lastAccount : Date
  lastItemization : Date
  approvedFourWeekMachineOrdinance : Bool
  penaltiesOnUnmarked : List Nat
  prepared : Bool
  reconciled : Bool
  unpaidTaxesAndPenalties : List Nat
  treasurerCollector : Bool
  deficiency : Nat
  settled : Date
  newPenaltiesAndCosts : Nat
  deriving Repr, ToJson, FromJson
def auditorSettlementRows (src : String) (p : AuditorSettlement) : Plan RegionalEffect :=
  let byDay := fun (day : Date) => dueOn day.valid (if p.approvedFourWeekMachineOrdinance then California.Statute.plusDays 28 day
    else Procedure.months day 12)
  let penalty := p.penaltiesOnUnmarked.sum
  let total := p.unpaidTaxesAndPenalties.sum
  let ok := p.prepared && p.reconciled
  let recorded := p.settled.valid
  let rows := match src with
    | "2616" => [regionalRow true "On approved dates account for all collections and swear same day they were duly paid." ++ byDay p.lastAccount,
      regionalRow true "File sworn itemization of receipts and transactions on approved dates." ++ byDay p.lastItemization,
      parcelTest p.approvedFourWeekMachineOrdinance]
    | "2623" => [dueOn true ⟨p.fiscalYear+1,1,31⟩,regionalRow true "Compute and enter each unmarked secured delinquency." ++
      p.penaltiesOnUnmarked.flatMap (regionalAmount true),regionalAmount true penalty,
      regionalRow true "Charge collector with total.",regionalRow true "Deliver secured roll to collector."]
    | "2626" => [regionalRow p.prepared "Compare delinquent and secured rolls." ++ dueOn p.prepared ⟨p.fiscalYear+1,6,1⟩,
      regionalAmount ok total,regionalRow ok "Credit collector with unpaid secured total.",regionalRow ok "Settle taxes and penalties finally.",
      regionalRow (!p.treasurerCollector) "Deliver treasurer receipt to auditor." ++
        regionalRow true "Account immediately for deficiency. Keep secured roll at collector office." ++ regionalAmount true p.deficiency]
    | _ => [dueOn recorded (California.Statute.plusDays 3 p.settled),
      regionalRow recorded "Enter penalties and costs on delinquent roll." ++ regionalAmount recorded p.newPenaltiesAndCosts,
      regionalRow recorded "Charge collector." ++ regionalAmount recorded (total+p.newPenaltiesAndCosts),
      regionalRow recorded "Certify and deliver delinquent roll."]
  ⟨src,rows⟩
end TaxLaw.StateProcedureLaw
