import TaxLaw.SpecificRetailExclusions
import TaxLaw.PublicPurpose
import TaxLaw.VeteranRepayment

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

def retailConsumer (b : Bool) := regionalRow b "Consumer as to these goods."
def healthProviderRows (src : String) (p : GoodsLaw.Visit) : Plan RegionalEffect :=
  if src == "6018" then
    let b := GoodsLaw.consumer .eye p
    ⟨src,[retailConsumer b,retailConsumer (b && (p.who == .optometrist || p.who == .physicianSurgeon)),
      retailConsumer (b && p.who == .pharmacist),retailConsumer (b && p.who == .registeredOptician)]⟩
  else
    let drug := match p.item with | .animalMedication a => GoodsLaw.animalDrug a | _ => false
    ⟨src,[retailConsumer (GoodsLaw.consumer .vet p),regionalRow drug "Qualifying animal drug or medicine."]⟩

def volunteerSalesRows (src : String) (x : GoodsLaw.Volunteer × Nat) : Plan RegionalEffect :=
  let p := x.1
  let result := GoodsLaw.department p
  let v := p.regularlyOrganizedAndExempt23701dOrFOr501c3Or4 &&
    p.recognitionAndSupportByLocalGovernment && p.exclusivelyFireFunctionsPublicBenefitAndReduceGovernmentBurden
  let department := !p.anyRegularSalary && p.fireAndEmergencyPurposeInArea && v
  let report := GoodsLaw.annualLossEstimateReport9795 x.2
  let row := regionalRow
  ⟨src,[retailConsumer (result == some true) ++ seek result.isNone "Check version in force on sale date.",
    row department "All-volunteer fire department.",
    row (!p.anyRegularSalary) "Hourly or per incident compensation permitted.",
    row p.fireAndEmergencyPurposeInArea "Area protection, education and emergency response.",
    row v "Exempt department supported and recognized locally for public fire protection.",
    row (result.isSome && department && p.lastYearGoodsReceiptsCents ≥ 10000000 &&
      p.yearBeforeLastGoodsReceiptsCents ≥ 10000000) "Relief barred by receipts in both preceding years.",
    row true "Findings under §41.",row true "Legislative purposes.",
    row true "Preserve gross fundraising proceeds for equipment and services.",
    row true "Support volunteer departments through critical period.",
    row true "Fund fire season equipment.",
    row report.isSome "CDTFA estimates revenue loss annually.",
    row report.isSome "Report to Legislature under Government Code §9795." ++
      dueOn report.isSome (report.getD ⟨0,0,0⟩),
    startsOn true ⟨2031,1,1⟩ ++ row true "Repealed on this date."]⟩

def cleaningSalesRows (src : String) (p : GoodsLaw.Cleaner) : Plan RegionalEffect :=
  let a := GoodsLaw.tailor p
  let b := a.any (·.consumerAsToAlterationsSalesTaxInapplicable)
  let q := p.applicableCleaningPeriod
  let amount := regionalAmount a.isSome
  let charge := fun (k : GoodsLaw.FabricWork) => GoodsLaw.turnover (q.filter (·.item == k))
  let wet := charge .waterDetergentVaporOrSteamGarmentCleaning
  let dry := charge .solventDryCleaningOrRenovation
  ⟨src,[retailConsumer b ++ amount (GoodsLaw.alterations p.previousCalendar) ++
      amount (GoodsLaw.turnover p.previousCalendar) ++ seek a.isNone "Verify both service ledgers and periods.",
    regionalRow (p.asPickupAndDeliveryPoint || p.spotAndPressButNoCleaningOnSite || p.plantCleansOrDyesOnSite)
      "Eligible service location.",
    amount (GoodsLaw.cleaning q) ++ amount (GoodsLaw.turnover q),
    regionalRow b "Alteration charges exempt. Tax regular retail sales separately." ++ regionalAmount b p.otherRetailTPPSales,
    regionalRow true "Classify services by process.",
    amount (wet+dry),amount wet,amount dry,amount (GoodsLaw.cleaning q - wet - dry),
    amount (charge .spotWithoutImmersion),amount (charge .pressOrRestore)]⟩

structure HistoricalVendorClaim where
  ledger : GoodsLaw.Veteran
  associatedInterestAndPenaltyDue : Nat
  writtenAsInstructed : Bool
  proofOfPayment : Bool
  boardNotifiesBalance : Bool
  deriving Repr, ToJson, FromJson

def collectedVeteranTax (x : HistoricalVendorClaim) : Bool :=
  let p := x.ledger
  withinProgram ⟨2002,4,1⟩ ⟨2010,3,31⟩ p.paidToBoard && p.amountsAllInWindowNoCustomerReimbursement &&
    p.coveredSalesUseConstitution35OrLocalAndDistrictTaxes > 0 &&
    p.paidAssociatedInterestAndPenalties == x.associatedInterestAndPenaltyDue
def historicalVendorAward (x : HistoricalVendorClaim) : Option GoodsLaw.Repay := do
  guard (collectedVeteranTax x && x.writtenAsInstructed && x.proofOfPayment)
  let p ← GoodsLaw.allot x.ledger
  p
def veteranRefundRows (src : String) (x : HistoricalVendorClaim) : Plan RegionalEffect :=
  let p := x.ledger
  let r := historicalVendorAward x
  let qualified := p.met6018point3WhenSelling && collectedVeteranTax x
  let a := r.getD (GoodsLaw.allocation 0 p.otherCompleteApprovedClaimsCents)
  let row := regionalRow
  ⟨src,[row r.isSome "Repayment claim allowed." ++ seek (!GoodsLaw.datesV p) "Check payment and filing dates.",
    row true "Exclusive process for covered state, constitutional, local and district liabilities.",
    row qualified "Qualified veteran.",row p.met6018point3WhenSelling "Qualified §6018.3 vendor when selling.",
    row (collectedVeteranTax x) "Eligible payments in period. Customers paid no sales tax reimbursement.",
    regionalAmount qualified (GoodsLaw.reimbursement p),
    dueOn qualified ⟨2015,12,31⟩,row (x.writtenAsInstructed && x.proofOfPayment) "Written claim with proof.",
    measured r.isSome ((a.numeratorCents : Rat) / a.denominator) ++
      row r.isSome "Board certifies apportioned amount to Controller." ++ dueOn r.isSome a.certifyToControllerBy,
    regionalAmount true GoodsLaw.appropriation,regionalAmount r.isSome a.interest,
    row true "Report recipients and amounts to Joint Budget, Assembly Revenue and Taxation and Senate Governance and Finance committees." ++
      dueOn true a.reportNamesAndAmountsToCommitteesBy,
    row true "§9795 reporting duty inoperative from this date." ++ startsOn true a.reportDutyInoperative,
    row x.boardNotifiesBalance "Controller restores unspent appropriation to General Fund." ++
      regionalAmount x.boardNotifiesBalance a.onNotificationRestoreGeneralFund]⟩

def qualifiedShop : GoodsLaw.Cleaner := ⟨true,false,false,[⟨.alter,20⟩,⟨.other,80⟩],
  [⟨.waterDetergentVaporOrSteamGarmentCleaning,60⟩,⟨.colorAnilineMordantOrAcid true false,15⟩,
   ⟨.colorAnilineMordantOrAcid true true,25⟩],true,true,810⟩
def fundraisingYear : GoodsLaw.Volunteer := ⟨⟨2030,12,31⟩,true,false,true,true,true,true,10000000,9999999⟩
def paidVendor : HistoricalVendorClaim :=
  ⟨⟨true,⟨2010,3,31⟩,true,2000000,10000,10000,⟨2015,12,31⟩,6000000⟩,10000,true,true,true⟩
theorem consumer_and_appropriation_boundaries :
    GoodsLaw.department fundraisingYear = some true ∧
    GoodsLaw.department {fundraisingYear with yearBeforeLastGoodsReceiptsCents := 10000000} = some false ∧
    GoodsLaw.tailor qualifiedShop = some ⟨true,810⟩ ∧
    GoodsLaw.tailor {qualifiedShop with previousCalendar := [⟨.alter,21⟩,⟨.other,79⟩]} = some ⟨false,810⟩ ∧
    (historicalVendorAward paidVendor).map (fun a => a.numeratorCents / a.denominator) = some 1250000 ∧
    historicalVendorAward {paidVendor with proofOfPayment := false} = none := by decide +kernel

end TaxLaw.StateProcedureLaw
