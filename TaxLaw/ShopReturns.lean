import TaxLaw.CheckInstallment
namespace TaxLaw.Merchants
open SourceReading Procedure
def quarterDue (d : Date) := monthEndAfter (quarterEnd d) 1
def quarterly : Article "CA:6451" := ⟨onFacts quarterDue⟩
structure Reporter where
  d : Date
  sellerOrLiableSales : Bool
  retailerEngagedHere : Bool
  buyerOfPropertySubjectToUse : Bool
  paidCollectingRetailer : Bool
  failedRequiredReturnOrSupplementOrData : Bool
def useReturn (x : Reporter) := x.retailerEngagedHere ||
  x.buyerOfPropertySubjectToUse && !x.paidCollectingRetailer
def quarterReturn : Article "CA:6452" := ⟨onFacts (fun x : Reporter =>
  (x.sellerOrLiableSales,useReturn x,quarterDue x.d,x.failedRequiredReturnOrSupplementOrData,
    "Prescribed authenticated form. Failure or refusal punishable as misdemeanor under 7153."))⟩
def designated : Article "CA:6455" :=
  ⟨direct (fun necessaryAndChosenEnd : Bool × Option Date => necessaryAndChosenEnd.1)
    (fun x => ("May require a different period", x.2.map (monthEndAfter · 1)))⟩
def deliverTax : Article "CA:6454" :=
  ⟨direct (fun requiredEftOtherElectronic : Bool × Bool × Bool =>
    requiredEftOtherElectronic.1 && !requiredEftOtherElectronic.2.1 && !requiredEftOtherElectronic.2.2)
    (fun _ => "Deliver return with remittance to office")⟩
inductive ReportOn where
  | sellerGrossPreceding (amount : Nat)
  | otherSalesGrossIncurred (amount : Nat)
  | soldSubjectUse (total : Nat)
  | boughtSubjectUse (total : Nat) (exception6452_1 : Bool)
  | leasedOut (rentsReceived : Nat)
  | leasedIn (rentsPayableNotTaxedByCollectingLessor : Nat)
def lease : ReportOn → Bool
  | .leasedIn _ | .leasedOut _ => true | _ => false
def fields (x : ReportOn) :=
  let n := match x with
    | .sellerGrossPreceding a | .otherSalesGrossIncurred a | .soldSubjectUse a
    | .boughtSubjectUse a false | .leasedIn a | .leasedOut a => some a
    | .boughtSubjectUse _ true => none
  (n,"Also show period taxes and necessary additional information")
def receipts : Article "CA:6453" := ⟨direct (fun x => !lease x) fields⟩
def rental : Article "CA:6457" := ⟨direct lease fields⟩

structure DirectBuyer where
  periodBegan : Date
  yearIncurred : Nat
  coveredUseIncludingLocalUnpaidToPermittedRetailer : Bool
  excluded6452_1d2B : Bool
  eligibleDidNotElect : Bool
  noAcceptableReturnRequired : Bool
  registrationTestUnderB2Established : Bool
def aprilDirect : Article "CA:6452.2" :=
  ⟨direct (fun q : DirectBuyer => q.periodBegan.stamp ≥ 20120101 &&
      q.coveredUseIncludingLocalUnpaidToPermittedRetailer && !q.excluded6452_1d2B &&
      (q.eligibleDidNotElect || q.noAcceptableReturnRequired && q.registrationTestUnderB2Established))
    (fun q => (⟨q.yearIncurred+1,4,15⟩ : Date))⟩
structure AircraftReport where
  inQuarter : Date
  jetFuelRetailer : Bool
  reportOrDataFailure : Bool
  inaccurateAndSubstantiallyInconsistent : Bool
  penalty6452_05Imposed : Bool
def needsJet (x : AircraftReport) := x.inQuarter.year ≥ 2020 && x.jetFuelRetailer
def jetInfo : Article "CA:6452.05" :=
  ⟨direct needsJet (fun x =>
    (quarterDue x.inQuarter, if x.reportOrDataFailure then 5000 else 0,
      "Additional FAA information only. No remittance. Department must post both revenue categories quarterly."))⟩
def accuracyAmount (x : AircraftReport) :=
  if needsJet x && x.inaccurateAndSubstantiallyInconsistent && !x.penalty6452_05Imposed then 5000 else 0
def accuracy : Article "CA:6591.3" := ⟨onFacts accuracyAmount⟩
theorem jet_nonstacking (q : AircraftReport) (charged : q.penalty6452_05Imposed) :
    accuracyAmount q = 0 := by simp [accuracyAmount,charged]
end TaxLaw.Merchants
