import TaxLaw.Permits

namespace TaxLaw.Permits
open SourceReading California

-- The definition of "trade show" here is local to this operator
-- rule and is different from the §23104/§6203 definition.
structure Event where
  regularBusinessSales : Bool
  personsOfferingSaleOrExchange : Nat
  chargesToDisplayOrAdmit : Bool
  barredByAllContracts : Bool
  purelyEducationalOrInformational : Bool
  actualSaleAtEvent : Bool
  generalPublicAdmitted : Bool
  onlyOrdersFromSellersForResale : Bool
  exempt501cOperator : Bool
  boardFoundNecessaryAndRequestedEvidence : Bool
  writtenListDemand : Option Date
  previousListDemandsThisYear : Nat
  endDate : Date
  failureCount : Nat
  willfulFailures : Nat

def special (p : Event) :=
  p.regularBusinessSales || (p.personsOfferingSaleOrExchange ≥ 2 && p.chargesToDisplayOrAdmit)
def tradeFair (p : Event) :=
  !p.generalPublicAdmitted && p.onlyOrdersFromSellersForResale && p.exempt501cOperator
def excluded (p : Event) :=
  ((p.barredByAllContracts || p.purelyEducationalOrInformational) && !p.actualSaleAtEvent) || tradeFair p
def nextList (earlier : Nat) (day : Option Date) :=
  if earlier < 3 then day.map (Statute.plusDays 30) else none

def operator : Article "CA:6073" := ⟨direct (fun x => special x && !excluded x)
  (fun x => (x.boardFoundNecessaryAndRequestedEvidence,nextList x.previousListDemandsThisYear x.writtenListDemand,
    1000*x.failureCount,
    "Before rental get written permit or reason not required if directed. May request license on approved form. List names, permit or address and license. Retain under §7053. Penalty is maximum per offense."))⟩
def noExtraForms : Article "CA:6073.1" := ⟨direct
  (fun t : Bool × Bool × Bool => (t.1 || t.2.1) && t.2.2)
  (fun _ => "Valid permit verified or certified no taxable items, plus B&P §21663 forms. Deemed §6073 compliance.")⟩
def exception : Article "CA:6073.2" := ⟨direct excluded (fun p =>
  (if tradeFair p && p.boardFoundNecessaryAndRequestedEvidence then
      some (Statute.plusDays 10 p.endDate,1000*p.willfulFailures) else none,
    "Not subject to §6073. Separate trade-show listing gives soliciting agents' and principals' names and addresses. Penalty ceiling applies to willful failure."))⟩

theorem fourth_request (n : Nat) (x : Option Date) (h : 3 ≤ n) : nextList n x = none := by
  simp [nextList,Nat.not_lt.mpr h]

structure Trucks where
  sellsToCateringOperator : Bool
  resalesFromVendorFacility114295 : Bool
  writtenProofOrReportRequired : Bool
  newlyPurchasingNoProofWithin30 : Bool
  previousListings : Nat
  writtenListing : Option Date
  validPermit : Bool
  actualFailures : Nat
  perjuryStatementAndCauseCareNoWillfulNeglect : Bool

def truck : Article "CA:6074" := ⟨direct (fun x : Trucks => x.sellsToCateringOperator)
  (fun x => (!x.validPermit,x.resalesFromVendorFacility114295 && x.writtenProofOrReportRequired,
    nextList x.previousListings x.writtenListing,x.writtenProofOrReportRequired && x.newlyPurchasingNoProofWithin30,
    500*x.actualFailures,x.perjuryStatementAndCauseCareNoWillfulNeglect,
    "Report as retail if permit invalid. Operator still liable as seller. Listing by name and permit, else address/phone. Prompt missing-evidence report. Penalty is maximum, relief discretionary."))⟩

structure Feed where
  exempt6358b : Bool
  otherTaxableRetail : Bool
  hayGrower : Bool
  onlyBeefFeedlotsOrDairies : Bool
  exclusivelyFarmerOwnedCoop : Bool

def feed : Article "CA:6075" := ⟨direct (fun x : Feed => x.exempt6358b && !x.otherTaxableRetail &&
   (!x.hayGrower || x.onlyBeefFeedlotsOrDairies || x.exclusivelyFarmerOwnedCoop))
   (fun _ => "No seller permit required.")⟩

structure Flowers where
  retailFlowerPlantOrSimilar : Bool
  growerOwnProducts : Bool
  withoutStructureOrShop : Bool
  noPermitAtStart : Bool
def florist : Article "CA:6077" := ⟨direct (fun f : Flowers => f.retailFlowerPlantOrSimilar && !f.growerOwnProducts)
    (fun f => (if f.noPermitAtStart then 500 else 0,
      f.withoutStructureOrShop,"Additional penalty. Mobile operators hold copy at each site."))⟩
end TaxLaw.Permits
