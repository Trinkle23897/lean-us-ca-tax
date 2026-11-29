import TaxLaw.BeverageSurtax
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
structure Report where
  triggeringAcquisitionOrRemoval : Bool
  provedAsRequired : Bool
  eligibleManufacturerInBond : Bool
  exported : Bool
  soldForExportAndActuallySentAfterDays? : Option Nat
  stillInPossession : Bool
  transferredEligibleLicensee : Bool
  accidentalLoss : Bool
  unaccountedWithinTolerance : Bool
  separateExemption : Bool
def outOfState (q : Report) (limitedDays : Bool) :=
 q.exported || q.soldForExportAndActuallySentAfterDays?.any (fun n => !limitedDays || n≤90)
def rebutDistilled (q : Report) :=
 q.provedAsRequired && (q.stillInPossession || q.transferredEligibleLicensee ||
    outOfState q true || q.accidentalLoss || q.unaccountedWithinTolerance || q.separateExemption)
def presumedSale (q : Report) (bondTransfer : Bool) :=
 q.triggeringAcquisitionOrRemoval && !(q.provedAsRequired &&
   ((bondTransfer && q.eligibleManufacturerInBond) || outOfState q false || q.separateExemption))
structure ReturnedBeer where
  stateTaxPaid : Nat
  caManufacturerReturnFromLicensedWholesaler : Bool
  destructionSupervised : Bool
  wholesalerCredited : Bool
  manufacturerClaimAllowed : Bool
  independentWholesalerEntitlement : Bool
def manufacturerCredit (q : ReturnedBeer) :=
 q.caManufacturerReturnFromLicensedWholesaler && q.destructionSupervised && q.wholesalerCredited && q.manufacturerClaimAllowed
def beerRecovery (q : ReturnedBeer) :=
 if manufacturerCredit q then (q.stateTaxPaid,0)
 else (0,if q.independentWholesalerEntitlement then q.stateTaxPaid else 0)
theorem single_claim (q : ReturnedBeer) : (beerRecovery q).1+(beerRecovery q).2 ≤ q.stateTaxPaid := by
 unfold beerRecovery; split <;> grind
def claimed (why : String) :=
 direct (fun q : Bool × Nat => q.1) (fun (_conditionsSatisfied,taxPaid) => (why,taxPaid))
def beerRemoved : Article "CA:32171" :=
  ⟨onFacts (fun q : Report => presumedSale q true)⟩
def workers : Article "CA:32172" :=
  ⟨Construction.binds "Manufacturer-employee consumption on premises exempt under applicable board rules."⟩
def wineryRemoval : Article "CA:32173" :=
  ⟨onFacts (fun q : Report => presumedSale q false)⟩
def grower : Article "CA:32174" :=
  ⟨Construction.binds "Wine in federal bond sold or delivered to another in-state winegrower exempt."⟩
def incoming : Article "CA:32175" :=
  ⟨onFacts (fun q : Report => presumedSale q q.stillInPossession)⟩
def returned : Article "CA:32176" :=
  ⟨onFacts beerRecovery⟩
def exchanges : Article "CA:32177.5" :=
  ⟨claimed "Qualifying listed military exchange, club, or mess sale of spirits exempt. Allowed credit if paid."⟩
def wineExport : Article "CA:32178" :=
  ⟨claimed "Winegrower may credit on proof of tax paid and actual export by rectifier."⟩
def claimsProcedure : Article "CA:32179" :=
  ⟨Construction.binds "Submit exemption claims in prescribed manner."⟩
def distilledPresumed : Article "CA:32211" :=
  ⟨onFacts (fun q : Report => q.triggeringAcquisitionOrRemoval && !rebutDistilled q)⟩
def distilledExempt : Article "CA:32212" :=
  ⟨onFacts (fun p : Report × Bool => let (q,brandy23108) := p; rebutDistilled q || brandy23108)⟩
def partialService : Article "CA:32213" :=
  ⟨Construction.binds "Listed partly interstate or foreign carrier passenger-service spirit sale exempt at supplier stage."⟩
def foodIndustry : Article "CA:32214" :=
  ⟨claimed "Food production with qualifying permit and number under federal drawback rules gives credit."⟩
end TaxLaw.DrinkTaxes
