import TaxLaw.FalseFuelCertificates
import TaxLaw.FuelExemptionJudgments
import TaxLaw.ExciseModifiedRates
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def fuelDeterminationNotice (diesel active : Bool) (served : Option Date) : List (Norm FuelEffect) :=
  let valid := served.filter Date.valid
  fuelTerm active (if diesel then "Give section 60340 notice. Sections 60331 and 60332 govern finality and petition."
                  else "Give section 7671 notice. Sections 7699 and 7700 govern finality and petition.") ++
  [clause (active && valid.isSome) False (.instruction "Ten days from service to pay or petition with the required security."),
   clause (active && valid.isSome) False (.date (California.Statute.plusDays 10 (valid.getD ⟨1,1,1⟩)))]
structure FuelLicenseAssessment where
  engagedAs : FuelAuthority
  licenseSecuredBeforeActivity : Bool
  licensingExceptionApplies : Bool
  determinedTaxCents : Option Nat
  previousViolations : Nat
  boardFoundReasonableCause : Bool
  waiverGranted : Bool
  seeksWaiver : Bool
  filedPerjuryStatement : Bool
  served : Option Date
  deriving Repr, ToJson, FromJson
def unlicensedActivity (diesel : Bool) (x : FuelLicenseAssessment) :=
  !x.licenseSecuredBeforeActivity && !x.licensingExceptionApplies &&
    (x.engagedAs == .supplier || (diesel &&
      [FuelAuthority.exemptBus,.government,.qualifiedHighway,.interstate].contains x.engagedAs))
def licenseWaiver (diesel : Bool) (x : FuelLicenseAssessment) :=
  x.waiverGranted && x.boardFoundReasonableCause && (!diesel || !x.seeksWaiver || x.filedPerjuryStatement)
def unlicensedPenaltyCents (diesel : Bool) (x : FuelLicenseAssessment) :=
  if unlicensedActivity diesel x then
    ExciseAssessment.withoutLicense diesel (!diesel) x.determinedTaxCents x.previousViolations (licenseWaiver diesel x)
  else 0
def unlicensedFuelRows (src : String) (x : FuelLicenseAssessment) : Plan FuelEffect :=
  let diesel := src == "60361"
  let active := unlicensedActivity diesel x
  let amount := x.determinedTaxCents.getD 0
  let assessed := active && x.determinedTaxCents.isSome
  let charges := fun (applies : Bool) =>
    [clause applies False (FuelEffect.microDollars (unlicensedPenaltyCents diesel x*10000)),
     clause (applies && x.boardFoundReasonableCause) False (.instruction "The agency may waive the penalty for reasonable cause.")]
  let now := fuelTerm active (if diesel then
    "Immediately ascertain diesel removed, entered, sold, delivered or used as best available and assess the tax."
    else "All tax, applicable penalties and interest on motor fuel removed, sold or entered are due immediately.")
  let determined := fuelDeterminationNotice diesel assessed x.served ++
    [clause assessed False (.microDollars (amount*10000))] ++ charges assessed
  let statement := fuelTerm (active && x.seeksWaiver) "Support relief with a statement of facts under penalty of perjury."
  ⟨src,if diesel then [now ++ determined,statement,
    fuelTerm (active && !assessed) "No amount of tax determined. Assess an immediate $100 per violation index up to $500. Serve section 60340 notice." ++
      charges (active && !assessed) ++ statement]
    else [now, fuelTerm active "Ascertain quantities as best available, determine tax immediately and add a 25% penalty." ++ determined]⟩
def missingFuelLicense : FuelLicenseAssessment :=
  ⟨.supplier,false,false,some 40000,2,false,false,false,false,some ⟨2025,8,1⟩⟩
theorem missing_license_floor :
    unlicensedPenaltyCents true missingFuelLicense = 50000 ∧
    unlicensedPenaltyCents false missingFuelLicense = 10000 ∧
    unlicensedPenaltyCents true {missingFuelLicense with determinedTaxCents := none} = 30000 ∧
    unlicensedPenaltyCents true {missingFuelLicense with determinedTaxCents := none, previousViolations := 6} = 50000 := by decide +kernel

structure BackupDetermination where
  delivery : FuelDelivery
  use : DieselTankUse
  sameTransactionExemptions : List SpecificFuelGround
  assessedTaxCents : Option Nat
  otherCertificatesSameEvents : List FuelCertificate
  dyeViolationsSameEvents : List FuelSale.Marked
  relief : Procedure.Cause
  agencyGrantedRelief : Bool
  noticeServed : Option Date
  paid : Option Date
  rates : Observations
  deriving Repr, ToJson, FromJson
def backupVolume (q : BackupDetermination) :=
  taxableFuelAfterExemptions ⟨.backup q.delivery q.use,q.sameTransactionExemptions⟩
def acceleratedBackup (q : BackupDetermination) :=
  backupVolume q > 0 && !(q.delivery.product == .diesel && q.delivery.qualifiedHighwayOperator)
def backupCalculation (q : BackupDetermination) :=
  (standardFuelRate q.delivery.product q.delivery.day).map (fun r => (backupVolume q*r+5000)/10000)
def certificatePenaltyTotal (q : BackupDetermination) (src : String) :=
  (q.otherCertificatesSameEvents.map fun x => (fuelCardResult src x).2.2).sum
def competingFuelPenalties (q : BackupDetermination) :=
  if q.delivery.product == .diesel then
    let dye := (q.dyeViolationsSameEvents.map fun x => (FuelSale.perAct x).ca*400).sum
    max dye (max (certificatePenaltyTotal q "60106.3") (certificatePenaltyTotal q "60503.2"))
  else certificatePenaltyTotal q "7405"
def effectiveFuelWaiver (q : BackupDetermination) :=
  q.agencyGrantedRelief && Procedure.excused q.relief && !Procedure.filingOutstanding q.relief
def backupTaxCents (q : BackupDetermination) := q.assessedTaxCents <|> backupCalculation q
def backupWinner (q : BackupDetermination) : Option (Bool × Nat) := do
  guard (acceleratedBackup q)
  let tax ← backupTaxCents q
  return ExciseAssessment.backupQuarterCents (effectiveFuelWaiver q) tax (competingFuelPenalties q)
def backupMonthlyInterest (q : BackupDetermination) : Option Nat := do
  let day := q.delivery.day
  let paid ← q.paid
  guard (acceleratedBackup q && day.valid && paid.valid && paid.stamp ≥ day.stamp)
  let tax ← backupTaxCents q
  monthlyAfterDue tax q.rates (Procedure.monthEndAfter day 1) paid
def backupAssessmentRows (src : String) (q : BackupDetermination) : Plan FuelEffect :=
  let diesel := src == "60361.5"
  let matchesPart := (q.delivery.product == .diesel) == diesel
  let active := matchesPart && acceleratedBackup q
  let winner := backupWinner q
  let tax := backupTaxCents q
  let useBackup := (winner.getD (false,0)).1
  let largest := (winner.getD (false,0)).2
  let interest := backupMonthlyInterest q
  ⟨src,[
    fuelTerm (matchesPart && diesel && q.delivery.qualifiedHighwayOperator && backupVolume q > 0)
      "The qualified highway vehicle operator uses ordinary reporting under section 60206." ++
    fuelTerm active "Tax, interest and applicable penalties due immediately. Estimate the quantity promptly and determine tax." ++
    fuelDeterminationNotice diesel active q.noticeServed ++
    [clause (active && tax.isSome) False (.microDollars (tax.getD 0*10000)),
     clause (active && interest.isSome) False (.microDollars (interest.getD 0*10000)),
     clause (active && (tax.isNone || interest.isNone)) False
       (.review "Verify assessment, payment date and section 6591.5 monthly rates after the following month-end."),
     clause (active && q.assessedTaxCents.isSome && backupCalculation q != q.assessedTaxCents) False
       (.review "Reconcile the board's assessment with ordinary rates and quantity.")],
    fuelTerm active "Candidate penalty is the greater of 25% of tax and $500, subject to comparison and waiver." ++
      [clause (active && useBackup) False (.microDollars (largest*2500))],
    fuelTerm active "Impose only the greatest applicable penalty. On a tie the competing penalty prevails." ++
      [clause (active && winner.isSome) False (.microDollars (largest*2500))],
    fuelTerm (active && Procedure.excused q.relief) "Board may relieve this penalty for reasonable cause beyond control despite ordinary care and no willful neglect." ++
      fuelTerm (active && Procedure.filingOutstanding q.relief) "File the supporting statement under penalty of perjury.",
    fuelTerm (matchesPart && liableFueler q.delivery) "Supplier administration provisions apply to this highway operator/fueler."]⟩
def backupDueCase (diesel : Bool) : BackupDetermination :=
  ⟨deliveryExample diesel,.other,[],none,[],[],⟨false,true,false,false,false⟩,
    false,some ⟨2025,7,8⟩,some ⟨2025,9,2⟩,ordinaryObservations⟩
theorem strict_competing_penalty :
    let q := backupDueCase true
    let contest := {q with
      assessedTaxCents := some 400001, otherCertificatesSameEvents := [falseFuelExample "60503.2"]}
    backupWinner q = some (true,200000) ∧
    backupWinner contest = some (false,400001) ∧
    backupWinner {contest with assessedTaxCents := some 400002} = some (true,400002) ∧
    backupWinner {q with use := .farm true true} = none ∧
    backupWinner {q with delivery := {q.delivery with qualifiedHighwayOperator := true}} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
