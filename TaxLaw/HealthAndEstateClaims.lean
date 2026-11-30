import TaxLaw.HealthPaymentLimit

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure MedicalEstateElection where
  incurred : California.Date
  died : California.Date
  paidByEstate : California.Date
  eligibleNetMedicalExpenses : Nat
  deductible2053 : Bool
  timelyStatementNotAllowed : Bool
  timelyEstateWaiver : Bool
  deriving Repr, ToJson, FromJson

def estateMedical (p : MedicalEstateElection) :=
  let anniversary := ISO.afterMonths p.died 12
  if !p.incurred.valid || !p.died.valid || !p.paidByEstate.valid || !anniversary.valid ||
    p.incurred.stamp>p.died.stamp || p.paidByEstate.stamp≤p.died.stamp then none
  else some (if p.paidByEstate.stamp≤anniversary.stamp &&
    (!p.deductible2053 || (p.timelyStatementNotAllowed && p.timelyEstateWaiver))
    then p.eligibleNetMedicalExpenses else 0)

structure NonPremiumService where
  modifiedDependentOrTaxpayerOrSpouse : Bool
  separatedParentsChild152e : Bool
  prescribedDrugs : Nat
  insulin : Nat
  nonCosmeticTreatments : Nat
  essentialTransportation : Nat
  reconstructiveDeformityException : Bool
  cosmetic : Nat
  eligibleCare7702B : Nat
  providedByRelative : Bool
  licensedToProvide : Bool
  relatedEntityProvides : Bool
  reasonableEssentialOffsiteLodgingByPersonNight : List Nat
  qualifyingHospitalAndPhysician : Bool
  personalPleasureSignificant : Bool
  compensatedOrAppliedTo21 : Nat
  deriving Repr, ToJson, FromJson

def eligibleLongCare (p : NonPremiumService) :=
  if p.relatedEntityProvides || (p.providedByRelative && !p.licensedToProvide) then 0 else p.eligibleCare7702B

def healthLodging (p : NonPremiumService) :=
  if p.qualifyingHospitalAndPhysician && !p.personalPleasureSignificant then
    (p.reasonableEssentialOffsiteLodgingByPersonNight.map (min 50)).sum else 0

def treatment213 (p : NonPremiumService) :=
  p.nonCosmeticTreatments + p.prescribedDrugs + p.insulin + if p.reconstructiveDeformityException then p.cosmetic else 0

def cost213 (p : NonPremiumService) :=
  if p.separatedParentsChild152e || p.modifiedDependentOrTaxpayerOrSpouse then
    treatment213 p + p.essentialTransportation + healthLodging p + eligibleLongCare p - p.compensatedOrAppliedTo21
  else 0

-- Separate policy outside the monthly ledger. Current §213(d)(1)(D)
-- charges net of all deductions or compensation other than §213.
structure SeparateMedicalPolicy where
  netNonLTCPaid : Nat
  mixedContract : Bool
  specifiedCharge : Option Nat
  unreasonablyLarge : Bool
  prepaidBefore65ForLaterCoverage : Bool
  levelPayments : Bool
  paymentYears : Nat
  endsAt65 : Bool
  deriving Repr, ToJson, FromJson

def permittedAdvance (p : SeparateMedicalPolicy) :=
  p.levelPayments && (p.paymentYears≥10 || (p.paymentYears≥5 && p.endsAt65))

def otherMedicalPolicy (p : SeparateMedicalPolicy) :=
  if (p.prepaidBefore65ForLaterCoverage && !permittedAdvance p) ||
      (p.mixedContract && p.unreasonablyLarge) then 0
  else if p.mixedContract then min (p.specifiedCharge.getD 0) p.netNonLTCPaid else p.netNonLTCPaid

structure ItemizedHealth213 where
  insurance : PolicyLedger
  ed : Option MedicalEstateElection
  care : NonPremiumService
  other : SeparateMedicalPolicy
  agiAfter162 : Nat
  deriving Repr, ToJson, FromJson

def medicalNet213 (x : ItemizedHealth213) : Option Nat := do
  let p ← medicalPremiums x.insurance
  let estate ← match x.ed with
    | none => some 0
    | some e => if e.incurred.year == x.insurance.year then estateMedical e else none
  return p.2 + cost213 x.care + otherMedicalPolicy x.other + estate

def itemized213 (x : ItemizedHealth213) := (medicalNet213 x).map (fun net => 40*net-3*x.agiAfter162)

def medicalExpenseRows (x : ItemizedHealth213) : List EstimateLine :=
  let c := x.care
  let l := x.insurance
  let p := x.other
  let net := medicalNet213 x
  let covered := c.modifiedDependentOrTaxpayerOrSpouse || c.separatedParentsChild152e
  let bill := baseLine (net.isSome && covered)
  let e := x.ed
  let lodging := bill (healthLodging c)
  let other := baseLine net.isSome (otherMedicalPolicy p)
  let age := baseLine net.isSome ((l.personsInAllocationOrder.map
    (fun m => min m.longTermByMonth.sum ((carePremiumCap l.year m.age).getD 0))).sum)
  let notAllowed := c.relatedEntityProvides || (c.providedByRelative && !c.licensedToProvide)
  [fractionLine net.isSome ((itemized213 x).getD 0) 40 ++ missingEstimate net.isNone "Check incurred year, anniversary and policy schedule.",
   bill (c.insulin+c.prescribedDrugs),knownDollars (e.bind estateMedical),
   metTest (e.any (fun d => d.deductible2053 && d.timelyStatementNotAllowed && d.timelyEstateWaiver)),
   metTest (e.any (·.timelyStatementNotAllowed)),metTest (e.any (·.timelyEstateWaiver)),knownDollars net,knownDollars net,
   bill (treatment213 c),bill c.essentialTransportation,bill (eligibleLongCare c),
   knownDollars ((medicalPremiums l).map (fun k => k.2+otherMedicalPolicy p)),age,lodging,
   metTest c.qualifyingHospitalAndPhysician,metTest (!c.personalPleasureSignificant),lodging,bill c.prescribedDrugs,
   taxLine covered "Use Social Security Act §1861(r).",metTest c.separatedParentsChild152e,
   other,metTest (p.mixedContract && p.specifiedCharge.isSome),other,
   taxLine (p.mixedContract && p.unreasonablyLarge) "Disallow mixed policy amount.",
   metTest (p.prepaidBefore65ForLaterCoverage && permittedAdvance p),
   taxLine covered "Marital status under §6013(d).",bill (if c.reconstructiveDeformityException then c.cosmetic else 0),
   bill c.cosmetic,age,age,taxLine net.isSome "Age caps as adjusted by IRS.",
   taxLine net.isSome "Use medical component of C-CPI-U.",taxLine net.isSome "Apply statutory CPI base.",
   taxLine net.isSome "Substitute Treasury adjustment if prescribed.",
   baseLine (covered && notAllowed) c.eligibleCare7702B,metTest (c.providedByRelative && !c.licensedToProvide),
   metTest c.relatedEntityProvides,taxLine notAllowed "Different rule for §105(b) insurance reimbursements.",
   bill c.compensatedOrAppliedTo21]

def estateAndMedical (waived : Bool) : ItemizedHealth213 :=
  ⟨splitPremium 2025,some ⟨⟨2025,5,1⟩,⟨2025,12,31⟩,⟨2026,12,31⟩,3000,true,true,waived⟩,
   ⟨true,false,110,100,1200,30,false,2000,1000,true,false,false,[110,10],true,false,500⟩,
   ⟨0,false,none,false,false,false,0,false⟩,60000⟩

theorem estate_waiver_changes_floor :
    itemized213 (estateAndMedical false)=some 0 ∧
    itemized213 (estateAndMedical true)=some (2500*40) := by decide

end TaxLaw.IncomeDeductionsLaw
