import TaxLaw.UseApportionment
namespace TaxLaw.WelfareLand
open SourceReading Procedure Merchants Lean
/-- §214(g)(1)(C) is a statewide per-owner cap on assessed value
    for claims resting solely on the 90% test. Other routes are not
    inferred from a private claim and do not consume this cap. -/
structure PrivateRental where
  solelyOccupancyRouteAndEligibleOwner : Bool
  qualifyingOccupants : Nat
  totalOccupants : Nat
  qualifyingResidentialUnits : Nat
  totalResidentialUnits : Nat
  residentialAssessment : Nat
  priorStatewideExemptSameOwnerYear : Nat
  deriving Repr,ToJson,FromJson
def restricted (x : PrivateRental) := x.solelyOccupancyRouteAndEligibleOwner &&
 x.totalOccupants>0 && 10*x.qualifyingOccupants≥9*x.totalOccupants
def limited (assigned remainingLimit used : Nat) := min assigned (remainingLimit-used)
theorem shared_limit (assigned used : Nat) (h : used≤20000000) :
 used+limited assigned 20000000 used ≤ 20000000 := by unfold limited; omega
structure PrivateGrant where
  passesOccupants : Bool
  proratedWithoutCap : Nat
  separateExemptThisProperty : Nat
  remainingStatewide : Nat
  deriving Repr,ToJson,DecidableEq
def cleared (x : PrivateRental) : Except String PrivateGrant :=
 let num := x.residentialAssessment*x.qualifyingResidentialUnits
 let den := x.totalResidentialUnits
 let prior := x.priorStatewideExemptSameOwnerYear
 if !x.solelyOccupancyRouteAndEligibleOwner || x.qualifyingOccupants>x.totalOccupants ||
   x.qualifyingResidentialUnits>den || den==0 || num%den != 0 || prior>20000000 then
   .error "Check election, eligible non-LP owner, household and unit counts, integral proration and amounts assigned statewide."
 else
 let base := if restricted x then num/den else 0
 let grant := limited base 20000000 prior
 .ok ⟨restricted x,base,grant,20000000-prior-grant⟩
def privateApartments (occupied : Nat) : PrivateRental :=
 ⟨true,occupied,100,occupied,100,12000000,11500000⟩

/-- Distinguish the historical cancellation ceiling in tax dollars
    from the ceiling in assessed-value dollars. -/
def oldCap (fromYear toYear ceiling : Nat) (d : Date) (qualifiedFiledPartialAndOutstanding : Bool)
   (excess used : Nat) :=
 if qualifiedFiledPartialAndOutstanding && fromYear≤d.year && d.year<toYear then limited excess ceiling used else 0
def agreement (qualifiedLocalGovernment lowIncomeProject propertyTaxCompensation : Bool) :=
 qualifiedLocalGovernment && lowIncomeProject && propertyTaxCompensation
def voidAgreement (p : Bool × Date) := p.1 && p.2.stamp≥20150101
def oldAgreementPresumption (p : Bool × Date) := p.1 && p.2.stamp<20150101
theorem agreement_partition (d : Date) :
 voidAgreement (true,d) = !oldAgreementPresumption (true,d) := by
 simp [voidAgreement,oldAgreementPresumption]; grind
def evidenceYear (p : Nat × Bool × Bool × Bool) :=
 let (y,credit,trust,otherAgency) := p
 (credit && 2018≤y && y≤2027) || (trust && 2022≤y && y≤2027) || (otherAgency && 2024≤y)
def evidenceFields := ["Unit name or number","Actual household income","Max rent","Actual rent",
                        "Percent of AMI or other rent basis"]
def substituteA : Article "CA:214.06" :=
  ⟨onFacts voidAgreement⟩
def substituteB : Article "CA:214.06" :=
  ⟨onFacts voidAgreement⟩
def presumeAffordability : Article "CA:214.07" :=
  ⟨onFacts oldAgreementPresumption⟩
def assessmentBar : Article "CA:214.08" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (date,supplementalOrEscape,incompatiblePilotUseBasis) := q
    date.stamp≥20150101 && supplementalOrEscape && incompatiblePilotUseBasis)⟩
def coveredCharge : Article "CA:214.09" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (statutoryGovernment,qualifyingProject,feeForLostTaxes) := q
    agreement statutoryGovernment qualifyingProject feeForLostTaxes)⟩
def historicBalance : Article "CA:214.16" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (meets214g1D,within2002to2009,allCertifications,outstanding) := q
    if meets214g1D && within2002to2009 && allCertifications then outstanding else 0)⟩
def taxLimit : Article "CA:214.17" :=
  ⟨onFacts (fun q : Date × Bool × Nat × Nat =>
    let (levied,eligible,excessTax,alreadyGrantedTax) := q
    oldCap 2013 2017 100000 levied eligible excessTax alreadyGrantedTax)⟩
def assessmentLimit : Article "CA:214.19" :=
  ⟨onFacts (fun q : Date × Bool × Nat × Nat =>
    let (levied,eligible,excessValue,alreadyGrantedValue) := q
    oldCap 2017 2019 20000000 levied eligible excessValue alreadyGrantedValue)⟩
def privateDocumentation : Article "CA:259.14" :=
  ⟨direct (fun covered214Point17 : Bool => covered214Point17) (fun _ => ["List of occupied units claimed","Nonidentifying income, maximum rent and actual rent"])⟩
def increasedIncomeRecords : Article "CA:259.15" :=
  ⟨direct evidenceYear (fun _ => ("Affidavit for qualified increases. No personally identifiable occupant data.",evidenceFields))⟩
end TaxLaw.WelfareLand
