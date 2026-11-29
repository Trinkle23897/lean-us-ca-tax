import TaxLaw.InRem
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
structure GovernmentSuit where
  secretaryAuthorizes : Bool
  authorizedAGDirection : Bool
  refusalOrNeglect : Bool
  levyAlreadyMade : Bool
  secretaryRequestsLienSuit : Bool
def mayBegin (x : GovernmentSuit) := x.secretaryAuthorizes && x.authorizedAGDirection
def mayPursueLien (x : GovernmentSuit) := mayBegin x && x.secretaryRequestsLienSuit && x.refusalOrNeglect
def consentToCollection : Article "US:7401" := ⟨onFacts mayBegin⟩
def districtEnforcement : Article "US:7402" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_usCivilSuit,_necessaryOrAppropriate) => "Injunctive and other enforcement orders within district court authority. Remedies cumulative.")⟩
def lienSuit : Article "US:7403" :=
  ⟨direct mayPursueLien (fun _ => "US district court. Join all lienholders and claimants.")⟩
theorem independent_levy (x : GovernmentSuit) :
    mayPursueLien {x with levyAlreadyMade := false} = mayPursueLien {x with levyAlreadyMade := true} := rfl
def unpaidEstate : Article "US:7404" :=
  ⟨direct (fun unpaidAtDueDate : Bool => unpaidAtDueDate)
     (fun _ => "Collect estate tax under general law or proceed against estate property.")⟩
def suitProceeds : Article "US:7406" :=
  ⟨onFacts (fun judgmentOrRecoveryForTaxCostForfeiturePenalty : Nat =>
    (judgmentOrRecoveryForTaxCostForfeiturePenalty, "Pay Secretary as internal revenue collections."))⟩
structure Injunction where
  secretaryRequested : Bool
  properSuitAndCoveredConductFoundByCourt : Bool
  appropriateToPreventRecurrence : Bool
  repeatedOrContinuous : Bool
  lesserOrderInsufficient : Bool
def specified (x : Injunction) :=
 x.secretaryRequested && x.properSuitAndCoveredConductFoundByCourt && x.appropriateToPreventRecurrence
def preparerOrder : Article "US:7407" :=
 ⟨direct specified (fun x => (true,x.repeatedOrContinuous && x.lesserOrderInsufficient))⟩
def promoterOrder : Article "US:7408" :=
 ⟨direct specified (fun _ => "May enjoin specified conduct or other penalty activity.")⟩
def politicalOrder : Article "US:7409" :=
 ⟨direct (fun q : Bool × Bool × Bool × Bool => q.1 && q.2.1 && q.2.2.1 && q.2.2.2)
    (fun (_requestFor501c3,_ceaseNotice,_personalFlagrancyFinding,_personalReliefFinding) =>
       "US action for political expenditure injunction may commence.")⟩
def collectionVenue : Article "US:7410" := ⟨Remedy.references ["ch64","28 USC 1396","28 USC 1395"]⟩
inductive StatutoryStay where
  | spouse6015e | notice6212ac | deficiency6213a | firm6232c | review6330e1 | divisible6331i
  | fund6672c | preparer6694c | levy7426ab1 | urgent7429b | status7436
def generalBar (suitPurposeToRestrain : Bool) (applicable : Option StatutoryStay) :=
   suitPurposeToRestrain && applicable.isNone
def injunctiveBar : Article "US:7421" :=
  ⟨onFacts (fun q : Bool × Option StatutoryStay => generalBar q.1 q.2)⟩
theorem enumerated_exception (e : StatutoryStay) : generalBar true (some e) = false := rfl
def employeeReimbursement : Article "US:7423" :=
  ⟨onFacts (fun q : Nat × Nat =>
     let (recoveryOnOfficialPerformance,suitCosts) := q
     recoveryOnOfficialPerformance+suitCosts)⟩
def intervene : Article "US:7424" :=
  ⟨direct (fun q : Bool × Bool => !q.1 && q.2) (fun (_alreadyParty,_claimsLienOnSubject) =>
    "United States may intervene. Apply 28 USC 2410 except subsection b.")⟩
-- §7425(d)(1) read with 26 CFR §301.7425-4(a)(1)-(3).
-- The local period concerns other secured creditors, not the former owner.
def federalWindow (subBRealtyForPrior entitled discharged : Bool) (localDays : Nat) :=
 if subBRealtyForPrior && entitled && discharged then some (max 120 localDays) else none
def governmentRedemption : Article "US:7425" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (qualifyingRealtySale,entitled,discharged,localSecuredCreditorDays) := q
    federalWindow qualifyingRealtySale entitled discharged localSecuredCreditorDays)⟩
def preparerProof : Article "US:7427" :=
 ⟨direct (fun willfulUnderstatementIssue6694b : Bool => willfulUnderstatementIssue6694b)
   (fun _ => "Secretary bears proof.")⟩
def qualifiedContractor : Article "US:7433A" :=
  ⟨direct (fun qualifiedCollectionConduct6306b : Bool => qualifiedCollectionConduct6306b)
    (fun _ => "Apply modified 7433 to contractor alone. Nonexclusive. Omit c, d(1) and e.")⟩
def courtLinks : Article "US:7437" :=
 ⟨Remedy.references ["11 USC 505","11 USC 523","11 USC 545 and 724","11 USC 1328",
   "28 USC 2410","31 USC 3713(a)","28 USC 2411(a)","7482","28 USC 2463"]⟩
end TaxLaw.Proceedings
