import TaxLaw.EstateExpense
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

structure DomesticTrust where
  eligibleUSTrusteeRequiredOrRegulatoryException : Bool
  usTrusteeWithholdingRight : Bool
  collectionRequirements : Bool
  timelyIrrevocablyElected : Bool
  properPassingOrTimelyReassignment : Bool
  deriving Repr, ToJson, FromJson
def secured (s : DomesticTrust) := s.eligibleUSTrusteeRequiredOrRegulatoryException &&
    s.usTrusteeWithholdingRight && s.collectionRequirements && s.timelyIrrevocablyElected &&
    s.properPassingOrTimelyReassignment
inductive EstateTitle where
  | outright
  | terminableButNoOtherDisqualifyingInterest
  | onlyDeath (commonDisasterOrAtMostSixMonths didNotTerminate : Bool)
  | aloneUnconditionalLifetimePower (allIncomeAtLeastAnnually noCompetingPower : Bool)
  | qtip (allIncomeAtLeastAnnually noOtherAppointmentLifetime qualifyingElectionOrDeemed : Bool)
  | charitableRemainderSpouseOnly
  | unqualified
  deriving Repr, ToJson, FromJson
def qualifiedSpouseTitle (duringLife : Bool) : EstateTitle → Bool
  | .outright | .terminableButNoOtherDisqualifyingInterest | .charitableRemainderSpouseOnly => true
  | .onlyDeath p q => !duringLife && p && q
  | .aloneUnconditionalLifetimePower p q => p && q
  | .qtip p q z => p && q && z
  | .unqualified => false

-- Single portion, separately appraised after all taxes, obligations,
-- and nonqualifying assets. No treaty or joint noncitizen annuity.
structure SpouseTransfer where
  spouseAndInterestPasses : Bool
  netValue : Nat
  personCitizen : Bool
  naturalizedBeforeEstateReturnContinuouslyResident : Bool
  trust : Option DomesticTrust
  title : EstateTitle
  deriving Repr, ToJson, FromJson
def spouseAllows (living : Bool) (p : SpouseTransfer) :=
  p.spouseAndInterestPasses && qualifiedSpouseTitle living p.title &&
  (p.personCitizen || (!living && (p.naturalizedBeforeEstateReturnContinuouslyResident || p.trust.any secured)))
def spouseValue (living : Bool) (p : SpouseTransfer) := if spouseAllows living p then p.netValue else 0
def survivorTitle : Article "US:2056" := ⟨direct (fun _ => true) (spouseValue false)⟩
def spouseGift : Article "US:2523" :=
  ⟨direct SpouseTransfer.spouseAndInterestPasses (fun v =>
    (spouseValue true v,if !v.personCitizen && qualifiedSpouseTitle true v.title then 190000 else 19000))⟩
theorem trust_only_at_death (p : SpouseTransfer) (h : p.personCitizen = false) :
    spouseValue true p = 0 := by simp [spouseValue,spouseAllows,h]

structure PriorQTIP where
  deductionAllowedOnEarlierTransfer : Bool
  qualifyingLifeInterest : Bool
  partOrWholeDispositionUnder2519 : Bool
  netProperty : Nat
  allLifeInterest : Nat
  deriving Repr, ToJson, FromJson
def disposition (q : PriorQTIP) :=
  q.deductionAllowedOnEarlierTransfer && q.qualifyingLifeInterest && q.partOrWholeDispositionUnder2519
def atSecondDeath (q : PriorQTIP) :=
  if q.deductionAllowedOnEarlierTransfer && q.qualifyingLifeInterest && !q.partOrWholeDispositionUnder2519
  then q.netProperty else 0
def disposeRest (q : PriorQTIP) := if disposition q then q.netProperty-q.allLifeInterest else 0
def qtipEstate : Article "US:2044" := ⟨direct (fun _ => true) atSecondDeath⟩
def qtipRemainder : Article "US:2519" := ⟨direct disposition disposeRest⟩
theorem no_qtip_twice (p : PriorQTIP) :
    disposeRest p = 0 ∨ atSecondDeath p = 0 := by
  cases h : p.partOrWholeDispositionUnder2519 <;> simp [atSecondDeath,disposeRest,disposition,h]

-- §2516 deals with consideration; a divorce decree need not
-- separately approve the agreement. Verify exact civil endpoints.
def adequate (agreement divorce : Date) (written spouseSettlement reasonableMinorSupport : Bool) :=
  written && (spouseSettlement || reasonableMinorSupport) &&
   (later divorce 12).stamp ≥ agreement.stamp && divorce.stamp < (later agreement 24).stamp
def maritalSettlement : Article "US:2516" :=
  ⟨direct (fun q : Date × Date × Bool × Bool × Bool => q.1.valid && q.2.1.valid)
    (fun (a,d,w,s,m) => (adequate a d w s m,adequate a d w s false))⟩
end TaxLaw.Succession
