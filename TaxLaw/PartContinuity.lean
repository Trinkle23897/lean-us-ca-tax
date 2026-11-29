import TaxLaw.PartYear

namespace TaxLaw.Conform
open SourceReading
open California (Date)

def code1954 (company : Bool) (amendment : Date) :=
  if company then (11,1949,557,decide (amendment.stamp < 19541231))
  else (10,1943,659,decide (amendment.stamp < 19550101))

def previousCode : Article "CA:17024" := ⟨direct Date.valid (code1954 false)⟩
def previousCompany : Article "CA:23051" := ⟨direct Date.valid (code1954 true)⟩

inductive PriorItem where | act | right | civilSuit | civilProceeding | liability
def repealRule := direct (fun x : PriorItem × Date × Date =>
  x.2.1.valid && x.2.2.valid && x.2.1.stamp < x.2.2.stamp)
  (fun x => (x.1,"Unaffected by repeal, same enforcement as before"))
def repealPersonal : Article "CA:17029" := ⟨repealRule⟩
def repealCompany : Article "CA:23053" := ⟨repealRule⟩

inductive Transition where
  | priorCreditLossOrExcessContribution (entitled : Bool) (priorRemainingYears : Option Nat)
  | basis (acquired : Nat) (adjustmentYear : Nat)
  | alternativeMinimumTax (incomeYear : Nat)

inductive Retained where
  | carry (sameYears : Option Nat)
  | acquisitionBasis (underYear : Nat) (adjustByPre1987Act : Bool)
  | taxOnPreferences
  deriving DecidableEq

def preserved (company : Bool) : Transition → Option Retained
  | .priorCreditLossOrExcessContribution entitled years => if entitled then some (.carry years) else none
  | .basis acquired year =>
    if acquired < 1987 then some (.acquisitionBasis acquired (year < 1987)) else none
  | .alternativeMinimumTax year => if company && year == 1987 then some .taxOnPreferences else none

def continuing (company : Bool) := direct (fun x => (preserved company x).isSome) (preserved company)
def priorIndividuals : Article "CA:17029.5" := ⟨continuing false⟩
def priorCompanies : Article "CA:23051.7" := ⟨continuing true⟩

theorem basis_spans_reform (company : Bool) (acquired : Nat) (whereBefore : acquired < 1987) :
    preserved company (.basis acquired 1986) = some (.acquisitionBasis acquired true) ∧
    preserved company (.basis acquired 1987) = some (.acquisitionBasis acquired false) := by
  simp [preserved,whereBefore]

structure PriorLaw where
  referenceAppliesToTime : Bool
  counterpartApplies : Bool
  refersOrDependsOnEarlierPeriod : Bool
  appropriateConsistentWithPurpose : Bool
  counterpart : String

def oldReference := direct (fun x : PriorLaw => !x.referenceAppliesToTime && x.counterpartApplies)
  PriorLaw.counterpart
def relatedReference := direct (fun x : PriorLaw => x.refersOrDependsOnEarlierPeriod &&
  x.appropriateConsistentWithPurpose && x.counterpartApplies) PriorLaw.counterpart

def convert1954 : Article "CA:17030" := ⟨oldReference⟩
def convertPrior : Article "CA:17031" := ⟨relatedReference⟩
def convertCompany1954 : Article "CA:23054" := ⟨oldReference⟩
def convertCompanyPrior : Article "CA:23055" := ⟨relatedReference⟩

def unchangedByHeading {α : Type} (meaning : α) (_heading : String) := meaning
def personalHeading : Article "CA:17032" :=
  ⟨direct (fun _ : String × String => true) (fun x => unchangedByHeading x.1 x.2)⟩
def companyHeading : Article "CA:23056" := ⟨personalHeading.rule⟩

theorem change_heading {α : Type} (scope : α) (old revised : String) :
    unchangedByHeading scope old = unchangedByHeading scope revised := rfl

structure Invalidation where
  reasonablySeparable : Bool
  adjudgedUnconstitutional : Bool
  thisPortion : Bool
  applicationOnly : Bool
  samePersonAndCircumstances : Bool

def preservesRest (x : Invalidation) :=
  x.reasonablySeparable && x.adjudgedUnconstitutional &&
    (!x.thisPortion || (x.applicationOnly && !x.samePersonAndCircumstances))

def severable : Article "CA:17033" :=
  ⟨includes preservesRest "Unaffected by this constitutional ruling"⟩
def severableCompany : Article "CA:23057" := ⟨severable.rule⟩

def anyMail (expressOverride firstClass prepaid : Bool) :=
  !expressOverride && firstClass && prepaid

def notice : Article "CA:17036" :=
  ⟨includes (fun f : Bool × Bool × Bool => anyMail f.1 f.2.1 f.2.2) "Permitted means of giving notice"⟩
def companyNotice : Article "CA:23059" := ⟨notice.rule⟩

def relatedLaws (company : Bool) :=
  ["BPC 9891 ff.","RTC Part 10.2","RTC Part 10.7","Gov. 15700-15702.1"] ++
  if company then ["Corp. 1502, 2204-2206, 6210, 6810, 8210, 8810","Corp. 2104, 191(d)",
    "RTC Part 10","RTC Part 18"]
  else ["RTC Part 10.5","RTC Part 11","BPC 7464.5 ff."]

def outsideLaws : Article "CA:17037" := ⟨includes (relatedLaws false).contains "Listed related law"⟩
def outsideCompany : Article "CA:23060" := ⟨includes (relatedLaws true).contains "Listed related law"⟩

end TaxLaw.Conform
