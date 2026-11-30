import TaxLaw.ReadingEveryParagraph
import TaxLaw.CollectorBooks

namespace TaxLaw.RealtyCollectionsLaw
open Lean California CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive Effect where
  | instruction (rule : String)
  | review (question : String)
  | cents (amount : Nat)
  | date (day : Date)
  | closes (whenDue : Secured.Moment)
  | count (n : Nat)
  | installments (firstCents secondCents : Nat)
  | payment (chargesPaid principalPaid delinquentBalance : Nat)
  | signedDollars (amount : Int)
  | fractionalDollars (numerator denominator : Nat)
  deriving Repr,ToJson,DecidableEq

abbrev Entry := Norm Effect
def requires (yes : Bool) (message : String) : Entry := clause yes False (.instruction message)
def subjectTo (yes exception : Bool) (message : String) : Entry := clause yes exception (.instruction message)
def pending (yes : Bool) (message : String) : Entry := clause yes False (.review message)
def amount (yes : Bool) (cents : Nat) : Entry := clause yes False (.cents cents)
def atDate (yes : Bool) (d : Date) : Entry := clause (yes && d.valid) False (.date d)

structure CountyElection where
  parcelInResolvingCounty : Bool
  orderedBySupervisors : Bool
  beforeRequiredComputation : Bool
  reversedForThisYear : Bool
  deriving Repr,ToJson,FromJson

def splitPersonal (e : CountyElection) :=
  e.parcelInResolvingCounty && e.orderedBySupervisors && e.beforeRequiredComputation &&
    !e.reversedForThisYear

structure SecuredPrincipal where
  election : CountyElection
  realCents : Nat
  personalCents : Nat
  oddCentToSecond : Bool
  paymentDate : Date
  firstSeparatelyPaid : Bool
  currentRollInDefault : Bool
  earlierDateFixedByCollector : Option Date
  adoptedDiscountedSecondCents : Option Nat
  deriving Repr,ToJson,FromJson

def halves (b : SecuredPrincipal) :=
  Property.installments b.realCents b.personalCents b.oddCentToSecond (splitPersonal b.election)

theorem preserve_real_and_personal (b : SecuredPrincipal) :
    (halves b).1+(halves b).2=b.realCents+b.personalCents :=
  Property.installments_preserve ..

def collectionOpens (b : SecuredPrincipal) :=
  let first := Secured.dueDate false
  let d := b.earlierDateFixedByCollector.getD first
  d.valid && 20250701 ≤ d.stamp && d.stamp ≤ first.stamp &&
    b.paymentDate.valid && d.stamp ≤ b.paymentDate.stamp && b.paymentDate.stamp ≤ 20260630

def secondDiscount (b : SecuredPrincipal) :=
  let second := (Property.installments b.realCents 0 b.oddCentToSecond false).2
  if collectionOpens b && !b.currentRollInDefault &&
     b.paymentDate.stamp ≤ (Secured.dueDate false).stamp then
    b.adoptedDiscountedSecondCents.filter (· ≤ second)
  else none

def paySeparately (b : SecuredPrincipal) (alternative : Bool) : List Entry :=
  let current := collectionOpens b && splitPersonal b.election == alternative
  [subjectTo current b.currentRollInDefault "Accept the full current tax from the first due date.",
   subjectTo current b.currentRollInDefault "Accept the first installment separately.",
   subjectTo current (b.currentRollInDefault || !b.firstSeparatelyPaid) "Accept the second installment separately.",
   requires (current && !b.currentRollInDefault)
     "Accept current taxes despite prior delinquency. Any sale satisfying a prior default lien remains valid."]

inductive DueQuestion where
  | ordinaryNovember (b : SecuredPrincipal)
  | ordinaryFebruary (b : SecuredPrincipal)
  | ordinarySequence (b : SecuredPrincipal)
  | earlyDiscount (b : SecuredPrincipal)
  | advanceDate (b : SecuredPrincipal)
  | countyElection (e : CountyElection)
  | securedLandCharge (e : CountyElection) (landLien collectedWithSecuredTaxes : Bool)
      (total : Nat) (oddCentToSecond : Bool)
  | chosenNovember (b : SecuredPrincipal)
  | chosenFebruary (b : SecuredPrincipal)
  | chosenSequence (b : SecuredPrincipal)
  deriving Repr,ToJson,FromJson

def duesPlan : DueQuestion → Plan Effect
  | .ordinaryNovember b =>
    let usual := !splitPersonal b.election
    ⟨"2605",[[atDate usual (Secured.dueDate false),amount usual (halves b).1],
       [amount usual b.personalCents],[amount usual ((halves b).1-b.personalCents)]]⟩
  | .ordinaryFebruary b =>
    ⟨"2606",[[atDate (!splitPersonal b.election) (Secured.dueDate true),
              amount (!splitPersonal b.election) (halves b).2]]⟩
  | .ordinarySequence b => ⟨"2607",[paySeparately b false]⟩
  | .earlyDiscount b =>
    let d := secondDiscount b
    ⟨"2607.1",[[amount d.isSome (d.getD 0),
       requires d.isSome "Accept this board-established amount for the real-property second installment."] ]⟩
  | .advanceDate b => ⟨"2608",[[atDate (b.earlierDateFixedByCollector.isSome &&
       (b.earlierDateFixedByCollector.getD (Secured.dueDate false)).stamp < 20251101)
       (b.earlierDateFixedByCollector.getD (Secured.dueDate false))]]⟩
  | .countyElection e =>
    ⟨"2700",[[subjectTo (e.parcelInResolvingCounty && e.orderedBySupervisors && e.beforeRequiredComputation)
        e.reversedForThisYear "Apply Chapter 3 in this county in place of §§2605–2607, 2617, 2618, 2621 and 2624 until reversed."]]⟩
  | .securedLandCharge e land onRoll n odd =>
    let split := Property.installments n 0 odd true
    ⟨"2700.1",[[clause (splitPersonal e && land && onRoll) False (.installments split.1 split.2)]]⟩
  | .chosenNovember b =>
    ⟨"2701",[[atDate (splitPersonal b.election) (Secured.dueDate false), amount (splitPersonal b.election) (halves b).1]]⟩
  | .chosenFebruary b =>
    ⟨"2702",[[atDate (splitPersonal b.election) (Secured.dueDate true),amount (splitPersonal b.election) (halves b).2]]⟩
  | .chosenSequence b => ⟨"2703",[paySeparately b true]⟩

abbrev securedDuesRule := readPlan duesPlan
theorem securedDues_cases (k : String) (x : DueQuestion) (r : Judgments Effect) :
    resolve (securedDuesRule k) x=some r ↔ permits (securedDuesRule k) x r := prescribed_effect _ _ _

def principalExample (alternate : Bool) : SecuredPrincipal :=
  ⟨⟨true,alternate,true,false⟩,625001,87500,false,⟨2025,11,1⟩,true,false,
    some ⟨2025,10,15⟩,some 310000⟩

theorem odd_cent_and_county_election :
    halves (principalExample false) = (400001,312500) ∧
    halves (principalExample true) = (356251,356250) ∧
    secondDiscount (principalExample false) = some 310000 ∧
    secondDiscount {(principalExample false) with paymentDate := ⟨2025,11,2⟩} = none := by decide +kernel
end TaxLaw.RealtyCollectionsLaw
