import TaxLaw.CreditArticles
namespace TaxLaw.FilingCredit
open Lean
structure PrintedPair where
  limits : CreditLevels
  amountsBeforeOtherTests : TableLines
  californiaUnadjustedLookupAtEarned : Int
  alternativeFitAtEarned : Int
  deriving ToJson, Repr, DecidableEq

def showBand (q : Band) : Except String PrintedPair := do
  return ⟨←levels q.employmentChildren,band q,
    California.earnedTable q.earnedCA q.caChildren,compressed q.caChildren q.earnedCA⟩

def quote (n : Nat) (joint : Bool) (amount : Int) : Band := ⟨n,n,joint,amount,amount,amount⟩
abbrev householdTax := Personal.calculate

def releaseOtherChild : Worksheet :=
  let x := worksheetSample true
  let c := (identification workId).record
  let released := {c with
    dependent152 := false, qualifyingChild152IncludingAnyRelease := false, wouldBeDependentButForRelease := true}
  {x with members := [(1,released)]}

def dutiesFY := StateTask.report .foster
def dutiesEIC := StateTask.report .earned
def notify (request ssn : Bool) := StateTask.taxpayer true request ssn
def program (approval purpose : Bool) := StateTask.checkUse approval true true approval purpose
def emergency (foster : Bool) :=
  StateTask.rule (if foster then .foster else .earned) (.regulation true) true true false
def ab102 := StateTask.payment enacted2025 1176
def noOverride := StateTask.payment {enacted2025 with overrideBp := none} 1176
def poverty := StateTask.estimate 9000 25000 2800 5000
end TaxLaw.FilingCredit
