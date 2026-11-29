import TaxLaw.InterestOnTax
import TaxLaw.ResidencyFlow

namespace TaxLaw.Reciprocal
open Lean SourceReading
open California (OtherState otherStateCredit)

structure StateFacts where
  code : String
  filerResidentOfOtherState : Bool
  sourcedThereUnderCARulesAndTaxedRegardlessOfDomicile : Bool
  official17014b : Bool
  otherStateGroup18535Return : Bool
  groupAllowsCreditForCA : Bool
  californiaGroupNonresident : Bool
  dcUnincorporatedBusinessTax : Bool
  nhBusinessProfitsOrTNExcise : Bool
  illegalDiscrimination : Bool
  deriving Repr, ToJson, FromJson

/-- FTB 2025 Schedule S, sections C and D. Test the elected
    jurisdiction and tax type. Other states' amounts are inputs. -/
def ordinaryList : List String :=
  ["AL","AS","AR","CO","CT","DE","GA","HI","ID","IL","IN","IA","KS","KY","LA","ME",
   "MD","MA","MI","MN","MS","MO","MT","NE","NJ","NM","NY","NC","ND","OH","OK","PA",
   "PR","RI","SC","UT","VT","VI","WV","WI"]
def reverseList := ["AZ","GU","OR","VA"]

def recognized (x : StateFacts) :=
  (ordinaryList++reverseList++["DC","NH","TN","AK","FL","NV","SD","TX","WA","WY"]).contains x.code

def usualResident (x : StateFacts) :=
  ordinaryList.contains x.code || (x.code == "VA" && x.filerResidentOfOtherState) ||
    (x.code == "DC" && (x.filerResidentOfOtherState || x.dcUnincorporatedBusinessTax)) ||
    (["NH","TN"].contains x.code && x.nhBusinessProfitsOrTNExcise)

def eligible (here : Bool) (x : StateFacts) :=
  !x.illegalDiscrimination &&
  if here then
    (x.sourcedThereUnderCARulesAndTaxedRegardlessOfDomicile || x.official17014b) &&
    (if x.otherStateGroup18535Return then
      !x.groupAllowsCreditForCA && (usualResident x || ["AZ","OR","VA"].contains x.code)
     else usualResident x)
  else !x.californiaGroupNonresident && x.filerResidentOfOtherState && reverseList.contains x.code

def denied : Article "CA:18011" := ⟨direct StateFacts.illegalDiscrimination (fun _ => (0:Nat))⟩

theorem discrimination (s : StateFacts) (r : Bool) (i : s.illegalDiscrimination) :
    eligible r s = false := by simp [eligible,i]

inductive Source where
  | individual | partnership
  | sCorp (stateDoesNotOfferSElection orTaxedAndSElected : Bool)
  deriving Repr, FromJson, ToJson

def allowedGross : Source → Bool
  | .sCorp unavailable made => unavailable || made
  | _ => false

inductive Basis where
  | netIncome | grossIncome | other | alternativeMinimum | builtInGains | excessPassive
  deriving Repr, ToJson, FromJson

structure Payment where
  whoPaid : Source
  taxBase : Basis
  paidNetOfAllCredits : Nat
  ownerUnits : Nat
  totalUnits : Nat
  deriving Repr, ToJson, FromJson

def qualifyingTax (x : Payment) :=
  match x.taxBase with
  | .grossIncome => allowedGross x.whoPaid
  | .netIncome => match x.whoPaid with | .sCorp .. => allowedGross x.whoPaid | _ => true
  | _ => false

def paid (x : Payment) :=
  if qualifyingTax x then (x.ownerUnits*x.paidNetOfAllCredits+x.totalUnits/2)/x.totalUnits else 0

def reasonable (x : Payment) :=
  x.totalUnits > 0 && x.ownerUnits ≤ x.totalUnits &&
    (match x.whoPaid with | .individual => x.ownerUnits == x.totalUnits | _ => true)

def sharedTax : Article "CA:18006" := ⟨direct reasonable paid⟩

theorem amt_out (x : Payment) : paid {x with taxBase := .alternativeMinimum} = 0 := rfl

structure Overlap where
  authority : StateFacts
  tax : Payment
  californiaAmount : Nat
  otherAmount : Nat
  adjustedIncomeTaxedThere : Nat
  deriving Repr, ToJson, FromJson

def item (c : Overlap) : OtherState :=
  ⟨c.californiaAmount,c.otherAmount,c.adjustedIncomeTaxedThere,paid c.tax⟩

def isCovered (here : Bool) (c : Overlap) := eligible here c.authority && qualifyingTax c.tax

def worksheet (here : Bool) := direct
  (fun p : Nat × Nat × Overlap => isCovered here p.2.2 && reasonable p.2.2.tax && p.2.2.adjustedIncomeTaxedThere > 0)
  (fun p => otherStateCredit (item p.2.2) p.1 p.2.1)

def residents : Article "CA:18001" := ⟨worksheet true⟩
def visitors : Article "CA:18002" := ⟨worksheet false⟩

structure Fiduciary where
  caTaxesEstateOrTrustWithoutRegardToSource : Bool
  otherStateTaxesEstateOrTrustWithoutRegardToSource : Bool
  caResidentBeneficiaryTaxedUnderChapter9 : Bool
  illegalDiscrimination : Bool
  incomeHere : Nat
  taxHere : Nat
  overlap : OtherState

def dual (x : Fiduciary) :=
  x.caTaxesEstateOrTrustWithoutRegardToSource && x.otherStateTaxesEstateOrTrustWithoutRegardToSource

def trustResident : Article "CA:18003" := ⟨direct (fun _ => true) (fun x : Fiduciary =>
  (x.caTaxesEstateOrTrustWithoutRegardToSource,x.otherStateTaxesEstateOrTrustWithoutRegardToSource))⟩

/-- Use just the overlap reported by the beneficiary on one
    return and taxed to the trust or estate on the other. -/
def trustShare (person : Bool) := direct (fun x : Fiduciary => !x.illegalDiscrimination &&
  (if person then x.caResidentBeneficiaryTaxedUnderChapter9 else dual x))
  (fun x => otherStateCredit x.overlap x.taxHere x.incomeHere)

def bothStates : Article "CA:18004" := ⟨trustShare false⟩
def beneficiary : Article "CA:18005" := ⟨trustShare true⟩

end TaxLaw.Reciprocal
