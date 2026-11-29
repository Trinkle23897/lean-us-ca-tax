import TaxLaw.FuelPenalty
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Transaction where
  missingRequiredDisclosure : Bool
  listed : Bool
  naturalPerson : Bool
  taxable : Nat
  relevantTaxDecrease : Nat
  promotedComplianceAndAdministration : Bool
  goodHistoryMistakeOfFactAndEquity : Bool
  rescissionByAuthorizedOfficer : Nat
  deriving Repr,ToJson,FromJson
def ceiling (us : Bool) (x : Transaction) :=
  if us then
    if x.listed then (if x.naturalPerson then 100000 else 200000)
    else if x.naturalPerson then 10000 else 50000
  else
    if x.listed then (if x.naturalPerson then 15000 else 30000)
    else if x.naturalPerson then 5000 else 15000
def rescind (us : Bool) (x : Transaction) :=
  !x.listed && x.promotedComplianceAndAdministration && (us || x.goodHistoryMistakeOfFactAndEquity)
def disclosureFee (us : Bool) (x : Transaction) :=
  if !x.missingRequiredDisclosure || (!us && x.taxable ≤ 200000) then 0 else
  let floor := (if us then 5000 else 1250)*(if x.naturalPerson then 1 else 2)
  let feeHere := min (100*ceiling us x) (max (100*floor) (75*x.relevantTaxDecrease))
  feeHere-(if rescind us x then 100*x.rescissionByAuthorizedOfficer else 0)
def disclose : Article "US:6707A" := ⟨onFacts (disclosureFee true)⟩
def discloseState : Article "CA:19772" := ⟨onFacts (disclosureFee false)⟩
theorem income_gate (x : Transaction) (no : x.taxable ≤ 200000) :
    disclosureFee false x = 0 := by simp [disclosureFee,no]
theorem not_listed_relief (u : Bool) (x : Transaction) (h : x.listed) :
    rescind u x = false := by simp [rescind,h]
structure BothDisclose where
  federal : Transaction
  state : Transaction
  deriving Repr,ToJson,FromJson
structure DisclosureResult where
  federalPenaltyCents : Nat
  statePenaltyCents : Nat
  deriving Repr,ToJson,DecidableEq
def compare (x : BothDisclose) : Except String DisclosureResult := do
  if (x.federal.rescissionByAuthorizedOfficer>0 && !rescind true x.federal) ||
    (x.state.rescissionByAuthorizedOfficer>0 && !rescind false x.state) then
    throw "Rescission outside statutory authorization."
  return ⟨disclosureFee true x.federal,disclosureFee false x.state⟩
def omitted (income : Nat) (listed : Bool) : BothDisclose :=
  let r := Transaction.mk true listed true income 24000 false false 0
  ⟨r,r⟩
structure Adviser where
  failure : Bool
  caNoRequiredAdvanceNotice : Bool
  listed : Bool
  intentional : Bool
  grossBeforeReturn : Nat
def material (us : Bool) (a : Adviser) :=
  if !a.failure || (!us && a.caNoRequiredAdvanceNotice) then 0
  else if a.listed then max 20000000 ((if a.intentional then 75 else 50)*a.grossBeforeReturn)
  else 5000000
def advisor : Article "US:6707" := ⟨onFacts (material true)⟩
def advisorState : Article "CA:19182" := ⟨onFacts (material false)⟩
structure Advisees where
  unexcusedDaysAfterWritten20Business : Nat
  caNoRequiredAdvanceNotice : Bool
  distinctListed18648dFailure : Bool
  grossFromActivity : Nat
def lists (us : Bool) (x : Advisees) :=
  if !us && x.caNoRequiredAdvanceNotice then 0
  else 1000000*x.unexcusedDaysAfterWritten20Business +
    (if !us && x.distinctListed18648dFailure then max 10000000 (50*x.grossFromActivity) else 0)
def recordsDue : Article "US:6708" := ⟨onFacts (lists true)⟩
def recordsState : Article "CA:19173" := ⟨onFacts (lists false)⟩
end TaxLaw.Preparers
