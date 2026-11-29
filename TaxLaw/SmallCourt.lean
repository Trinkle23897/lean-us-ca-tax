import TaxLaw.Declaratory
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
inductive ClaimKind where
  | incomeYear | estate | giftYear | coveredExcisePeriodOrEvent | employmentQuarter
  | collection | spouse | abatement
  deriving Repr, DecidableEq, ToJson, FromJson
structure UnitClaim where
  amount : Nat
  coveredAdditions : Nat
  overpayment : Nat
  deriving Repr, ToJson, FromJson
structure Trial where
  kind : ClaimKind
  units : List UnitClaim
  elected : Bool
  previousCourtConcurrence : Bool
  partyAskedBeforeFinal : Bool
  courtFindsGroundsToBelieveSufficientExcess : Bool
  courtDiscontinued : Bool
  properProceedingAllStatutoryUnitsAndOtherRulesChecked : Bool
  deriving Repr, ToJson, FromJson
def aggregate : ClaimKind → Bool
  | .collection | .spouse | .abatement => true
  | _ => false
def controverted (u : UnitClaim) := u.amount+u.coveredAdditions
def largestTest (k : ClaimKind) (us : List UnitClaim) :=
  if aggregate k then (us.map controverted).sum
  else us.foldl (fun m u => max m (max (controverted u) u.overpayment)) 0
theorem units_differ (n : Nat) :
    largestTest .incomeYear [⟨n,0,0⟩,⟨n,0,0⟩] = n ∧
    largestTest .collection [⟨n,0,0⟩,⟨n,0,0⟩] = n+n := by
  simp [largestTest,controverted,aggregate]
structure ProcedureResult where
  comparedWith50000 : Nat
  within : Bool
  mayDiscontinue : Bool
  proceedsUnderSmallCase : Bool
  statutoryOtherCourtReviewBarIfEnteredHere : Bool
  precedentBarEvenForSamePartyAndDetermination : Bool
  deriving Repr, DecidableEq, ToJson
def choice (x : Trial) : ProcedureResult :=
  let n := largestTest x.kind x.units
  let b : Bool := n ≤ 50000
  let chosen := b && x.elected && x.previousCourtConcurrence
  let can := chosen && x.partyAskedBeforeFinal && x.courtFindsGroundsToBelieveSufficientExcess
  let r := chosen && !(can && x.courtDiscontinued)
  ⟨n,b,can,r,r,r && x.kind != .employmentQuarter⟩
def smallCase : Article "US:7463" := ⟨direct (fun x : Trial => x.kind != .employmentQuarter) choice⟩
theorem no_concurrence (x : Trial) (h : x.previousCourtConcurrence=false) :
    (choice x).statutoryOtherCourtReviewBarIfEnteredHere=false := by
  simp [choice,h]
def trialProcedure (x : Trial) : Except String ProcedureResult := do
  let out := choice x
  if !x.properProceedingAllStatutoryUnitsAndOtherRulesChecked || x.units.isEmpty ||
     (x.kind == .estate && x.units.length != 1) ||
     (x.courtDiscontinued && !out.mayDiscontinue) ||
     (aggregate x.kind && x.units.any (fun u => u.coveredAdditions + u.overpayment > 0)) ||
     (x.kind == .employmentQuarter && x.units.any (fun u => u.overpayment > 0)) then
    throw "Verify distinct statutory units, penalties, employment totals, availability and orders."
  return out
def twoYears (kind : ClaimKind) (first : Nat := 42000) (addition : Nat := 0) : Trial :=
 ⟨kind,[⟨first,addition,0⟩,⟨19000,0,0⟩],true,true,false,false,false,true⟩
end TaxLaw.Proceedings
