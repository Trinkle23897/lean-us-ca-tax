import TaxLaw.MapEvidence
namespace TaxLaw.RestrictedLand
open SourceReading Procedure Merchants Lean
/-- Enrolled amount in dollars as an exact fraction. Full-value
    assessment under §401. No appraisal of yield, costs or life. -/
inductive Use where
 | historical (ownerOccupiedSingleFamily : Bool) (yearsRemainingLife : Nat)
 | openLand (appraisedRiskAndPerennialAmortBP : Nat)
 deriving Repr,ToJson,FromJson

structure Value where
 top : Nat
 bottom : Nat
 deriving Repr,DecidableEq,ToJson
def capped (r : Value) (dollars : Nat) : Value :=
 ⟨min r.top (dollars*r.bottom),r.bottom⟩
-- LTA 2024/034 and 2024/037, yields in basis points.
def nearestQuarter (sum n : Nat) := ((2*sum + 25*n) / (50*n))*25
def interest : Use → Nat
 | .historical .. => nearestQuarter 635 1
 | .openLand .. => nearestQuarter (143+192+337+429+412) 5
-- Interest and risk in basis points. The reciprocal life component
-- is represented exactly even for useful lives not dividing 10000.
def capitalRate (k : Use) (localBP : Nat) : Value :=
 let annual := localBP+interest k
 match k with
 | .historical owner years => ⟨(annual+(if owner then 400 else 200))*years+10000,10000*years⟩
 | .openLand costs => ⟨annual+costs,10000⟩
structure Land where
 treatment : Use
 restrictionAndAllProceduresMetOnLien : Bool
 sufficientRentEvidenceOfRestrictedGross : Option Nat
 prudentYield : Nat
 allowableOutlaysAndAgAdjustments : Nat
 minimumNetInAgreement : Nat
 assessedPropertyTaxBP : Nat
 comparisonExpresslyProhibited : Bool
 unrestrictedCashValue : Nat
 unrestrictedFactoredBase : Nat
 reducedSpecialZone : Bool
 deriving Repr,ToJson,FromJson
def revenue (x : Land) := x.sufficientRentEvidenceOfRestrictedGross.getD x.prudentYield
def net (x : Land) := max x.minimumNetInAgreement (revenue x-x.allowableOutlaysAndAgAdjustments)
def capitalized (x : Land) : Value :=
 let r := capitalRate x.treatment x.assessedPropertyTaxBP
 ⟨net x*r.bottom,r.top⟩
def taxable (x : Land) :=
 let n := capitalized x
 if x.comparisonExpresslyProhibited then n else
 capped n (min x.unrestrictedCashValue x.unrestrictedFactoredBase)
def farmZone (v : Value) (unrestricted : Nat) : Value :=
 ⟨(capped v unrestricted).top*65,v.bottom*100⟩
theorem normal_bounds (x : Land) (h : x.comparisonExpresslyProhibited=false) :
 (taxable x).top≤(min x.unrestrictedCashValue x.unrestrictedFactoredBase)*(taxable x).bottom ∧
 (taxable x).top≤(capitalized x).top := by simp [taxable,h,capped,Nat.min_le_right,Nat.min_le_left]
theorem floor_income (x : Land) : x.minimumNetInAgreement ≤ net x := Nat.le_max_left _ _
def historical : Use → Bool | .historical .. => true | _ => false
def valid (x : Land) := (capitalRate x.treatment x.assessedPropertyTaxBP).bottom>0 &&
 !(historical x.treatment && x.reducedSpecialZone) && x.restrictionAndAllProceduresMetOnLien &&
 (x.allowableOutlaysAndAgAdjustments≤revenue x || x.minimumNetInAgreement>0)
def initialValue (x : Land) :=
 if x.reducedSpecialZone then farmZone (taxable x) x.unrestrictedFactoredBase else taxable x
def signed (firstSigned accepted recorded day : Date) :=
 day.valid && [firstSigned,accepted,recorded].all (fun d => d.valid && d.stamp≤day.stamp)
def agIncome : Article "CA:423" :=
  ⟨direct (fun x : Land => valid x && !historical x.treatment) taxable⟩
def security : Article "CA:423.4" :=
  ⟨direct (fun x : Land => valid x && x.reducedSpecialZone) initialValue⟩
def restriction : Article "CA:439" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (statutoryHistoricContract,effective) := q
    statutoryHistoricContract && effective)⟩
def qualifies : Article "CA:439.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (governmentCodeQualification,contract) := q
    governmentCodeQualification && contract)⟩
def mills : Article "CA:439.2" :=
  ⟨direct (fun x : Land => valid x && historical x.treatment) taxable⟩
def historicRecord : Article "CA:439.4" :=
  ⟨onFacts (fun q : Date × Date × Date × Date =>
    let (signedOn,accepted,recorded,lien) := q
    signed signedOn accepted recorded lien)⟩
def priorSubmission : Article "CA:430.5" :=
  ⟨onFacts (fun q : Date × Date × Date × Date × Date =>
    let (signedOn,accepted,recorded,lien,proposalOrReferral) := q
    signed signedOn accepted recorded lien && proposalOrReferral.valid && proposalOrReferral.stamp ≤ (California.Date.mk (lien.year-1) 10 15).stamp)⟩
end TaxLaw.RestrictedLand
