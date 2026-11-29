import TaxLaw.IncorporatedCoverage
import TaxLaw.ExemptCompensation
import TaxLaw.SelfEarnings
namespace TaxLaw.ProtectedLaw
open Lean
open Fringe
deriving instance Repr,ToJson,FromJson for Minister,SE.Ministry
def atHome (ca : Bool) (x : Minister) :=
 if x.ministerialServiceCompensation then some (housing ca x) else none
theorem allowance_limit (ca : Bool) (x : Minister) (v : Nat) :
 atHome ca x=some v ↔ x.ministerialServiceCompensation ∧
 v=x.valueOfResidenceFurnished + min x.designatedRentAllowance
      (if ca then x.actualProvidingHome else min x.furnishedFairRentalIncludingUtilities x.actualProvidingHome) := by
 cases ca <;> simp [atHome,housing] <;> grind
theorem application_4361 (x : SE.Ministry) (v : Nat) :
 SE.irrevocableFrom x=some v ↔ x.qualifiesAndObjects ∧ x.officiallyVerifiedAndApproved ∧
    x.bodyNotifiedWhereRequired ∧ x.pre1967Waiver=false ∧
    x.secondSuchYearReturnDeadlineIncludingExtensions≥x.filingDay ∧ v=x.first400IncludingMinistry := by
 simp [SE.irrevocableFrom];grind
-- One unmarried 35-year-old resident employee in active ministry.
-- Reasonable, designated in advance, no exempt vow, no business
-- deductions, other employers, dependents, other income or relief.
structure ChurchEmployee where
 compensationBesidesHousing : Nat
 home : Minister
 approved? : Option SE.Ministry
 onlyAboveFactsConfirmed : Bool
 deriving Repr,ToJson,FromJson

def active4361 (x : ChurchEmployee) :=
 (x.approved?.bind SE.irrevocableFrom).any (·≤2025)
def earnedCompensation (x : ChurchEmployee) :=
 x.compensationBesidesHousing+x.home.valueOfResidenceFurnished+x.home.designatedRentAllowance
def churchSE (x : ChurchEmployee) : SE.Earnings :=
 let n:=if SE.serves (.ministerOrderPractitioner false (active4361 x))
         then earnedCompensation x else 0
 let f:=SE.employee n ⟨0,0⟩
 let med:=TaxCode.Individual.A.additionalMedicareCore .single 0 f.medicare10k
 ⟨f,SE.employee 0 ⟨0,0⟩,med,0,n,false⟩
theorem payroll_basis (x : ChurchEmployee) :
 (churchSE x).first.profit=if active4361 x then 0 else earnedCompensation x := by
 simp [churchSE,SE.serves,SE.employee];grind

def ministerAGI (ca : Bool) (x : ChurchEmployee) :=
 (earnedCompensation x:Int)-housing ca x.home-SE.adjustment (churchSE x)
def projection (x : ChurchEmployee) : Personal.Input :=
 let b:=Cases.baseline.base
 let d:=(housing false x.home:Int)-housing true x.home
 {base:={b with household:={b.household with wages:=ministerAGI false x},
                california:={b.california with adjustments:=Personal.supportAdjustment b.california.adjustments d}},
  wageBases:=some ⟨⟨0,0⟩,⟨0,0⟩⟩}

structure ClergyReturn where
 federalExclusion : Nat
 californiaExclusion : Nat
 pay : SE.Earnings
 return2025 : Personal.Output
 deriving Repr,ToJson
def clergy (x : ChurchEmployee) : Except String ClergyReturn := do
 if !x.onlyAboveFactsConfirmed || !x.home.ministerialServiceCompensation ||
    (x.home.designatedRentAllowance>0 && x.home.valueOfResidenceFurnished>0) ||
    ministerAGI true x<80000 then
    throw "Check stipulations, advance designation, housing overlap, other earnings or income-sensitive credits"
 let f:=projection x
 let p ← Personal.prepare f
 let e:=churchSE x
 let t:={p with events:={p.events with selfEmployment?:=some e}}
 let r ← Personal.checkOutput f t (Personal.compute f t)
 if r.federal.line.agi != ministerAGI false x || r.california.worldAGI != ministerAGI true x ||
    r.federal.line.seTax != SE.tax e || r.federal.line.additionalMedicare != e.additionalMedicare ||
    r.netTax != r.federal.line.netTax+r.california.netTax then
    throw "Compensation projection, section 164 adjustment, or payroll does not reconcile"
 return ⟨housing false x.home,housing true x.home,e,r⟩
def clergySample (rent : Nat) (allowed : Bool := false) : ChurchEmployee :=
 ⟨100000,⟨true,0,35000,31000,rent⟩,some ⟨true,true,false,allowed,2024,20260415,20250102⟩,true⟩
def clergyNet (rent : Nat) (ex : Bool) := (clergy (clergySample rent ex)).toOption.map (fun v =>
 let r:=v.return2025
 (v.federalExclusion,v.californiaExclusion,SE.tax v.pay,r.federal.line.agi,r.california.worldAGI,
  r.federal.line.netTax,r.california.netTax,r.netTax))
end TaxLaw.ProtectedLaw
