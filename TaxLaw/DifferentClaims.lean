import TaxLaw.TwoReturns
namespace TaxLaw.ParentLaw
open Lean
def noticeGiven (n : Nat) : FamilyYear :=
  let x := twoClaims 146 true
  let change := fun (d : Form8332) =>
    {d with effectiveRevocationCopyAttached := true,
            declaration := {d.declaration with revocationCovers2025AndReasonableWrittenNoticeYear:=some n}}
  {x with family := {x.family with document := x.family.document.map change}}
def withParentSupport (outside : Nat) : FamilyYear :=
   let x := twoClaims 146 true
   {x with family := {x.family with unrelatedSupport := outside}}
def employerPays (fee : Nat) : FamilyYear :=
   let x := twoClaims 146 true
   {x with onTopOfWages := fee, qualifiedProgramAssistedOnlyEligibleBills := true,
           custodialCare := [{(PersonalCredit.center true).event with paid := 8000}]}
def smallerIncome (work investment : Nat) : FamilyYear :=
   let x := twoClaims 146 false
   let c := x.family
   let care := if work == 0 then [] else x.custodialCare
   {x with family := {c with first := {c.first with wage:=work, taxableDepositInterest:=investment}},custodialCare:=care}
def paysHalf (who : Bool) : FamilyYear :=
   let x := twoClaims 146 true
   let c := x.family
   let y := adult c who
   let z := {y with home:={y.home with paid:=y.home.total/2}}
   {x with family := if who then {c with first:=z} else {c with second:=z}}
def suppliesITIN (child : Bool) : FamilyYear :=
   let x := twoClaims 146 false
   let c := x.family
   {x with family:=if child then {c with childEmploymentSSN:=false}
                   else {c with first:={c.first with employmentSSN:=false}}}
def neighboringDaycare : FamilyYear :=
   {(twoClaims 146 true) with custodialCare:=[(PersonalCredit.center false).event]}
end TaxLaw.ParentLaw
