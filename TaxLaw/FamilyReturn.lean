import TaxLaw.EarnedCategories
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual PersonalCredit

/-- Synthetic household, US and CA full-year adults. The unclaimed
    outside support is not earned income. No actual TINs. -/
def clear : Denied := ⟨none,none,false,false⟩
def filing (headId : Number) (amounts : ExcludedPay := {}) : Details :=
  ⟨⟨headId,amounts⟩,none,clear,clear,clear,true⟩

def workId := Number.timely .employmentSSN

def exampleWith (facts : Details) (kid : Kin.Identification := .employmentSSN)
    (separate : Bool := false) (wages : Nat := 10000) : Personal.Input :=
  let joint := facts.spouse.isSome
  let f := if joint then Filing.mfj else if separate then .mfs else .hoh
  let d := {Cases.daughter with idTimely := kid}
  let k := {Cases.familyFacts d with
    headBorn := ⟨2005,3,3⟩,
    jointSpouseBorn := if joint then some ⟨2002,8,1⟩ else none,
    marital := if separate || joint then .married else .unmarried,
    apart := if separate then .lastSixMonths else .noException}
  let b := Cases.derived f k
  let person := {b.base.household with
    wages := wages,
    spouse := if joint then some {age := 23} else none}
  let claim : California.EarnedClaim := {
    qualifyingChildren := 0,daysInCalifornia := 365,investments := 0,earned := wages,
    compensation := wages + facts.total (fun w => w.qualifiedWaiver+w.combat112)}
  let ca := {b.base.california with claims := {earned := some claim}}
  {b with
    base := {b.base with household := person,california := ca},
    credits := {family? := some facts},
    elections := {headEmploymentSSN := facts.head.id.work,spouseEmploymentSSN := facts.spouse.all (fun s => s.id.work)}}

def oneNumber : Details := {filing (.timely .itin) with spouse := some ⟨workId,{}⟩}
def twoNumbers := {oneNumber with head := ⟨workId,{}⟩}
def childDenied : Details := {filing workId with childHistory := ⟨none,some 2023,true,true⟩}
def federalDenied : Details := {filing workId with federalEarnedHistory := ⟨some 2015,none,true,true⟩}
def stateDenied : Details := {filing workId with stateEarnedHistory := ⟨none,none,true,false⟩}
def waiver (us ca : Bool) := filing workId
  {qualifiedWaiver := 6000, waiverFederal := us, waiver3514 := ca}
def combat (us ca : Bool) := filing workId
  {combat112 := 6000, combatFederalEIC := us, combat3514 := ca}

def creditsOf (x : Personal.Input) : Option (Int × Int × Int × Int × Int × Int) :=
  (Personal.calculate x).toOption.map (fun y =>
    (y.federal.line.agi,y.federal.line.eitc,y.federal.line.actc,
      y.california.refundable.eitc,y.california.refundable.young,y.netTax))

theorem excluded_agi (x : Personal.Input) (p : Personal.Prepared) (b : Bool)
    (d : Details) :
    let y := {x with credits := {x.credits with family? := some d}}
    (Personal.federal y p b).line.agi = (Personal.federal x p b).line.agi := rfl

theorem child_reduction_on_return (x : Personal.Input) (h : Household)
    (a m f c p r : Int) (q : Option (List Kin.Qualifications)) (d : Details)
    (given : x.credits.family? = some d) (bar : d.admitODC = false) :
    let a := (Personal.creditInputs x h a m f c p q).1
    let applied := D.applyCreditsDetail r a
    applied.ctcUsed = 0 ∧ applied.actc = 0 := by
  have no : Personal.counts x h q = ⟨0,0⟩ := by simp [Personal.counts,given,bar]
  have positive : 0 ≤ D.ctcReduction h.filing m := by
    unfold D.ctcReduction D.ceilDiv D.pos; omega
  simp only [D.applyCreditsDetail,Personal.creditInputs,no,D.ctcAfterPhaseout,
    D.ctcTentative,D.actcCapA,D.used,D.pos,Int.mul_zero]
  by_cases gone : Personal.has2555 x = true <;> simp only [gone, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem federal_inadmissible (x : Personal.Input) (h : Household) (a m f c p : Int)
    (q : Option (List Kin.Qualifications)) (d : Details)
    (given : x.credits.family? = some d) (no : d.admitEIC = false) :
    (Personal.creditInputs x h a m f c p q).1.eic = 0 := by
  simp [Personal.creditInputs,Personal.earnedCredit,given,no]
end TaxLaw.FilingCredit
