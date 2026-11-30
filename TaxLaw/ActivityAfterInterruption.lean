import TaxLaw.TransferClosesYear
namespace TaxLaw.CompanyGroupLaw
open Lean
open CompanyLife (Resume YearOfRevivor dueResume revivedTax)
open California (Date)
deriving instance Repr,ToJson,FromJson for Resume,YearOfRevivor

structure NewActivity where
   resume : Resume
   paid : Option Date
   asOf : Date
   deriving Repr,ToJson,FromJson

def datesKnown (v : NewActivity) :=
   v.asOf.valid && v.resume.resumes.valid && v.resume.returnDue.valid &&
   v.resume.taxYear≤v.resume.resumes.year && v.resume.resumes.year≤v.resume.taxYear+1 &&
   v.resume.resumes.stamp≤v.asOf.stamp && v.paid.all (fun d => d.valid && d.stamp≤v.asOf.stamp)

def resumesHere (p : Resume) :=
   p.stoppedWithoutEnding && p.inactiveNextYear && !p.thenChapter3

structure RestartBill where
   annualTax : Nat
   dueDateAndDelinquency : Option (Nat × Bool)
   deriving Repr,DecidableEq,ToJson

def overdue (x : NewActivity) (amount d : Nat) :=
   amount>0 && d<x.asOf.stamp && !x.paid.any (fun day => day.stamp≤d)

/-- Date of resumption selects the 2000 switch. Subdivision (d)
    restricts the amended payment deadline to years beginning in 2016
    or later. Current-year measured tax includes applicable minima. -/
def resumeBill (x : NewActivity) : Option (Option RestartBill) :=
  if !datesKnown x then none else
  let p := x.resume
  if !resumesHere p then some none else
  let (amount,d) := dueResume {p with taxYear:=p.resumes.year}
  let late := overdue x amount d
  some (some ⟨amount,if p.taxYear≥2016 then some (d,late) else none⟩)

def deadline (x : NewActivity) := max x.resume.returnDue.stamp x.resume.resumes.stamp

def alreadyLate (x : NewActivity) (tax : Nat) : Prop :=
   0<tax ∧ deadline x<x.asOf.stamp ∧ (x.paid.map (·.stamp)).getD x.asOf.stamp>deadline x
   deriving Decidable

theorem taxable_again (x : NewActivity) (v : Option RestartBill) :
    resumeBill x=some v ↔ datesKnown x ∧
     ((¬resumesHere x.resume ∧ v=none) ∨
      (resumesHere x.resume ∧ ∃ y,v=some y ∧
       y.annualTax=(if x.resume.resumes.year<2000 then
          max x.resume.unmeasuredCessationTax x.resume.minimum else x.resume.taxOnRevivalYearIncome) ∧
       y.dueDateAndDelinquency=(if x.resume.taxYear<2016 then none else
           some (deadline x,decide (alreadyLate x y.annualTax))))) := by
   cases v with
   | none => simp [resumeBill]
   | some w =>
     cases w
     have iffLate (t : Nat) : overdue x t (deadline x)=decide (alreadyLate x t) := by
       rw [Bool.eq_iff_iff]
       cases p : x.paid <;> simp [alreadyLate,overdue,p] <;> grind
     have date : max x.resume.resumes.stamp x.resume.returnDue.stamp=deadline x := Nat.max_comm ..
     simp [resumeBill,dueResume,date,iffLate];grind

def taxOnRevivor (x : YearOfRevivor) : Option (Nat × Option Nat) :=
   if x.section23301OtherYear then some (revivedTax x) else none

def taxBeforeFloor (x : YearOfRevivor) :=
    if x.p.taxYear≥2000 then x.p.taxOnRevivalYearIncome else
    if x.p.taxYear<1972 then x.taxUnder23222Through24 else
      x.taxPrevIfActive.getD (if x.firstCommencementDuringRevivor then 0 else x.p.unmeasuredCessationTax)

theorem year_of_revival (x : YearOfRevivor) (v : Option (Nat × Option Nat)) :
   some (taxOnRevivor x)=some v ↔
    (¬x.section23301OtherYear ∧ v=none) ∨ (x.section23301OtherYear ∧
    v=some (max x.p.minimum (taxBeforeFloor x),
            if x.p.taxYear<2000 then some x.p.minimum else none)) := by
   simp [taxOnRevivor,revivedTax,taxBeforeFloor,Nat.max_comm];grind

def resumed (datePaid : Nat) : NewActivity :=
  ⟨⟨2025,true,true,false,⟨2025,11,1⟩,⟨2026,4,15⟩,5500,1600,800⟩,
      some ⟨2026,4,datePaid⟩,⟨2026,5,5⟩⟩

def revivalYear (year : Nat) : YearOfRevivor :=
   ⟨{(resumed 15).resume with taxYear:=year},true,some 5500,false,4400⟩
end TaxLaw.CompanyGroupLaw
