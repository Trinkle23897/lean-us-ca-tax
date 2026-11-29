import TaxLaw.HistoricAllocations
namespace TaxLaw.StateCreditLaw
open Lean
/-- Single wage earner with standard deductions and no other income,
    adjustments or business credits. Wages are the section 86 MAGI.
    The home is neither leased nor used for business. -/
structure HistoricOwner where
  salary : Nat
  project : RestorationClaim
  ownedHomeOnlyAndMagiEqualsSalary : Bool
  deriving Repr,ToJson,FromJson

def homeDetails (x : HistoricOwner) :=
   {x.project with site:={x.project.site with modified86:=x.salary}}

def wagesB (salary : Nat) (credit : Nat) : Personal.Input :=
   let h : TaxCode.Individual.Household := {filing:=.single,head:={age:=40},wages:=salary}
   let c : California.Facts := {residence:=.resident,items:={propertyPaid:=0},claims:={businessB:=credit}}
   {base:=⟨2025,[],h,c,some false,some false⟩}

structure RestoredForms where
   usCreditCents : Nat
   caBasisReduction : Nat
   caCredit : Posting
   owner : Personal.Output
   deriving Repr,ToJson

def homeChecks (x : HistoricOwner) :=
   x.ownedHomeOnlyAndMagiEqualsSalary && x.project.site.placed==2025 &&
   x.project.site.residenceOnly && x.project.site.caCost>25000

def homeTax (x : HistoricOwner) : Except String RestoredForms := do
    if !homeChecks x then
      throw "Require residential use, wage-only MAGI, 2025 completion and expenditures above the OHP review threshold."
    let p := homeDetails x
    let some state := caHistory false false p | throw "Establish budget authorization."
    let q ← Personal.calculate (wagesB x.salary state.claimed.earned)
    let capacity := q.california.creditsUsed.belowTMT.toNat
    if capacity>state.claimed.earned then throw "Review competing state credits."
    return ⟨(rehabAnnual ⟨p.site,2025⟩).1,state.reduceBasis,post state.claimed capacity 0,q⟩

theorem owner_home_no_us_investment (x : HistoricOwner) (h : homeChecks x) :
    rehabAnnual ⟨(homeDetails x).site,2025⟩=(0,0) := by
  have home : x.project.site.residenceOnly := by simp [homeChecks] at h;grind
  simp [rehabAnnual,homeDetails,Incentives.federalHistoric,home]

def homeowner (wages : Nat) : HistoricOwner := ⟨wages,listedSite true false,true⟩
end TaxLaw.StateCreditLaw
