import TaxLaw.PostponedReview

namespace TaxLaw.Postponement
open Lean

def base (p : Site) : Application :=
  let person : Person := ⟨62,false,false,false,true,false,true,false⟩
  let one : Income := { adjusted17072 := 4918100, lossesAndNonexpenses := 600000 }
  let shares : Equity := ⟨50000000,some 50000000,30000000,some true,true,true⟩
  let bill : Bill := ⟨760000,40000,0,50000000,100000000⟩
  let docs := requiredFiling (track p) ++ securityFiled (track p)
  ⟨⟨2025,⟨2025,10,9⟩,[],none⟩,person,⟨one,none,[]⟩,shares,p,true,bill,false,docs,
    true,false,false,400000,0,some true,some true,some true⟩

def home := base (.realty ⟨.soleOrShared,true,false,false,true,[]⟩)
def paidCosts (cents : Nat) := {home with certifiedCosts20621 := cents}
def additionalDebt (cents : Nat) := {home with security :=
    {home.security with allEncumbrances := 30000000+cents}}
def extraIncome (cents : Nat) :=
  let one := {home.household.claimant with additions := [(.exemptInterest,cents)]}
  {home with household := {home.household with claimant := one}}
def onOpening := {home with calendar := {home.calendar with filed := october 2025}}

def shareCase (livingFloor : Nat) :=
  base (.shares ⟨Dwelling.residenceCompany livingFloor,true,true,1,25,10000000,false,none⟩)
def notRecognized :=
  let x := shareCase 8000
  {x with docs := x.docs.erase .recognitionExecutedLeaseStock}
def movable (ownsLand : Bool) := base (.mobile ⟨1996,4,15⟩ true ownsLand)
def easementCase (day : Nat) :=
  base (.possession ⟨true,false,true,true,true,2025,⟨2069,12,day⟩,0⟩)

theorem expense_bound :
    (evaluate (paidCosts 8000)).principalSecuredCents = 395000 ∧
    (evaluate (paidCosts 8000)).authorizedCents = 400000 := by decide +kernel

theorem cooperative_link :
    stage (shareCase 7999) = .ineligible ∧ stage (shareCase 8000) = .authorized ∧
      stage notRecognized = .awaitingNoticeOrSecurity := by decide +kernel

theorem initial_forty_five :
    stage (easementCase 30) = .ineligible ∧ stage (easementCase 31) = .authorized := by decide +kernel

end TaxLaw.Postponement
