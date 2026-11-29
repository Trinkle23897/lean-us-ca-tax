import TaxLaw.InsurancePremiumBase
namespace TaxLaw.BondLaw
open Lean
open EnterpriseLaw (reported)
structure InsurerYear where
 totalWeightedPremium : Nat
 investmentAfterAdjustments : Int
 groupRisks? : Option Members
 -- Common units within each year, e.g., denominator 10 for tenths.
 scale : Nat
 deriving Repr,FromJson,ToJson
def reviewYear (x : InsurerYear) :=
 x.scale>0 && !x.groupRisks?.any (fun k=> !memberData k || k.totalWeightedPremium != x.totalWeightedPremium)
def affiliateShare (o : Option Members) := (o.map relatedPart).getD 0
def externalRatio (x : InsurerYear) := (1-affiliateShare x.groupRisks?)/x.scale
def netToGroup (x : InsurerYear) (premiums : Bool) : Rat :=
 let p:Rat:=x.totalWeightedPremium
 (if premiums then p else p+x.investmentAfterAdjustments)*externalRatio x
def unrelated (x : InsurerYear) :=
 if reviewYear x then some (reported (netToGroup x true),reported (netToGroup x false)) else none
theorem same_fraction (x : InsurerYear) (v : QMoney × QMoney) :
 unrelated x=some v ↔ reviewYear x ∧
 v.1=reported (x.totalWeightedPremium*externalRatio x) ∧
 v.2=reported (x.totalWeightedPremium*externalRatio x+x.investmentAfterAdjustments*externalRatio x) := by
 have h : netToGroup x false=x.totalWeightedPremium*externalRatio x+x.investmentAfterAdjustments*externalRatio x := by
   simp [netToGroup];grind
 rcases v with ⟨a,b⟩;simp [unrelated,h];simp [netToGroup];grind
structure Carrier where
 yearsInExistence : Nat
 priorFiveOrFewer : List InsurerYear
 regulatoryFilingRequiredOrActualFiscalYear : Bool
 methodNotChangedOrWrittenConsent : Bool
 deriving Repr,FromJson,ToJson
def activeCarrier (x : Carrier) :=
 x.yearsInExistence>0 && x.priorFiveOrFewer.length==min 5 x.yearsInExistence &&
 x.priorFiveOrFewer.all reviewYear && x.regulatoryFilingRequiredOrActualFiscalYear && x.methodNotChangedOrWrittenConsent
def annualized (x : Carrier) (p : Bool) : Rat :=
 (x.priorFiveOrFewer.map fun y=>netToGroup y p).sum/(min x.yearsInExistence 5:Nat)
def averages (xs : List Carrier) (p : Bool) := (xs.map fun y=>annualized y p).sum
def computeGroup (xs : List Carrier) :=
 if xs.isEmpty || !xs.all activeCarrier then none else
 some (reported (averages xs true),reported (averages xs false))
theorem annualize_before_combining (xs : List Carrier) (v : QMoney × QMoney) :
 computeGroup xs=some v ↔ xs≠[] ∧ (∀ x∈xs,activeCarrier x) ∧
 v.1=reported (averages xs true) ∧ v.2=reported (averages xs false) := by
 rcases v with ⟨a,b⟩;simp [computeGroup];grind
def target24410 (y : Nat) : Rat := if y≥2008 then 7/10 else 6/10
-- For a pure guaranty portfolio, the sufficient weight w solves
-- w × P = r × (w × P + I). Mixed portfolios need separate allocation.
def guarantyWeight (z : Nat × Nat × Nat) :=
 let t:=target24410 z.1
 if z.2.1==0 || z.2.2==0 then none else
 some (reported (min (23/10) ((t*z.2.2)/((1-t)*z.2.1))))
theorem sufficient_capped (z : Nat × Nat × Nat) (v : QMoney) :
 guarantyWeight z=some v ↔ z.2.1>0 ∧ z.2.2>0 ∧
 let r:=target24410 z.1
 let w:Rat:=(r*z.2.2)/((1-r)*z.2.1)
 if w>23/10 then v=reported (23/10) else v=reported w := by
 simp [guarantyWeight];grind
structure Insurers where
 startYear : Nat
 all25105 : List Carrier
 deriving Repr,FromJson,ToJson
def eligibleWeight (t p all : Rat) : Rat :=
 if 10*p≤all then 0 else if p<t*all then p/(t*all) else 1
def dividendWeight (x : Insurers) :=
 eligibleWeight (target24410 x.startYear) (averages x.all25105 true) (averages x.all25105 false)
def computed (x : Insurers) :=
 (computeGroup x.all25105).isSome && averages x.all25105 false>0
def premiumShare (x : Insurers) := if computed x then some (reported (dividendWeight x)) else none
theorem lowest_ratio (x : Insurers) (v : QMoney) :
 premiumShare x=some v ↔ computed x ∧
 let p:=averages x.all25105 true
 let i:=averages x.all25105 false
 if 10*p≤i then v=reported 0 else
 if p≥target24410 x.startYear*i then v=reported 1 else v=reported (p/(target24410 x.startYear*i)) := by
 simp [premiumShare,dividendWeight,eligibleWeight];grind
def onlyOne (p : Nat) : Insurers :=
 ⟨2025,[⟨2,[⟨p,100000-p,none,1⟩,⟨p,100000-p,none,1⟩],true,true⟩]⟩
end TaxLaw.BondLaw
