import TaxLaw.DividedCharitableInterest
import TaxLaw.GiftsToOneFamily

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Succession

inductive DebtObligor where
  | abroad | usPerson | government | domesticCommercialBranch
  deriving DecidableEq, Repr, ToJson, FromJson
inductive DebtSitusRule where
  | none | exemptInterest871i | commercialBranchAbroad | portfolioExempt | exemptShortTermOID
  deriving DecidableEq, Repr, ToJson, FromJson

/-- RIC values must be for the prescribed preceding quarter or
alternate date. The special exclusion expired after 2011. -/
structure InvestmentShares where
  exempt2105b : Nat
  obligations2104c : Nat
  otherOutsideUS : Nat
  fullPortfolio : Nat
  deriving Repr, ToJson, FromJson

structure BorderAsset where
  interest : Nat
  situs : Location
  obligor : DebtObligor := .abroad
  exception : DebtSitusRule := .none
  taxableContingentValue : Nat := 0
  earlierRIC : Option InvestmentShares := none
  death : Date
  deriving Repr, ToJson, FromJson

namespace BorderAsset
def debt (x : BorderAsset) := match x.situs with | .debt ..=>true | _=>false
def domesticIssuer (x : BorderAsset) := match x.situs with | .shares s=>s | _=>false
def adjusted (x : BorderAsset) : Located :=
  let domestic := x.obligor != .abroad
  let included := if x.exception== .portfolioExempt then x.taxableContingentValue else 0
  ⟨x.interest, if x.debt then .debt domestic (x.exception != .none) included else x.situs⟩
def usesPortfolio (x : BorderAsset) :=
  x.domesticIssuer && x.earlierRIC.isSome && x.death.year≥2005 && x.death.year≤2011
def qualifying (r : InvestmentShares) := r.exempt2105b+r.obligations2104c+r.otherOutsideUS
def included (x : BorderAsset) : Option Nat := do
  guard x.death.valid
  if x.usesPortfolio then
    let r ← x.earlierRIC
    guard (0<r.fullPortfolio && qualifying r≤r.fullPortfolio)
    return x.interest-DRD.ratio (qualifying r) r.fullPortfolio x.interest
  return situated x.adjusted
def rows (x : BorderAsset) : List EstimateLine :=
  let t := metTest
  [t x.domesticIssuer,t (match x.situs with | .section2035through38 a b=>a || b | _=>false),
   t x.debt,t (x.debt && x.obligor== .usPerson),t (x.debt && x.obligor== .government),
   t (x.debt && x.obligor== .domesticCommercialBranch) ++ knownDollars x.included]
def exceptions (x : BorderAsset) : List EstimateLine :=
  let debtRule := fun k=>metTest (x.debt && x.exception==k)
  let insurance := match x.situs with | .insuranceOfDecedent=>true | _=>false
  let (a,b,c) := match x.situs with | .artwork _ a b c=>(a,b,c) | _=>(false,false,false)
  let ric := fun (f : InvestmentShares→Nat)=>baseLine x.usesPortfolio ((x.earlierRIC.map f).getD 0)
  [metTest insurance,knownDollars x.included,debtRule .exemptInterest871i,debtRule .commercialBranchAbroad,
   debtRule .portfolioExempt,debtRule .exemptShortTermOID,
   baseLine (x.debt && x.exception== .portfolioExempt) (situated x.adjusted),
   metTest (a && b && c),metTest a,metTest b,metTest c,metTest x.usesPortfolio ++ knownDollars x.included,
   ric qualifying,ric (·.exempt2105b),ric (·.obligations2104c),ric (·.otherOutsideUS),
   metTest (x.domesticIssuer && x.death.year>2011)]
end BorderAsset

def passiveShare (y : Nat) : BorderAsset :=
  { interest:=1000000,situs:= .shares true,death:=⟨y,12,31⟩,earlierRIC:=some ⟨25,5,30,100⟩ }

theorem investment_situs_sunset :
    (passiveShare 2011).included=some 400000 ∧
    (passiveShare 2012).included=some 1000000 ∧
    (passiveShare 2025).included=some 1000000 := by decide +kernel

deriving instance Repr, ToJson, FromJson for Notice, Former

structure PresidentialAction where
  findings : Notice
  refusedRemedy : Bool
  publicInterest : Bool
  deriving Repr, ToJson, FromJson

namespace PresidentialAction
def governs (x : PresidentialAction) :=
  x.refusedRemedy && x.publicInterest && x.findings.proclaimed.valid && x.findings.death.valid &&
    lawBefore1966 x.findings
def rows (x : PresidentialAction) : List EstimateLine :=
  let n := x.findings
  [metTest x.governs,metTest n.foreignExcessesFoundAndCountryMatches,metTest x.refusedRemedy,
   metTest x.publicInterest,taxLine x.governs "Use pre-amendment §§2101,2102,2106,6018.",
   metTest (n.endedWithProperNotice.any fun d=>d.stamp<n.death.stamp),metTest (n.advanceNoticeBothChambersDays≥30),
   taxLine x.governs "Apply implementing regulations."]
end PresidentialAction

def repealNotice (day : Nat) : PresidentialAction :=
  ⟨⟨true,30,⟨2025,3,5⟩,some ⟨2025,6,4⟩,⟨2025,6,day⟩⟩,true,true⟩
theorem president_ends_prospectively :
    (repealNotice 4).governs=true ∧ (repealNotice 5).governs=false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
