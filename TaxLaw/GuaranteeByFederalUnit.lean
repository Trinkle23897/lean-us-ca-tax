import TaxLaw.RebateRelief
namespace TaxLaw.BondLaw
open Lean
inductive Provider where
 | usAgency | authorizationToBorrowTreatedAsUS (dcOrPossession facilitySmallOrStudent : Bool)
 | housingAgenciesListed | studentLoanOrEligibleMarketingAssociation | bonnevilleAt1984Act
 | homeLoanBank (originalIssuanceStamp : Nat) (inConnectionOrRenewal collateralAtLeast20080409 : Bool)
 | rentOrChargeForSpaceportUseOnly | financialInstitutionNotInsuredDeposit | otherNonFederal
 deriving Repr,DecidableEq,FromJson,ToJson
def federalSource : Provider → Bool
 | .usAgency=>true
 | .authorizationToBorrowTreatedAsUS dc selected=> !dc || selected
 | .homeLoanBank atIssue connected safe=> !(connected && safe && atIssue≥20080730 && atIssue≤20101231)
 | _=>false
theorem covered_source (x : Provider) (v : Bool) :
 some (federalSource x)=some v ↔
 (v ↔ match x with
 | .usAgency=>True
 | .authorizationToBorrowTreatedAsUS dc selected=>dc → selected
 | .homeLoanBank d c s => d<20080730 ∨ d>20101231 ∨ ¬s ∨ ¬c
 | _=>False) := by
 cases x <;> simp [federalSource,ExclusionLaw.sameAnswer v] <;>grind
structure Deposit where
 insuredPrincipalByListedOrSimilarAgency : Nat
 exemptInitialTemporaryOrDebtService : Bool
 reserveMeets148d : Bool
 treasuryBondOrRegulatoryException : Bool
 deriving Repr,FromJson,ToJson
def exposed (x : Deposit) :=
 if x.exemptInitialTemporaryOrDebtService || x.reserveMeets148d || x.treasuryBondOrRegulatoryException
 then 0 else x.insuredPrincipalByListedOrSimilarAgency
structure FederalBacking where
 directOrIndirectIncludingPartial : List Provider
 loans : List (Provider × Nat)
 investments : List Deposit
 gross : Nat
 applicableHousingException : Bool
 deriving Repr,FromJson,ToJson
def pledged (x : FederalBacking) :=
 ((x.loans.filter fun s=>federalSource s.1).map Prod.snd).sum
def deposits (x : FederalBacking) := (x.investments.map exposed).sum
def barredByUS (x : FederalBacking) :=
 20*deposits x≥x.gross || (!x.applicableHousingException &&
 (x.directOrIndirectIncludingPartial.any federalSource || 20*(pledged x+deposits x)≥x.gross))
theorem housing_still_limited (x : FederalBacking) (v : Bool) :
 some (barredByUS x)=some v ↔ (¬v ↔
 100*deposits x < 5*x.gross ∧ (¬x.applicableHousingException →
 (∀ g∈x.directOrIndirectIncludingPartial, ¬federalSource g) ∧ 100*(deposits x+pledged x)<5*x.gross)) := by
 simp [barredByUS,ExclusionLaw.sameAnswer v];grind
structure OutsideAuthority where
 title26orRevenueAct : Bool
 outsideTitleBasisInEffectOn19830106 : Bool
 issued : Nat
 meetsOtherPartRulesOrPredecessors : Bool
 northwestPowerOr608a6A : Bool
 housing11b : Bool
 deriving Repr,FromJson,ToJson
def independentBasis (x : OutsideAuthority) :=
 let special:=x.northwestPowerOr608a6A || (x.housing11b && x.issued<19840619)
 let deemed:=special || (x.outsideTitleBasisInEffectOn19830106 && (x.issued≤19831231 || x.meetsOtherPartRulesOrPredecessors))
 (deemed,x.title26orRevenueAct || deemed)
theorem prior_authority (x : OutsideAuthority) (v : Bool × Bool) :
 some (independentBasis x)=some v ↔
 (v.1 ↔ x.northwestPowerOr608a6A ∨ (x.housing11b ∧ x.issued≤19840618) ∨
        (x.outsideTitleBasisInEffectOn19830106 ∧ (x.issued>19831231 → x.meetsOtherPartRulesOrPredecessors))) ∧
 (v.2 ↔ v.1 ∨ x.title26orRevenueAct) := by
 rcases v with ⟨a,b⟩;simp [independentBasis,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
def housingFederal (amt : Nat) : FederalBacking :=
 ⟨[.usAgency],[],[⟨amt,false,false,false⟩],100000,true⟩
end TaxLaw.BondLaw
