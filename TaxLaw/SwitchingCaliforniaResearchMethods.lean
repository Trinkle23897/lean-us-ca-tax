import TaxLaw.CapitalDeductionsOnStateBooks
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ExpenseLaw

inductive LabMethod where
  | regular | incremental | simplified
  deriving DecidableEq, Repr, ToJson, FromJson

structure ResearchElectionCA where
  current : Option LabMethod
  former : Option LabMethod
  consentToRevoke : Bool
  deriving Repr, ToJson, FromJson

/-- The old AIC election expires. FTB 3523 requires a fresh choice in 2025. -/
def chosenLabCredit (year : Nat) (e : ResearchElectionCA) : Option LabMethod := do
  let was := e.former.getD .regular
  let ended := was == .incremental && year ≥ 2025
  guard (1987 ≤ year && (!ended || e.current.isSome))
  let previous := if ended || e.consentToRevoke then .regular else was
  let method := e.current.getD previous
  guard (previous == .regular || previous == method)
  guard (method != .simplified || year ≥ 2025)
  guard (method != .incremental || 1998 ≤ year && year < 2025)
  return method

structure StateLabExpenses where
  year : Nat
  election : ResearchElectionCA
  taxpayer : Research.Kind
  financialS : Bool
  timelyReduced : Bool
  costsExcludingBasic : List QualifiedCost
  basic : BasicPayment
  exploration : Bool
  sic1987 : Nat
  biopharmaceuticals : Bool
  otherBiotech : Bool
  hospitalOwnedByUniversity : Bool
  qualifyingCharitableResearchHospital : Bool
  priorQRE : Nat × Nat × Nat
  fixedBaseBP : Nat
  meanGrossGoodsDeliveredHere : Nat
  roomForCredit : Nat
  section41gRoom : Option Nat
  deriving Repr, ToJson, FromJson

def researchTradeCA (x : StateLabExpenses) :=
  let k := x.sic1987
  (x.biopharmaceuticals && 2833 ≤ k && k ≤ 2836) || k == 3826 || k == 3829 ||
    (3841 ≤ k && k ≤ 3845) || x.otherBiotech

def eligibleBasicCA (x : StateLabExpenses) : BasicPayment :=
  {x.basic with
    eligibleCorporation := x.basic.eligibleCorporation && !(x.taxpayer matches .sCorp)
    commercialStyleOrMineralExploration := x.basic.commercialStyleOrMineralExploration || x.exploration
    stateIndustryAndHospitalException := researchTradeCA x &&
      (x.hospitalOwnedByUniversity || x.qualifyingCharitableResearchHospital)}

def researchQRECA (x : StateLabExpenses) : Option Research.History := do
  let q ← x.costsExcludingBasic.mapM (expense41 true)
  let b := basic41 .caCorp (eligibleBasicCA x)
  return ⟨(q.sum+65*b.contractPortion+50)/100,x.priorQRE.1,x.priorQRE.2.1,x.priorQRE.2.2⟩

/-- Dollar amounts in units of 1/1000. Receipt breakpoints are 1%, 1.5% and 2%. -/
def stateLabBands (q gross : Nat) : Nat × Nat × Nat :=
  let k := q * 1000
  let a := k - gross*10
  let b := k - gross*15
  let c := k - gross*20
  (a-b,b-c,c)

def grossLabCredit (x : StateLabExpenses) : Option Nat := do
  let mode ← chosenLabCredit x.year x.election
  let q ← researchQRECA x
  let cost := q.current
  let gross := x.meanGrossGoodsDeliveredHere
  let amount ← match mode with
    | .simplified => some (Research.asc true q)
    | .incremental =>
      let (a,b,c) := stateLabBands cost gross
      if x.year < 2000 then none else some ((149*a+198*b+248*c+5000000)/10000000)
    | .regular =>
      let pastRate := if x.year < 1997 then 8 else if x.year < 1999 then 11 else 12
      let base := max (cost*5000) (min x.fixedBaseBP 1600*gross)
      some (if 2000 ≤ x.year then Research.regular true cost x.fixedBaseBP gross
        else ((cost*10000-base)*pastRate+500000)/1000000)
  let b := basic41 .caCorp (eligibleBasicCA x)
  return amount+DRD.ratio (if x.year < 1997 then 12 else 24) 100 b.basicOnly

def creditedResearchCA (x : StateLabExpenses) : Option Research.Coordination := do
  let amount ← grossLabCredit x
  return stateResearchOffset ⟨0,0,false,x.taxpayer,⟨amount,x.timelyReduced⟩,0,x.financialS⟩

def postedResearchCA (x : StateLabExpenses) : Option StateCreditLaw.Posting := do
  let k ← creditedResearchCA x
  let entity := if x.taxpayer matches .sCorp then DRD.ratio 1 3 k.earned else k.earned
  let cap := min x.roomForCredit (x.section41gRoom.getD x.roomForCredit)
  return StateCreditLaw.post (Incentives.grant entity none) cap 0

def labElectionChange (choice : Option LabMethod) : StateLabExpenses :=
  ⟨2025,⟨choice,some .incremental,false⟩,.regular,false,false,
    [researchCost .california,researchCost .otherUnitedStates],grossBasic true,false,0,false,false,false,false,
    (50000,40000,30000),340,600000,6000,none⟩
end TaxLaw.CorporateEarningsLaw
