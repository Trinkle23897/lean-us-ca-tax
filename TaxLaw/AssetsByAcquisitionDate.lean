import TaxLaw.IndividualEstimateLaw
import TaxLaw.PredecessorActs
import TaxLaw.CapitalChaptersOfState
import TaxLaw.SelectedStateBasis

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open Disposition (Transition FormerBasis CAChange)
open ExchangeGainLaw (readDate)

def realPropertyOnlyRows (x : Transition) : List EstimateLine :=
  let r := ExchangeGainLaw.restricted false x
  let old := x.taxableStart < 20250101
  [taxLine (r == some true) "Require real property for §1031." ++
    missingEstimate r.isNone "Check year of commencement and transfer dates.",
   taxUnless (old && x.jointHeadOrSurvivor) (x.agiInStartingYear < 500000) "Meets $500,000 AGI threshold.",
   taxUnless (old && !x.jointHeadOrSurvivor) (x.agiInStartingYear < 250000) "Meets $250,000 AGI threshold.",
   taxLine (!old) "Do not use either AGI test.",
   taxLine (r.isSome && max x.oldTransfer x.newReceipt > 20190110) "Completed after January 10, 2019.",
   taxLine (r.isSome && !Disposition.actualAfter x) "Grandfather this exchange."]

def basisByAct (ca : Bool) (f : FormerBasis) : List EstimateLine :=
  let value := ExchangeGainLaw.acts ca f
  let ok := value.join.isSome
  let carried := fun a => baseLine (ok && f.fromAct == a) f.prescribed
  let check := missingEstimate value.isNone "Verify the acquisition date and tax year."
  if ca then [baseLine ok f.prescribed ++ check,
    taxLine (f.fromAct == .act1939) "Do not carry §1052(c) into the California basis.",
    carried .state1954]
  else [carried .act1932 ++ check,carried .act1934,carried .act1939]

def supplementRows (v : CAChange) : List EstimateLine :=
  let value := ExchangeGainLaw.addToBasis v
  let code := match v with | .fee n => n | _ => 0
  let credited := match v with | .salesAcquisition c => c | _ => false
  let heir := match v with | .estateIncrease x => ExchangeGainLaw.heirAmount x | _ => none
  let isHeir := match v with | .estateIncrease _ => true | _ => false
  let special := match v with | .specialDeducted .. | .explorationFormer17689 .. => true | _ => false
  let clean := match v with | .cleanFuel .. => true | _ => false
  let opp := match v with | .opportunityZone38 => true | _ => false
  let single := fun (test : Bool) => [clause (test && value.isSome) False (.signedDollars (value.getD 0) : Effect)]
  let (n,d,use) := heir.getD (0,1,false)
  [single special,baseLine (credited || Disposition.openFees code) 0,
   baseLine (code == 51061 || code == 51093) 0,baseLine (code == 51142) 0,
   baseLine credited 0,
   [clause heir.isSome False (.fractionalDollars n d)] ++
     taxLine use "Elected irrevocable basis increase under §1016(c)." ++
     missingEstimate (isHeir && heir.isNone) "Check the whole and partial recapture taxes.",
   single clean,baseLine opp 0]

def local1250Rows (x : Nat × String) : List EstimateLine :=
  let effect := Assets.depreciation x.1 x.2
  let early := x.1 < 19830101
  let remove := effect == .removeAdjustment
  let add := effect == .additional
  let excluded := fun p => taxLine p "Exclude from §1250(b)(3)."
  let extra := fun p => taxLine p "Additional depreciation under §1250(b)(4)."
  [taxLine (effect != .unchanged) "Modify the recapture calculation.",
    excluded remove,excluded (remove && !early),excluded (remove && early),
    extra add,extra (add && !early),extra (add && early)]

def date1250Rows (d : Nat) : List EstimateLine :=
  let changed := Assets.replacementDate d
  let when := fun b => quarterDate b (readDate changed)
  [when (d != changed),when (d == 19690724 || d == 19691231),
   when (d == 19700101),when (d == 19751231),when (d == 19760101)]

def discountRows (x : Assets.OID) : List EstimateLine :=
  let a := Assets.adjustedOID x
  let regular := a.beforeTerminalUseFederal
  [taxLine true "Use California modifications to §1272.",
   [clause regular.isSome False (.signedDollars (regular.getD 0))],
   [clause (x.terminalYear && x.issued > 19841231) False (.signedDollars a.additionalInTerminalYear)],
   taxLine a.acceleratedPoolRules "Apply the amended acceleration rule. The §481 adjustment is in signed quarter-dollars." ++
     [clause (a.acceleratedPoolRules && x.taxableYearsSinceFirst1998 < 4) False (.instruction
       (toString a.section481QuarterDollars ++ "/4 USD"))]]

structure ShareElectionYear where
  began : Nat
  domesticC : Bool
  domesticS : Bool
  farmersExceptionOnly : Bool
  proceeds : Nat
  deriving Repr,ToJson,FromJson

-- The 10% limit is on elected amount realized. The nonrecognized
-- amount needs the other §1042 qualifications and a separate calculation.
def shareElectionCeiling (q : ShareElectionYear) : Option (Nat × Nat) :=
  if q.domesticC && q.domesticS then none else
  if q.farmersExceptionOnly || q.began < 1995 then some (0,1) else
  if q.domesticC then some (q.proceeds,1) else
  if q.domesticS && q.began ≥ 2028 then some (q.proceeds,10) else
  if q.domesticS && q.began < 1998 then none else some (0,1)

def californiaEmployeeRows (q : ShareElectionYear) : List EstimateLine :=
  let n := shareElectionCeiling q
  let (a,b) := n.getD (0,1)
  [taxLine (q.began ≥ 1995) "Apply §1042 subject to state modifications and separate eligibility tests." ++
    missingEstimate n.isNone "Check issuer status and the federal version in force.",
   taxLine (1998 ≤ q.began && q.began < 2028) "Read domestic corporation as domestic C corporation.",
   [clause (n.isSome && q.domesticS && q.began ≥ 2028) False (.fractionalDollars a b)],
   taxLine q.farmersExceptionOnly "The agricultural refiner and processor rule of §1042(g) is unavailable."]

def employeeSYear (y : Nat) : ShareElectionYear := ⟨y,false,true,false,100001⟩

theorem exchange_and_share_years :
    ExchangeGainLaw.restricted false (ExchangeGainLaw.below 2024) = some false ∧
    ExchangeGainLaw.restricted false (ExchangeGainLaw.below 2025) = some true ∧
    shareElectionCeiling (employeeSYear 2027) = some (0,1) ∧
    shareElectionCeiling (employeeSYear 2028) = some (100001,10) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
