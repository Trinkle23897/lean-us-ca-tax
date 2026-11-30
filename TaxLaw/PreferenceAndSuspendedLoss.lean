import TaxLaw.MinimumHousingAndInvestment
import TaxLaw.PreferencesOnDebt

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Alt (FieldCosts)
deriving instance Repr, ToJson, FromJson for FieldCosts

structure MinimumPreferences where
  depletion : List (Bool × Nat × Nat) := []
  oilGas : FieldCosts := ⟨0,0,0,0⟩
  geothermal : FieldCosts := ⟨0,0,0,0⟩
  integrated : Bool := false
  amtiBeforeIndependentAndNol : Int := 0
  bond : Alt.Bond
  dividend : Nat := 0
  exemptSpecified : Nat := 0
  exemptTotal : Nat := 1
  priorAcceleration : Nat := 0
  adjustedAlready56 : Bool := false
  excluded1202 : Nat := 0
  acquired : California.Date := ⟨2010,9,28⟩
  wellProductionMonth : Nat := 1
  electedPermittedCostDepletion : Bool := false
  deriving Repr, ToJson, FromJson

def subtotal57 (q : MinimumPreferences) : Alt.Preferences :=
  let pct := FinancingLaw.shareInterest q.dividend q.exemptSpecified q.exemptTotal
  ⟨q.depletion,q.oilGas,q.geothermal,q.integrated,q.amtiBeforeIndependentAndNol,
   [q.bond],pct.getD 0,if q.adjustedAlready56 then 0 else q.priorAcceleration,
   if q.acquired.stamp≤20100927 then q.excluded1202 else 0⟩

def mineralPreferenceRows (q : MinimumPreferences) : List EstimateLine :=
  let valid := q.acquired.valid && q.bond.current.valid && Alt.chronology q.bond &&
               (q.dividend==0 || (q.exemptTotal>0 && q.exemptSpecified≤q.exemptTotal))
  let split := fun (f : FieldCosts → Nat) =>
    baseLine true (f q.oilGas) ++ baseLine true (f q.geothermal)
  let diff := fun (z : FieldCosts) =>
    z.productiveCostsAfter59e - z.amortized120orPermittedDepletion
  let deductions := fun (z : FieldCosts) => z.deductionsRefigured - diff z
  let oil := Alt.drilling q.oilGas
  let geo := Alt.drilling q.geothermal
  let subtotal := Alt.totalDrilling q.oilGas q.geothermal q.integrated q.amtiBeforeIndependentAndNol
  [baseLine valid (Alt.totals (subtotal57 q)) ++
     missingEstimate (!valid) "Check the acquisition and bond chronology and allocation of the exempt dividend.",
   baseLine true (q.depletion.map (fun e => Alt.taxDepletion e.1 e.2.1 e.2.2)).sum,
   baseLine true subtotal, split diff,split (·.productiveCostsAfter59e),
   split (·.amortized120orPermittedDepletion),split (fun z => z.gross - deductions z),
   split (·.gross),split deductions,split Alt.drilling,baseLine true oil,baseLine true geo,
   baseLine true (subtotal-geo),baseLine (!q.integrated) (oil+geo-subtotal),
   fractionLine (!q.integrated) (40*q.amtiBeforeIndependentAndNol.toNat) 100,
   taxLine true "Paragraph (3) repealed.",taxLine true "Paragraph (4) repealed."]

def privateInterestRows (q : MinimumPreferences) : List EstimateLine :=
  let b := q.bond
  let plausible := b.current.valid && Alt.chronology b && Alt.exempt103 b && Alt.isPrivate b.uses
  let housing := plausible && b.current.stamp > 20080730 &&
                 Alt.housing b.purpose && (b.original.isNone || b.originalHousingException)
  let skip := fun a => taxLine (plausible && a) "Exclude from specified private activity bonds."
  let aug := plausible && 19860808 ≤ b.current.stamp && b.current.stamp<19860901
  let date := Alt.recoveryDate b
  let div := FinancingLaw.shareInterest q.dividend q.exemptSpecified q.exemptTotal
  [baseLine plausible (Alt.preference57 b),baseLine div.isSome (div.getD 0),
   taxUnless plausible (Alt.exception57 b) "Specified private activity bond.",
   skip (b.purpose == .charity501c3),skip housing,
   skip (housing && b.purpose != .mortgage && b.purpose != .veteranMortgage),
   skip (housing && b.purpose == .mortgage),skip (housing && b.purpose == .veteranMortgage),
   taxUnless (plausible && b.original.isSome) b.originalHousingException "Deny the housing exception.",
   skip (b.original.any (fun d => Alt.beforeReform d b.augustTestOnOriginal)),
   skip (aug && !Alt.augustTest b.uses), [clause aug False (.rate 25 100)],
   taxLine aug "Omit §141(b)(3) through (5).",taxLine aug "Omit §141(c)(1)(B).",
   skip (date.year==2009 || date.year==2010),
   quarterDate (plausible && b.original.isSome) date,
   quarterDate (plausible && b.refunded.any (fun d => 2004≤d.year && d.year<2009)) b.current]

def preferenceRows57 (q : MinimumPreferences) :=
  let c := subtotal57 q
  mineralPreferenceRows q ++ privateInterestRows q ++
  [baseLine (!q.adjustedAlready56) c.acceleratedPriorLawNotAdjusted56,
   fractionLine (q.acquired.valid && q.acquired.stamp ≤ 20100927) (q.excluded1202*7) 100,
   baseLine true (q.oilGas.amortized120orPermittedDepletion+q.geothermal.amortized120orPermittedDepletion),
   numbers (!q.electedPermittedCostDepletion) 120 ++ numbers (!q.electedPermittedCostDepletion) q.wellProductionMonth,
   taxLine q.electedPermittedCostDepletion "Use the taxpayer's elected permissible cost depletion method for this well."]

def septemberPreference (d : Nat) : MinimumPreferences :=
  {bond := Alt.airport 2009 true,excluded1202 := 300000,acquired := ⟨2010,9,d⟩}

theorem last_day_preference57 :
    Alt.totals (subtotal57 (septemberPreference 27)) = 21000 ∧
    Alt.totals (subtotal57 (septemberPreference 28)) = 0 := by decide +kernel

structure FarmLine58 where
  syndicate : Bool
  passiveFarming : Bool
  lossAfter5657AndFarmCarry : Nat
  entireInterestDisposed : Bool
  releasedOtherwiseAllowable : Nat
  deriving Repr, ToJson, FromJson

structure FarmGroup58 where
  incorporated : Bool
  farms : List FarmLine58
  separatePassiveLossAfter5657ExHousing : Nat
  liabilitiesAtClose : Nat
  fairValueAtClose : Nat
  deriving Repr, ToJson, FromJson

def suspended58 (x : FarmGroup58) : Alt.Suspended :=
  ⟨x.incorporated,x.farms.map (fun f =>
    ⟨-(f.lossAfter5657AndFarmCarry:Int),f.syndicate || f.passiveFarming,f.entireInterestDisposed⟩),
   x.separatePassiveLossAfter5657ExHousing,x.liabilitiesAtClose,x.fairValueAtClose⟩

def farmRelease58 (x : FarmGroup58) :=
  if x.incorporated then 0 else
    ((x.farms.filter (fun f => (f.syndicate || f.passiveFarming) && f.entireInterestDisposed)).map
      (fun f => min f.releasedOtherwiseAllowable f.lossAfter5657AndFarmCarry)).sum

def farmRows58 (x : FarmGroup58) : List EstimateLine :=
  let p := !x.incorporated
  let s := suspended58 x
  let farms := baseLine p (Alt.postponed s - s.passiveAMTLossOutsideTheseFarms)
  let passive := baseLine true x.separatePassiveLossAfter5657ExHousing
  let amount := Alt.insolvent s.liabilities s.assetsFMV
  [farms,farms,taxLine p "Carry the final disallowed farm loss to the same activity next year.",
   numbers p (x.farms.filter (fun f => f.syndicate || f.passiveFarming)).length,
   numbers p (x.farms.filter (·.syndicate)).length,
   numbers p (x.farms.filter (fun f => f.passiveFarming && !f.syndicate)).length,
   farms,passive,passive,taxLine true "Exclude qualified housing interest from the passive calculation.",
   baseLine true (Alt.hold s),baseLine true (min amount (Alt.postponed s)),baseLine true amount,
   baseLine p (farmRelease58 x)]

def lastHarvest58 (sale : Bool) : FarmGroup58 :=
  ⟨false,[⟨true,true,55000,sale,45000⟩],9000,62000,43000⟩

theorem no_double_suspension58 :
    Alt.hold (suspended58 (lastHarvest58 false)) = 45000 ∧
    Alt.hold (suspended58 (lastHarvest58 true)) = 0 ∧ farmRelease58 (lastHarvest58 true) = 45000 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
