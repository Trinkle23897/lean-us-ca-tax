import TaxLaw.Cooperation
namespace TaxLaw.International
open Lean Markets TaxCode.Individual

-- One foreign country taxes only its service wages, no expenses.
-- Withholding subject to recovery is outside the supplied levy.
structure Employee25 where
  servicesOutside : Nat
  servicesInUS : Nat
  medicareCoveredTotal : Nat
  exclusions : Option HomeCost
  qualifyingForeignTax : Nat
  regularLedger : HistoryFTC
  minimumLedger : HistoryFTC
  verifiedAmericanResidentCAStandardDeductionOneGeneralCategory : Bool
  deriving Repr, ToJson, FromJson
structure EarnedAndTaxes where
  schedule : Option Return2555
  reduction1116 : Nat
  sharedDeduction : Nat
  taxableForeign17 : Int
  regular : CreditYear
  minimum : CreditYear
  owner : Personal.Output
  deriving Repr, ToJson

def shareRemoved (foreignTax excluded grossForeign : Nat) :=
  if grossForeign == 0 then 0 else min foreignTax (scaled foreignTax excluded grossForeign)
theorem no_second_relief (tax wages : Nat) (h : wages > 0) :
    shareRemoved tax wages wages = tax := by
  have hn : 0 < 2*wages := by omega
  have h1 : 2*tax*wages+wages = wages+tax*(2*wages) := by ac_rfl
  have h2 : wages < 2*wages := by omega
  simp [shareRemoved,show wages ≠ 0 by omega,scaled,h1,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt h2]

def sumsOK (v : HistoryFTC) :=
  validFor v .general && (v.old.sum == 0 || v.remainingCapacity2024 == 0)
def includesHousing (q : Employee25) (h : HomeCost) :=
  verifiedCost h && h.employerProvided == h.worker.foreignWagesInPeriod &&
  h.worker.foreignWagesInPeriod ≤ q.servicesOutside &&
  h.disallowedAboveLineExpense44 == 0 && h.oneYearOnlyCarry == 0

-- Replace the FEIE-only line on both sides before doing *any*
-- stacking. No other CA adjustments in this wage-only return.
def setExcluded (batch : Personal.Prepared) (excluded : Nat) :=
  {batch with
    events := {batch.events with excludedWages := excluded}
    state := {batch.state with adjustments := {otherAdditions := excluded}}}
def payCitizen (v : Employee25) : Except String EarnedAndTaxes := do
  let wage := v.servicesOutside+v.servicesInUS
  let entries := v.exclusions.map lines2555
  let excluded := (entries.map (·.netExcluded)).getD 0
  if !v.verifiedAmericanResidentCAStandardDeductionOneGeneralCategory ||
     !v.exclusions.all (includesHousing v) || v.servicesOutside == 0 ||
     v.medicareCoveredTotal > wage || !sumsOK v.regularLedger || !sumsOK v.minimumLedger ||
     wage-excluded < 40000 then
    throw "One age-35 full-year single American and California resident, ordinary wages only, verified overseas eligibility and limit, flat employer funding, ordinary FEIE stacking, standard deduction, one country's only taxed items are the full foreign wage base. Review carry amounts and no special adjustments. Must have positive residual taxable income."
  let taxLost := shareRemoved v.qualifyingForeignTax excluded v.servicesOutside
  let now := v.qualifyingForeignTax-taxLost
  let h : Household := {filing := .single, head := {age := 35}, wages := wage}
  let base : California.Case := ⟨2025,[],h,{residence := .resident,items := {propertyPaid := 0}},some false,some false⟩
  let t : Personal.Input := {base,foreignHead := v.exclusions.map (·.worker),
                              wageBases := some ⟨⟨min 176100 v.medicareCoveredTotal,v.medicareCoveredTotal⟩,⟨0,0⟩⟩}
  let p := setExcluded (← Personal.prepare t) excluded
  let prelim := (Personal.compute t p).federal
  let net := v.servicesOutside-excluded
  -- Include excluded income in lines 3d and 3e even though line 1a
  -- omits it. AMT has no standard deduction. Its denominator is
  -- 6251 line 4, not the amount *after* the AMT exemption.
  let share := scaled prelim.line.deduction.toNat v.servicesOutside wage
  let rn := (net:Int)-share
  if rn < 0 then throw "Resolve and carry the separate or overall foreign loss."
  let w := prelim.line.taxableIncome.toNat
  let m := prelim.audit.rawAMTI.toNat
  let f := agedFTC ⟨.general,now,rn,w,prelim.line.regularTax.toNat,v.regularLedger⟩
  let a := agedFTC ⟨.general,now,net,m,prelim.audit.grossTentative.toNat,v.minimumLedger⟩
  let pair := Foreign.Credit.forms1116
      [⟨.general,f.usedCurrent+f.usedCarried,rn,w⟩] [⟨.general,a.usedCurrent+a.usedCarried,net,m⟩]
  if !Foreign.creditable pair .single (Personal.has2555 t) then throw "Invalid form 1116 ratio."
  let r := Personal.compute {t with foreignCredit := pair} p
  California.checkState p.stateHousehold p.state base.californiaItemize r.california
  return ⟨entries,taxLost,share,rn,f,a,r⟩
def employee (housing := true) (feie := true) : Employee25 :=
  let v := overseas housing
  let elections := {v with earnings := {v.earnings with chose := feie}}
  let ledger := HistoryFTC.mk (List.replicate 10 0) 500
  ⟨205000,35000,240000,if housing || feie then some elections else none,51250,ledger,ledger,true⟩
end TaxLaw.International
