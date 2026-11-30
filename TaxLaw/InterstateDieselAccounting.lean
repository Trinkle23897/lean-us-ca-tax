import TaxLaw.InterstateFuelSurveys
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive InterstatePeriod where
  | calendarQuarter (day : Date)
  | boardOrdered (first last due : Date)
  deriving Repr, ToJson, FromJson
structure FuelReportWindow where
  first : Date
  last : Date
  due : Date
  deriving DecidableEq, Repr
def interstateWindow : InterstatePeriod → Option FuelReportWindow
  | .calendarQuarter d => if d.valid then
    some ⟨⟨d.year,3*d.quarter-2,1⟩,Procedure.quarterEnd d,Merchants.quarterDue d⟩ else none
  | .boardOrdered a b c =>
    if a.valid && b.valid && c.valid && a.stamp ≤ b.stamp && b.stamp ≤ c.stamp then some ⟨a,b,c⟩ else none
def inFuelReport (w : FuelReportWindow) (d : Date) := d.valid && w.first.stamp ≤ d.stamp && d.stamp ≤ w.last.stamp
inductive DieselLedgerItem where
  | use (california operatesInAndOutside : Bool)
  | purchase (here deliveredToVehicleTank collectedDieselTaxAtSale paid60050 paidSalesAndUse
    paidBradleyBurns paidArticleXIII35 takenOutInTank : Bool)
  deriving Repr, ToJson, FromJson
structure InterstateDieselEntry where
  day : Date
  rig : FuelSale.Rig
  milliGallons : Nat
  kind : DieselLedgerItem
  pass : Option FuelPass := none
  deriving Repr, ToJson, FromJson
def permitCoveredFuel (x : InterstateDieselEntry) :=
  x.pass.any (fun p => passCurrent p x.day && qualifyingTripFuel true p)
def activeDieselUse (w : FuelReportWindow) (x : InterstateDieselEntry) :=
  match x.kind with
  | .use true true =>
    inFuelReport w x.day && FuelSale.qualified x.rig && x.milliGallons > 0 && !permitCoveredFuel x
  | _ => false
def taxableDieselEntry (w : FuelReportWindow) (x : InterstateDieselEntry) :=
  inFuelReport w x.day && FuelSale.qualified x.rig && !permitCoveredFuel x && match x.kind with
    | .use true _ | .purchase true true true true true true true _ => true
    | _ => false
def fuelLeavingUnderPass (w : FuelReportWindow) (x : InterstateDieselEntry) :=
  inFuelReport w x.day && FuelSale.qualified x.rig && x.pass.any (passCurrent · x.day) &&
    match x.kind with | .purchase true true true true _ _ _ true => true | _ => false
structure FuelTabulation where
  usedMilliGallons : Nat := 0
  basic : Nat := 0
  additional : Nat := 0
  purchaseCredit : Nat := 0
  deriving Repr, DecidableEq
def addDieselEntry (w : FuelReportWindow) (t : FuelTabulation) (x : InterstateDieselEntry) : Option FuelTabulation := do
  if !taxableDieselEntry w x then return t
  guard (x.day.stamp ≥ 19980101)
  let r ← fuelRateOn .diesel x.day
  let basic := r.stateRate*x.milliGallons
  let extra := r.interstateAddition*x.milliGallons
  match x.kind with
  | .use .. =>
    return { t with
      usedMilliGallons := t.usedMilliGallons+x.milliGallons
      basic := t.basic+basic
      additional := t.additional+extra }
  | .purchase .. => return {t with purchaseCredit := t.purchaseCredit+basic+extra}

structure FiscalDieselCredits where
  allAllowedBasicMicroDollars : Nat
  allAllowedAdditionalMicroDollars : Nat
  allBasicDue : Nat
  allAdditionalDue : Nat
  -- Of the statewide excess, the amount actually established under §60115(b).
  establishedAdditionalExcess : Option Nat
  deriving Repr, ToJson, FromJson
def interstateFundSplit (q : FiscalDieselCredits) : Option (Nat × Nat) := do
  let total := q.allAllowedBasicMicroDollars + q.allAllowedAdditionalMicroDollars
  let over := total - (q.allBasicDue + q.allAdditionalDue)
  if over == 0 then return (total,0)
  let lo := over-q.allAllowedBasicMicroDollars
  let hi := min over q.allAllowedAdditionalMicroDollars
  let retail ← q.establishedAdditionalExcess <|> (if lo == hi then some hi else none)
  guard (lo ≤ retail && retail ≤ hi)
  return (total-retail,retail)
theorem fiscal_fuel_split_threshold :
    interstateFundSplit ⟨120,180,200,100,none⟩ = some (300,0) ∧
    interstateFundSplit ⟨0,180,100,20,none⟩ = some (120,60) ∧
    interstateFundSplit ⟨120,180,100,100,some 60⟩ = some (240,60) ∧
    interstateFundSplit ⟨120,180,100,100,some 101⟩ = none := by decide +kernel

structure DieselAccount where
  period : InterstatePeriod
  entries : List InterstateDieselEntry
  -- Other current, non-permit diesel operations of the same person inside
  -- and outside California, for example where this quarter has zero use.
  otherCrossBorderVehicles : List FuelSale.Rig := []
  inconsistentIFTAOrPart3_5 : Bool := false
  constitutionForbidsOverride : Bool := false
  unexpiredCreditCarriedInMicroDollars : Nat := 0
  statewideFiscalTotals : Option FiscalDieselCredits := none
  deriving Repr, ToJson, FromJson
def dieselAccountSubject (x : DieselAccount) :=
  (interstateWindow x.period).any fun w =>
    x.otherCrossBorderVehicles.any FuelSale.qualified || x.entries.any (activeDieselUse w)
def consistentFuelRig (r : FuelSale.Rig) := r.axles > 0 && !(r.personalPleasureOnly && r.usedInBusiness)
def interstateTaxBook (x : DieselAccount) : Option FuelTabulation := do
  let w ← interstateWindow x.period
  guard (x.otherCrossBorderVehicles.all consistentFuelRig)
  guard (x.entries.all fun v => v.day.valid && (!inFuelReport w v.day ||
    (v.pass.all (·.start.valid) && consistentFuelRig v.rig)))
  guard (!(w.last.stamp ≥ 19960101 && FuelSale.iftaWins x.inconsistentIFTAOrPart3_5 x.constitutionForbidsOverride))
  if !dieselAccountSubject x then return {}
  x.entries.foldlM (addDieselEntry w) {}
def netInterstateBook (q : DieselAccount) (book : FuelTabulation) :=
  ExciseAssessment.interstate (dieselAccountSubject q) true
    (book.purchaseCredit+q.unexpiredCreditCarriedInMicroDollars) (book.basic+book.additional)
theorem interstate_remittance_conserved (q : DieselAccount) (b : FuelTabulation) :
    let result := netInterstateBook q b
    result.1 + result.2.1 = b.basic + b.additional ∧ (result.2.1 = 0 ∨ result.2.2 = 0) := by
  simp only [netInterstateBook,ExciseAssessment.interstate]
  omega
def interstateDieselRows (src : String) (q : DieselAccount) : Plan FuelEffect :=
  let period := interstateWindow q.period
  let booked := interstateTaxBook q
  let reporting := dieselAccountSubject q && booked.isSome
  let b := booked.getD {}
  let net := netInterstateBook q b
  let funds := q.statewideFiscalTotals.bind interstateFundSplit
  let noRefund := period.any (fun w => q.entries.any (fuelLeavingUnderPass w))
  let amount := fun (active : Bool) (s : String) (value : Nat) =>
    fuelTerm active s ++ [clause active False (.microDollars value)]
  let gross := fuelVolumeRow reporting "California diesel consumed in qualified vehicles, excluding trip-permit relief." b.usedMilliGallons ++
    amount reporting "Total use tax before purchase credits." (b.basic+b.additional) ++
    [clause booked.isNone False (.review "Confirm period, vehicle, fuel dates and applicable rates. Apply a controlling IFTA or chapter rule where inconsistent, subject to constitutional limits.")]
  ⟨src,if src == "60115" then [gross,amount reporting "Section 60050 component." b.basic,
      amount reporting "Section 60116 component." b.additional]
    else [gross ++ amount reporting "File an authenticated prescribed return with the board, including use, tax and other required information. Remit this amount by the due date." net.2.1 ++
      [clause reporting False (.date ((period.map (·.due)).getD ⟨1,1,1⟩))],
    amount reporting "This period's credit from fully taxed qualifying California purchases." b.purchaseCredit ++
      amount reporting "Credit applied, including valid carry-in." net.1 ++
      amount reporting "Excess available for succeeding periods or refund, subject to trip restrictions." net.2.2 ++
      fuelTerm noRefund "Section 60122 bars refund of the tax paid to the vendor for diesel carried out under the trip permit.",
    fuelTerm true "Charge all credits through the statewide fiscal-year liability threshold to the Motor Vehicle Fuel Account. Split the excess by originating component." ++
      amount funds.isSome "Motor Vehicle Fuel Account." (funds.getD (0,0)).1 ++
      amount funds.isSome "Retail Sales Tax Fund." (funds.getD (0,0)).2 ++
      [clause (q.statewideFiscalTotals.isSome && funds.isNone) False (.review "Attribute the statewide excess between its originating components.")]]⟩
def dieselAccountCase (purchased : Nat) : DieselAccount :=
  let trip := FuelSale.travel true purchased
  {period := .calendarQuarter trip.useDay, entries := [
    ⟨trip.useDay,trip.rig,trip.consumedInCalifornia*1000,.use true true,none⟩,
    ⟨trip.useDay,trip.rig,purchased*1000,.purchase true true true true true true true false,none⟩]}
theorem old_diesel_entry_and_excess :
    let q := dieselAccountCase 600
    let old := FuelSale.highway (FuelSale.travel true 600)
    (interstateTaxBook q).map (netInterstateBook q) =
      some (1000*old.usedCreditMills,1000*old.dueMills,1000*old.excessCarryOrRefundMills) ∧
    (interstateTaxBook q).map (·.purchaseCredit) = some 582600000 ∧
    (interstateTaxBook {q with inconsistentIFTAOrPart3_5 := true}) = none := by decide +kernel
theorem same_return_all_levies_paid :
    let d : Date := ⟨2025,7,1⟩
    let w : FuelReportWindow := ⟨d,⟨2025,9,30⟩,⟨2025,10,31⟩⟩
    let q : InterstateDieselEntry := ⟨d,(FuelSale.travel true 0).rig,4000,
      .purchase true true true true true true true false,none⟩
    taxableDieselEntry w q ∧ !taxableDieselEntry w {q with day := ⟨2025,6,30⟩} ∧
      !taxableDieselEntry w {q with kind := .purchase true true true true true false true false} := by decide +kernel
theorem split_rate_ordered_period :
    let before : InterstateDieselEntry := ⟨⟨2025,6,30⟩,(FuelSale.travel true 0).rig,100000,.use true true,none⟩
    let after := {before with day := ⟨2025,7,1⟩}
    let q : DieselAccount := { period := .boardOrdered before.day after.day ⟨2025,8,31⟩, entries := [before,after] }
    interstateTaxBook q = some ⟨200000,92000000,107400000,0⟩ ∧
    interstateTaxBook {q with entries := [{after with pass := some {tripEntryCase.pass with start := before.day}}]} =
      some ⟨0,0,0,0⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
