import TaxLaw.CrossingProceeds
namespace TaxLaw.International
open Lean SourceReading

structure Trading where
  ownAccount : Bool
  dealer : Bool
  throughIndependentAgent : Bool
  fixedOfficeHereForTransactions : Bool
  securitiesOrBothExchangeCommodityConditions : Bool
def tradingProtected (q : Trading) :=
  q.securitiesOrBothExchangeCommodityConditions &&
  ((q.ownAccount && !q.dealer) || (q.throughIndependentAgent && !q.fixedOfficeHereForTransactions))
structure Activity where
  usService : Option Service
  trading : Option Trading
  unprotectedTradingSufficientIfApplicable : Bool
  otherUSActivityOrTreatedAsEngaged : Bool
  throughPartnership : Bool
  estateOrTrustBeneficiary : Bool
def imputed (x : Activity) := x.throughPartnership || x.estateOrTrustBeneficiary
def businessUS (q : Activity) :=
  q.otherUSActivityOrTreatedAsEngaged || imputed q ||
  q.usService.any (fun s => !shortService s) ||
  (q.unprotectedTradingSufficientIfApplicable && q.trading.any (fun t => !tradingProtected t))
def passThroughEngaged : Article "US:875" :=
  ⟨direct imputed businessUS⟩
theorem cannot_hide_connected (x : Activity) (m : imputed x) : businessUS x = true := by
  simp [businessUS,m]

structure Office where
  actualUSOffice : Bool
  agentInUS : Bool
  habituallyContractsOrFillsFromStock : Bool
  independentOrdinaryCourse : Bool
  materialAndRegularActivity : Bool
def fixedPlace (x : Office) :=
  x.materialAndRegularActivity && (x.actualUSOffice ||
      (x.agentInUS && x.habituallyContractsOrFillsFromStock && !x.independentOrdinaryCourse))
inductive ForeignClass where
  | activeIntangibles | financialOrTradingEnterprise
  | inventory (foreignUseAndForeignOfficeMaterial : Bool) (hypotheticalUSAmount : Nat)
  | other
structure OutsideItem where
  amount : Nat
  fromMoreThanHalfVotingCompanySpecifiedType : Bool
  subpartF : Bool
  insuranceAttributableUS : Bool
  office : Office
  officeAmount : Nat
  kind : ForeignClass
def foreignConnected (x : OutsideItem) :=
  if x.fromMoreThanHalfVotingCompanySpecifiedType || x.subpartF then 0 else
  if x.insuranceAttributableUS then x.amount else
  if !fixedPlace x.office then 0 else
    let a := min x.officeAmount x.amount
    match x.kind with
    | .activeIntangibles | .financialOrTradingEnterprise => a
    | .inventory false cap => min cap a
    | _ => 0

inductive Connection where
  | usPassiveOrCapital (businessAsset activitiesMaterial : Bool) (original : Nat)
  | usOther (amount : Nat)
  | outside (item : OutsideItem)
  | determinedAtEarlierTime (deferredIncomeOrDisposedWithinTenYears : Bool) (thenConnected : Nat)
  | partnerExit (businessPartnership : Bool) (recognized hypotheticalAssetECI already897 : Nat)
def connected (x : Activity) : Connection → Nat
  | .usPassiveOrCapital used material n =>
      if businessUS x && (used || material) then n else 0
  | .usOther n => if businessUS x then n else 0
  | .outside a => if businessUS x then foreignConnected a else 0
  | .determinedAtEarlierTime applies amount => if applies then amount else 0
  | .partnerExit on n assets land => if on then min n assets-land else 0
def connectedHere : Article "US:864" :=
  ⟨direct (fun _ : Activity × Connection => true)
     (fun x => (businessUS x.1,connected x.1 x.2))⟩
theorem two_classifications (x : Activity) (n assets land : Nat) (h : land ≤ n) :
    connected x (.partnerExit true n assets land)+land ≤ n := by
  simp only [connected,↓reduceIte]; omega

inductive AlienExclusion where
  | internationalTraffic (equivalence : Bool)
  | temporaryForeignEmployer (fJorQ : Bool)
  | eligiblePacificEH | lawfulOffshoreParimutuel | none
def excluded872 : AlienExclusion → Bool
  | .internationalTraffic h | .temporaryForeignEmployer h => h
  | .lawfulOffshoreParimutuel | .eligiblePacificEH => true
  | .none => false
structure AlienAmount where
  usSource : Nat
  foreignConnectedOnly : Nat
  excluded : AlienExclusion
def beforeTreaty (a : AlienAmount) := if excluded872 a.excluded then 0 else a.usSource+a.foreignConnectedOnly
def alienGross : Article "US:872" :=
  ⟨checked (fun _ => true) (fun a => excluded872 a.excluded)
     (fun a => a.usSource+a.foreignConnectedOnly) (fun _ => 0) beforeTreaty (by intros;rfl)⟩
def alienDeductions : Article "US:873" :=
  ⟨direct (fun f : Bool × Nat × Nat × Nat => f.1)
     (fun (_,connectedDeductions,qualifyingCasualtyUS,charity) =>
        connectedDeductions+qualifyingCasualtyUS+charity)⟩
def fileTrue : Article "US:874" :=
  ⟨direct (fun _ : Bool × Nat × Nat × Nat × Nat => true)
      (fun (accurate,deduct,otherNonForeign,f906,protected31or33or34) =>
          if accurate then (deduct,otherNonForeign+f906+protected31or33or34) else (0,protected31or33or34))⟩
def charityReferences : Article "US:878" :=
  ⟨direct (fun foreignEducationalCharitableOrExempt => foreignEducationalCharitableOrExempt)
    (fun _ => ["US:512/a","US:4948"])⟩
end TaxLaw.International
