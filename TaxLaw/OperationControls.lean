import TaxLaw.BondWithdrawals
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
open DrinkTaxes
structure Transfer where
  governedUntaxedBetweenBondsApproved : Bool
  bulk : Bool
  industrial5235 : Bool
  sameOrControlledGroup : Bool
  year : Nat
  fromProducerOrProcessorForBottlingOrStorageAndReturnedForRemoval : Bool
  retainedTitleContinuously : Bool
def internal (q : Transfer) :=
 q.governedUntaxedBetweenBondsApproved && (q.bulk || q.industrial5235 ||
     (q.sameOrControlledGroup && q.year>2017) ||
     (q.fromProducerOrProcessorForBottlingOrStorageAndReturnedForRemoval && q.retainedTitleContinuously))
theorem title_or_group (q : Transfer) (i : internal q) (h : !q.bulk) (j : !q.industrial5235) :
 (q.sameOrControlledGroup ∧ q.year>2017) ∨ q.retainedTitleContinuously := by
  simp only [internal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at i
  grind
def recordsKept (requiredMonths availableMonths : Nat) (traceActions copies openForInspection : Bool) :=
 availableMonths≥requiredMonths && traceActions && copies && openForInspection
def recordRule (detail : String) := onFacts (fun q : Nat × Nat × Bool × Bool × Bool =>
   (detail,recordsKept q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
def officialControls (q : Bool × Bool × Bool × Bool) :=
 let (onSubjectPremises,officialOnDuty,businessHours,requiresAccess) := q
 let allowed := onSubjectPremises && officialOnDuty
 (allowed,allowed && businessHours,allowed && requiresAccess)
def regulations : Article "US:5201" :=
  ⟨expected "Authorized operations remain subject to Treasury regulations."⟩
def supervision : Article "US:5202" :=
  ⟨expected "Apply prescribed supervision and controls to all operations on covered premises."⟩
def entry : Article "US:5203" :=
  ⟨onFacts officialControls⟩
def measurements : Article "US:5204" :=
  ⟨inspection "Secretary may require gauging and uniform revenue measurements."⟩
def containers : Article "US:5206" :=
  ⟨expected "Comply with prescribed container and marking rules for covered transactions."⟩
def accounting : Article "US:5207" :=
  ⟨recordRule "Plant operations records and report copies subject to business-hour inspection."⟩
def holding : Article "US:5211" :=
  ⟨onFacts (fun q : Nat × Nat => let (preGaugeDuration,reasonablyNecessary) := q; decide (preGaugeDuration≤reasonablyNecessary))⟩
def withinBond : Article "US:5212" :=
  ⟨direct internal (fun _ => "Eligible in-bond transfer. Not a withdrawal.")⟩
def operations : Article "US:5216" :=
  ⟨regulations.rule⟩
def starting : Article "US:5221" :=
  ⟨restriction "Starting operations without advance written notice prohibited."⟩
def premises : Article "US:5222" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
     let (otherwiseProhibitedOutsideBond,authorizedVinegarPlant,authorizedBreweryOrWineMaterial,
           exempt5042or5053e,fermentationVinegar) := q
     prohibited otherwiseProhibitedOutsideBond (authorizedVinegarPlant || authorizedBreweryOrWineMaterial ||
           exempt5042or5053e || fermentationVinegar))⟩
def substitutedOrigin : Article "US:5223" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_legalReprocessingInBond,_afterProductionGauge) => "New origin obligation. Extinguish old taxes, liens and bonds.")⟩
def deposit : Article "US:5231" :=
  ⟨expected "On entry under 5211, deposit as prescribed in eligible facilities."⟩
def domesticTreatment : Article "US:5232" :=
  ⟨grant "Eligible import in bond subject on withdrawal to authorized domestic rules."⟩
def industrial : Article "US:5235" :=
  ⟨grant "Specified industrial transaction permitted before tax determination."⟩
def risk : Article "US:5236" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_foundUnsafeOrUnfit,_greatLossRisk) => "Secretary may require discontinuance and relocation.")⟩
def processing : Article "US:5241" :=
  ⟨grant "Qualified bonded processor subject to statutory and regulatory conditions."⟩
def materialApproval : Article "US:5242" :=
  ⟨expected "Materials subject to suitability, approval and control requirements."⟩
def abandoned : Article "US:5243" :=
  ⟨grant "Abandoned to United States. Authorized disposal to proprietor without payment."⟩
end TaxLaw.AlcoholLaw
