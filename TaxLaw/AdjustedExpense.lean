import TaxLaw.OmittedCommunity
import TaxLaw.MeasuredEarnings
namespace TaxLaw.ReceiptsLaw
open Lean
open Definitions
deriving instance Repr,ToJson,FromJson for Category, Entity, Overall
-- Whole dollars eligible before §67, final amounts in cents.
-- Apply §67 first and any §162(a) dollar ceiling afterward.
structure Floor where
  agi : Int
  amounts : List (Category × Nat)
  deriving Repr,ToJson,FromJson
def subject (ca current : Bool) (x : Floor) : Nat :=
  ((x.amounts.filter fun p => miscellaneous ca (if current then 2026 else 2025) p.1 p.2).map Prod.snd).sum
def allowedBy67 (ca current : Bool) (x : Floor) : Nat × Nat :=
  let f := subject ca current x
  (if ca then 100*f-2*x.agi.toNat else 0,100*((x.amounts.map Prod.snd).sum-f))
def Limits67 (ca current : Bool) (x : Floor) (v : Nat × Nat) : Prop :=
  let n := subject ca current x
  v.2+100*n=100*(x.amounts.map Prod.snd).sum ∧
  (if ca ∧ 50*n>x.agi.toNat then v.1+2*x.agi.toNat=100*n else v.1=0)
theorem only_excess (ca current : Bool) (x : Floor) (v : Nat × Nat) :
    some (allowedBy67 ca current x) = some v ↔ Limits67 ca current x v := by
  have p (xs : List (Category × Nat)) (filterBy : Category × Nat → Bool) :
      ((xs.filter filterBy).map Prod.snd).sum ≤ (xs.map Prod.snd).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => cases h : filterBy x <;> simp [h] <;> omega
  have q : subject ca current x ≤ (x.amounts.map Prod.snd).sum := p _ _
  cases v
  simp [allowedBy67,Limits67]
  grind
theorem residual_categories (ca cur : Bool) (kind : Category) (d : Nat) :
   miscellaneous ca (if cur then 2026 else 2025) kind d ↔
   kind = .other ∨ (kind = .educator ∧ (ca ∨ ¬cur)) ∨
   (kind = .caUtility17208 ∧ ¬ca) ∨ (kind = .caClaim17049 ∧ (¬ca ∨ d ≤ 3000)) := by
   cases kind <;> cases cur <;> simp [miscellaneous]

def impairment (handicap190b3 necessaryExpensesAtWork deductible162 : Bool) :=
  if handicap190b3 && necessaryExpensesAtWork && deductible162 then
    Category.impairment190b3necessaryAtWork162 else .other
theorem three_requirements (a b c current ca : Bool) (n : Nat) :
   miscellaneous ca (if current then 2026 else 2025) (impairment a b c) n = false ↔
    a ∧ b ∧ c := by
   unfold impairment
   split <;> simp_all [miscellaneous] <;> grind

def indirect (p : Entity) (v : Bool) : Prop :=
  v = false ↔ p.cooperativeOrREIT ∨ (p.estateOrTrust ∧ ¬p.regulationsCoverFiduciary) ∨
   (p.regulatedInvestmentCompany ∧ (p.continuousPublicOfferingOrRegularEstablishedMarketTrades ∨
     500 ≤ p.minimumHoldersThroughoutYear ∨
     p.netRedemptionAndRegulatedLowerRequirement.getD 500 ≤ p.minimumHoldersThroughoutYear))
theorem directions67 (e : Entity) (v : Bool) :
    some (antiBypass e) = some v ↔ indirect e v := by
    simp [antiBypass,indirect];grind
def trustAdjusted (p : Int × Nat × Nat) : Int := p.1-p.2.1-p.2.2
theorem treated_above (p : Int × Nat × Nat) (v : Int) :
    some (trustAdjusted p) = some v ↔ v+p.2.1+p.2.2 = p.1 := by
    simp [trustAdjusted];omega

def educatorClaim (next : Bool) (p : Instructor × Nat) :=
   supplementalEducator (if next then 2026 else 2025) p.1 p.2
theorem coach_as_instructor (next : Bool) (p : Instructor × Nat) (d : Nat) :
   some (educatorClaim next p) = some d ↔
    (if next ∧ eligibleFacility 2026 p.1.facility ∧ p.1.job ≠ .other ∧ p.1.hours ≥ 900 then
     d = p.1.pedagogicalCurriculumOrStudentDevelopment162 + p.1.qualifyingClassroomCost162 +
      p.1.nonathleticPEAndOtherInstructionOnly - (p.1.taxFreeOrReimbursed+p.2)
     else d = 0) := by
   cases next <;> simp [educatorClaim,supplementalEducator] <;> grind

-- §68 is applied last. Preserve the denominator 37.
def reductionNumerator (newText : Bool) (x : Overall) : Option Nat :=
   if x.year ≠ (if newText then 2026 else 2025) then none
   else some (if newText && x.individual then laterReduction37ths x else 0)
theorem cap37 (newText : Bool) (x : Overall) (v : Nat) :
   reductionNumerator newText x = some v ↔ x.year = (if newText then 2026 else 2025) ∧
   (if newText ∧ x.individual then
     let added := (x.taxableBeforeSection + x.itemizedAfterOtherLimits-x.bracket37Starts).toNat
     v ≤ 2*x.itemizedAfterOtherLimits ∧ v ≤ 2*added ∧
     (v = 2*x.itemizedAfterOtherLimits ∨ v = 2*added)
    else v=0) := by
    simp [reductionNumerator,laterReduction37ths];grind
def restore (n : Nat) : Floor := ⟨62499,[(.caClaim17049,n),(.other,1260)]⟩
def managedFund (n : Nat) : Entity := ⟨true,false,n,none,false,false,false⟩
def coach : Instructor × Nat :=
  (⟨.interscholasticSportsAdministratorOrCoach,.stateRecognizedK12,955,112,105,350,100⟩,0)
def ceiling (y : Nat) : Overall := ⟨y,true,650000,25900,640600⟩
end TaxLaw.ReceiptsLaw
