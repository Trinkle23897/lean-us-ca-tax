import TaxLaw.WhichUnrelatedIncomeTax
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive Entertainment where
  | inFair | reservedByLaw | reducedShareLicense (maximumDays : Nat) | other
  deriving Repr,ToJson,FromJson,DecidableEq

/-- Analyze a separately classifiable activity, or the allocated
    portion of a mixed sponsorship payment (§513(i)(3)). Corporate
    purpose, cost allocation and legal labels are established facts. -/
inductive Event where
 | ordinary
 | fair (paragraph : Nat) (substantialRegularAgriculturalEducationalPurpose traditionalRecreation : Bool)
       (setting : Entertainment)
 | convention (paragraph : Nat) (qualifyingRegularShow traditionalActivity
       withQualifyingConvention industryOrEducationalPurpose designServesPurpose : Bool)
 | hospital (service501e1A both170b1Aiii : Bool) (mostInpatients : Nat)
       (solelyServesEligibleExemptPurposes : Bool) (charged actualIncludingAllowances : Nat)
 | bingo (wagersWinnersAndPrizesUsuallyInPerson ordinaryCommercial lawful : Bool)
 | poleRental (mutualOrCoopTelephoneOrElectric qualified501c12D : Bool)
 | solicitation (eligible501and170c2or3 : Bool) (costsToOneRecipientYearCents : List Nat)
       (requested expresslyConsented contributionRequest mayKeepRegardless : Bool)
 | donorOrMemberLists (bothEligible501and170c2or3 exchangeOrRental : Bool)
 | sponsorship (fromBusiness substantialBenefitIncludingAdsBeyondAcknowledgment
       exposureContingency regularNonEventPublication qualifiedShow : Bool)
 | debtPlan (services501q4B meets501q : Bool)
 deriving Repr,ToJson,FromJson

def fairSetting : Entertainment → Bool
  | .inFair | .reservedByLaw => true
  | .reducedShareLicense days => days≤20
  | .other => false

/-- Rev. Proc. 2024-40 gives $13.60 for 2025. All gifts to one
    recipient in the same calendar year share the ceiling. -/
def eventExclusion (state : Bool) : Event → Bool
 | .fair n substantial traditional setting =>
       [3,4,5].contains n && substantial && traditional && fairSetting setting
 | .convention n regularShow traditional conjunction goal design =>
       [3,4,5,6].contains n && regularShow && traditional && conjunction && goal && design
 | .hospital service both patients exercise fee cost =>
       service && both && patients≤100 && exercise && fee≤cost
 | .bingo live commercial lawful => live && !commercial && lawful
 | .poleRental organization qualified => !state && organization && qualified
 | .solicitation org prices requested consent appeal statement =>
       org && prices.sum≤1360 && !requested && !consent && appeal && statement
 | .donorOrMemberLists both exchange => both && exchange
 | .sponsorship business benefit contingent publication expo =>
       business && !benefit && !contingent && !publication && !expo
 | _ => false

def eventCondition (state : Bool) : Event → Prop
 | .fair n substantial traditional setting =>
       3≤n ∧ n≤5 ∧ substantial ∧ traditional ∧
       (setting = .inFair ∨ setting = .reservedByLaw ∨ ∃ d≤20,setting = .reducedShareLicense d)
 | .convention n expo activity together goal design =>
       3≤n ∧ n≤6 ∧ expo ∧ activity ∧ together ∧ goal ∧ design
 | .hospital service both beds exercise fee cost =>
       service ∧ both ∧ beds<101 ∧ exercise ∧ fee≤cost
 | .bingo live commercial lawful => live ∧ lawful ∧ ¬commercial
 | .poleRental member eligible => ¬state ∧ eligible ∧ member
 | .solicitation both prices request consent gift keep =>
       both ∧ prices.sum≤1360 ∧ ¬(request ∨ consent) ∧ gift ∧ keep
 | .donorOrMemberLists both exchange => both ∧ exchange
 | .sponsorship business benefit contingency publication expo =>
       business ∧ ¬(benefit ∨ contingency ∨ publication ∨ expo)
 | _ => False

theorem specified_event (b : Bool) (e : Event) : eventExclusion b e ↔ eventCondition b e := by
   have fair (x : Entertainment) : fairSetting x ↔
       (x = .inFair ∨ x = .reservedByLaw ∨ ∃ d≤20,x = .reducedShareLicense d) := by
       cases x <;> simp [fairSetting]
   cases e <;> simp [eventExclusion,eventCondition,fair] <;> grind

def forcedUnrelated : Event → Bool
  | .debtPlan s passes => s && !passes
  | _ => false

inductive Convenience where
   | none | class3OrPublicSchool (primaryListedPersons : Bool)
   | localEmployeesClass4 (formed : Nat) (specifiedItemsForMembersAtWork : Bool)
   deriving Repr,ToJson,FromJson
def convenienceRule : Convenience → Bool
   | .class3OrPublicSchool primary => primary
   | .localEmployeesClass4 before approved => before<19690527 && approved
   | _ => false

structure Activity where
   incomeFromSalesOrServicesOrOtherTrade : Bool
   relatedIgnoringFundingAndUseOfProfit : Bool
   regularByEntityOrPartnership : Bool
   trust681OrExempt401aOr501c17 : Bool
   substantiallyAllWorkUnpaid : Bool
   convenience : Convenience
   salesOfSubstantiallyAllContributedGoods : Bool
   event : Event
   deriving Repr,ToJson,FromJson

def generalTrade (x : Activity) :=
   if x.trust681OrExempt401aOr501c17 then x.regularByEntityOrPartnership
   else !x.relatedIgnoringFundingAndUseOfProfit && !x.substantiallyAllWorkUnpaid &&
       !convenienceRule x.convenience && !x.salesOfSubstantiallyAllContributedGoods

def separateTrade (ca : Bool) (x : Activity) :=
   forcedUnrelated x.event || (x.incomeFromSalesOrServicesOrOtherTrade &&
      generalTrade x && !eventExclusion ca x.event)

theorem activity_rule (ca : Bool) (x : Activity) (v : Bool) :
   some (separateTrade ca x)=some v ↔
     (v ↔ forcedUnrelated x.event ∨ (x.incomeFromSalesOrServicesOrOtherTrade ∧
         ¬eventCondition ca x.event ∧
         (if x.trust681OrExempt401aOr501c17 then x.regularByEntityOrPartnership=true
          else ¬(x.relatedIgnoringFundingAndUseOfProfit ∨ x.substantiallyAllWorkUnpaid ∨
                convenienceRule x.convenience ∨ x.salesOfSubstantiallyAllContributedGoods)))) := by
   rw [←specified_event]; simp [separateTrade,generalTrade];grind

theorem regularity_of_special_trust (x : Activity) (h : x.trust681OrExempt401aOr501c17)
  (p : ¬forcedUnrelated x.event) (ca : Bool) :
  separateTrade ca x → x.regularByEntityOrPartnership := by
  simp [separateTrade,generalTrade,h,p];grind

theorem pole_exception_only (x : Activity) :
    separateTrade true x ≠ separateTrade false x ↔
      x.event = .poleRental true true ∧ x.incomeFromSalesOrServicesOrOtherTrade ∧ generalTrade x := by
    cases h : x.event <;> simp [separateTrade,eventExclusion,forcedUnrelated,h] <;> grind

def businessEvent (e : Event) : Activity := ⟨true,false,true,false,false,.none,false,e⟩
end TaxLaw.EntityIncomeLaw
