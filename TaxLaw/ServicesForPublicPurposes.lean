import TaxLaw.ExemptEntityReinstatement
namespace TaxLaw.EntityIncomeLaw
open Lean

inductive Service where
  | data | purchaseIncludingGroupInsurance | warehouse | billOrCollectIncludingRecourse
  | food | clinical | industrialEngineering | laboratory | printing | communications
  | recordCenter | personnelIncludingSelectionTraining | laundry | other
  deriving Repr,FromJson,ToJson,DecidableEq
inductive Hospital where
  | charityExemptHere | constituentWouldSeparatelyQualify
  | usCaOrLocalOrInstrumentality | otherStateDCOrPossessionOrInstrumentality | other
  deriving Repr,FromJson,ToJson,DecidableEq

structure CentralServices where
  solePurposesAndCentralServicesExerciseExemptFunctions : Bool
  services : List Service
  distinctExclusiveRecipients : List Hospital
  cooperative : Bool
  allocatesOrPaysAllNetByServices : Bool
  withinEightAndHalfMonths : Bool
  issuedStock : Bool
  allOutstandingStockHeldByPatrons : Bool
  exemptionGrantedThroughThisTreatment : Bool
  deriving Repr,FromJson,ToJson

def namedServices (ca : Bool) (s : CentralServices) :=
    !s.services.isEmpty && !s.services.contains .other && (ca || !s.services.contains .laundry)
def eligibleHospitals (ca : Bool) (s : CentralServices) :=
    s.distinctExclusiveRecipients.length≥2 && !s.distinctExclusiveRecipients.contains .other &&
       (!ca || !s.distinctExclusiveRecipients.contains .otherStateDCOrPossessionOrInstrumentality)

def admitsCoop (ca : Bool) (s : CentralServices) :=
    s.solePurposesAndCentralServicesExerciseExemptFunctions && namedServices ca s &&
    eligibleHospitals ca s && s.cooperative && s.allocatesOrPaysAllNetByServices &&
    s.withinEightAndHalfMonths && (!s.issuedStock || s.allOutstandingStockHeldByPatrons)

def healthCoop (ca : Bool) (s : CentralServices) :=
    let yes := admitsCoop ca s
    (yes,yes && s.exemptionGrantedThroughThisTreatment)

theorem services_and_patronage (ca : Bool) (s : CentralServices) (v : Bool × Bool) :
   some (healthCoop ca s)=some v ↔
    (v.1 ↔ s.solePurposesAndCentralServicesExerciseExemptFunctions ∧
      s.services≠[] ∧ Service.other∉s.services ∧ (Service.laundry∈s.services → ca) ∧
      2≤s.distinctExclusiveRecipients.length ∧ Hospital.other∉s.distinctExclusiveRecipients ∧
      (ca → Hospital.otherStateDCOrPossessionOrInstrumentality∉s.distinctExclusiveRecipients) ∧
      s.cooperative ∧ s.allocatesOrPaysAllNetByServices ∧ s.withinEightAndHalfMonths ∧
      (s.issuedStock → s.allOutstandingStockHeldByPatrons)) ∧
    (v.2 ↔ v.1 ∧ s.exemptionGrantedThroughThisTreatment) := by
   have someService : (!s.services.isEmpty) ↔ s.services≠[] := by simp
   have site : namedServices ca s ↔
       s.services≠[] ∧ Service.other∉s.services ∧ (Service.laundry∈s.services → ca) := by
     simp [namedServices];grind
   have places : eligibleHospitals ca s ↔
       2≤s.distinctExclusiveRecipients.length ∧ Hospital.other∉s.distinctExclusiveRecipients ∧
       (ca → Hospital.otherStateDCOrPossessionOrInstrumentality∉s.distinctExclusiveRecipients) := by
     simp [eligibleHospitals];grind
   have both : admitsCoop ca s ↔ s.solePurposesAndCentralServicesExerciseExemptFunctions ∧
       namedServices ca s ∧ eligibleHospitals ca s ∧ s.cooperative ∧ s.allocatesOrPaysAllNetByServices ∧
       s.withinEightAndHalfMonths ∧ (s.issuedStock → s.allOutstandingStockHeldByPatrons) := by
     simp [admitsCoop];grind
   rw [site,places] at both
   simp only [and_assoc] at both
   rw [←both]
   rcases v with ⟨a,b⟩; simp [healthCoop];grind

def cleanedSheets (laundry : Bool) : CentralServices :=
   ⟨true,if laundry then [.laundry] else [.personnelIncludingSelectionTraining],
     [.charityExemptHere,.usCaOrLocalOrInstrumentality],true,true,true,true,true,true⟩

structure Provider where
  ownedAndOperatedHospitalParticipates1855d : Bool
  sponsorIsTaxExempt : Bool
  materialInterestOfPerson : Bool
  deriving Repr,FromJson,ToJson

def protectedSponsor (p : Provider) :=
   (p.ownedAndOperatedHospitalParticipates1855d,
      p.ownedAndOperatedHospitalParticipates1855d && p.materialInterestOfPerson)

theorem sole_ground_and_private_interest (p : Provider) (v : Bool × Bool) :
    some (protectedSponsor p)=some v ↔
       (v.1 ↔ p.ownedAndOperatedHospitalParticipates1855d) ∧
       (v.2 ↔ v.1 ∧ p.materialInterestOfPerson) := by
    cases v; simp [protectedSponsor];grind

theorem provider_need_not_be_exempt (s : Provider) :
    protectedSponsor {s with sponsorIsTaxExempt:=false}=protectedSponsor s := rfl

structure Nursery where
   offsite : Bool
   substantiallyAllEnablesGainfulEmployment : Bool
   availableToPublic : Bool
   deriving Repr,FromJson,ToJson

def educationalCare (ca : Bool) (s : Nursery) :=
   let educational := s.offsite && s.substantiallyAllEnablesGainfulEmployment && s.availableToPublic
   (educational,educational && !ca)

theorem childcare_and_transfer_tax (ca : Bool) (s : Nursery) (v : Bool × Bool) :
   some (educationalCare ca s)=some v ↔
      (v.1 ↔ s.offsite ∧ s.substantiallyAllEnablesGainfulEmployment ∧ s.availableToPublic) ∧
      (v.2 ↔ v.1 ∧ ¬ca) := by
    cases v; simp [educationalCare];grind

structure Instrument where
   stateInstrumentality : Bool
   exemptionGrantedByCAStatute : Bool
   grantStamp : Nat
   appliesToChapterTwoOrThree : Bool
   deriving Repr,FromJson,ToJson

def mustBeInPart (s : Instrument) :=
   s.stateInstrumentality && s.exemptionGrantedByCAStatute && s.grantStamp≥19850101 && s.appliesToChapterTwoOrThree

theorem location_requirement (s : Instrument) (v : Bool) :
    some (mustBeInPart s)=some v ↔ (v ↔ s.stateInstrumentality ∧ s.exemptionGrantedByCAStatute ∧
       s.grantStamp≥19850101 ∧ s.appliesToChapterTwoOrThree) := by
    simp [mustBeInPart];grind

structure Bingo where
    exemptArticle : Bool
    permittedPenal326_5 : Bool
    proceedsExclusivelyCharitable : Bool
    deriving Repr,FromJson,ToJson
def protectedGame (x : Bingo) :=
   x.exemptArticle && x.permittedPenal326_5 && x.proceedsExclusivelyCharitable
theorem exemption_not_lost_for_games (x : Bingo) (v : Bool) :
   some (protectedGame x)=some v ↔
    (v ↔ x.exemptArticle ∧ x.permittedPenal326_5 ∧ x.proceedsExclusivelyCharitable) := by
    simp [protectedGame];grind
end TaxLaw.EntityIncomeLaw
