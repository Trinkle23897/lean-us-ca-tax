import TaxLaw.Conversion

namespace TaxLaw.Disposition
open SourceReading Lean

inductive ConversionInquiry where
  | property (x : Conversion) (p : Bought)
  | money (x : MoneyEvent)
  | declaration (n : NoticeInterval)
  | earlierYear (electedAndDeficiencyFromElection purchasedBeforeLastGainYear : Bool) (lastDeadline : Date)
  | basis (b : ReplacementBasis)
  | deem (r : Reason)
  | weather (w : Weather)
  | newLivestockUse (p : Substitute)
  | display (d : Display)
  | same (x : Conversion) (p : Bought)
  | disaster (homeOrContentsInsurance unscheduledPersonal businessTangible : Bool)
  | related (k : Kin)
  | microwaveOrHazard (microwave : Bool)
  | references

inductive ConversionAnswer where
  | noGain | ordinary | money (s : ReplacementResult) | basis (b : AdjustmentBasis)
  | periodOpenAtLeastTo (d : Date)
  | yes (result : Bool)
  | relatedStockOrPropertyBar (result : Bool)
  | weather (countYearsAndMayExtend : Nat × Nat × Bool)
  | same (qualifies : Bool) (years : Nat)
  | real (value : Option Bool)
  | poolAndAllowEitherReplacement | sectionReferenceReview (subject : String)
  | references (holding character home : Nat)

def conversionAnswer (ca : Bool) : ConversionInquiry → ConversionAnswer
  | .property x p =>
    if involuntary x.reason && !forbidden p.parties && similarUse ca x p then .noGain else .ordinary
  | .money s => if involuntary s.event.reason then .money (moneyTerms ca s) else .ordinary
  | .declaration n => if n.election then .periodOpenAtLeastTo (floorOnAssessment ca n) else .ordinary
  | .earlierYear yes pre d => if yes && pre then .periodOpenAtLeastTo d else .ordinary
  | .basis b => .basis (postEvent ca b)
  | .deem r => .yes (involuntary r)
  | .weather w => if animalCount w > 0 then .weather (weatherTerms w) else .ordinary
  | .newLivestockUse p => .yes (specialFarmUse p)
  | .display d => .real (displayElection (if ca then .companyCA else .federal) d)
  | .same x p => .same (similarUse ca x p) (replacementYears ca (boughtUnder x p))
  | .disaster home unscheduled business =>
    if home then (if unscheduled then .noGain else .poolAndAllowEitherReplacement)
    else .yes business
  | .related k => .relatedStockOrPropertyBar (forbidden k)
  | .microwaveOrHazard mw =>
    if ca then .sectionReferenceReview (if mw then "1033(j) microwave" else "1033(k) hazard")
    else .yes (!mw)
  | .references => .references 1223 1231 121

-- Prevent the mismatched RTC cross-reference from being bypassed
-- by inserting the federal hazard reason into a California inquiry.
def needsHistory : Reason → Bool
  | .governmentStaffordOrFloodMitigation => true
  | _ => false

def historyAffected : ConversionInquiry → Bool
  | .property x _ | .same x _ => needsHistory x.reason
  | .money x => needsHistory x.event.reason
  | .deem r => needsHistory r
  | _ => false

def caConversion (q : ConversionInquiry) :=
  if historyAffected q then ConversionAnswer.sectionReferenceReview "1033(k) hazard"
  else conversionAnswer true q

theorem unbridged_hazard (q : ConversionInquiry) (h : historyAffected q) :
    caConversion q = .sectionReferenceReview "1033(k) hazard" := by simp [caConversion,h]

def involuntaryConversions : Article "US:1033" := ⟨direct (fun _ => true) (conversionAnswer false)⟩
def sign : Article "CA:18037" := ⟨direct (fun _ => true) (displayElection .individualCA)⟩

inductive Original where
  | property (x : Conversion) (p : Bought)
  | earlier (disposition received gain promptlySpentInGoodFaithOnSimilarControlOrFund : Nat)
  | control (p : Bought)

def originalConversion : Article "CA:24943" :=
  ⟨direct (fun q : Original => match q with
    | .earlier d _ _ _ => d < 19530101
    | _ => true) (fun q => match q with
    | .property x p => caConversion (.property x p)
    | .earlier _ a g c =>
      let recognized := min g (a-c)
      .money ⟨recognized,g-recognized,[c]⟩
    | .control p => .yes (control80 p))⟩

def modern : Article "CA:24944" := ⟨direct (fun x : MoneyEvent => x.event.disposed.stamp ≥ 19530101)
  (fun x => caConversion (.money x))⟩
def assessment : Article "CA:24945" := ⟨direct NoticeInterval.election (floorOnAssessment true)⟩
def earlierDeficiency : Article "CA:24946" := ⟨direct (fun q : ConversionInquiry =>
  match q with | .earlierYear true true _ => true | _ => false) caConversion⟩
def involuntaryBasis : Article "CA:24947" := ⟨direct (fun _ => true) (postEvent true)⟩
def irrigated : Article "CA:24948" := ⟨direct (fun r : Reason =>
  match r with | .irrigationAcreageFederal => true | _ => false) involuntary⟩
def livestock : Article "CA:24949" := ⟨direct (fun r : Reason =>
  match r with | .livestockDisease => true | _ => false) involuntary⟩
def weatherSales : Article "CA:24949.1" := ⟨direct (fun x => animalCount x > 0) weatherTerms⟩
def eminent : Article "CA:24949.2" := ⟨direct (fun q : ConversionInquiry =>
  match q with | .same x _ => condemned true x | .display _ => true | _ => false) caConversion⟩
def livestockUse : Article "CA:24949.3" := ⟨direct (fun _ => true) specialFarmUse⟩
def adopts : Article "CA:24949.5" := ⟨direct (fun q : ConversionInquiry =>
  match q with | .related _ | .disaster .. | .microwaveOrHazard _ => true | _ => false) caConversion⟩

end TaxLaw.Disposition
