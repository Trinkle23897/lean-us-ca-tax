import TaxLaw.EnergyAccounts
import TaxLaw.PassageTax
namespace TaxLaw.Telephone
open SourceReading Procedure Merchants Lean
inductive Access where
 | land (physicalLocalHereEmergencyAccess : Bool) (eligibleOutwardLines capacity : Nat)
 | mobile (primaryHereEmergencyAccess : Bool) (uniqueAssignedNumbers : Nat)
 | broadband (sectionVoipPrimaryHere : Bool) (eligibleOutwardLines capacity : Nat)
 deriving Repr,DecidableEq,ToJson,FromJson
def entries : Access → Nat
 | .land here n k | .broadband here n k => if here then min n k else 0
 | .mobile here n => if here then n else 0
def voip (twoWayIP broadband network compatibleEquipment converted requiredFCC : Bool) :=
 twoWayIP && broadband && network && (compatibleEquipment || converted || requiredFCC)
theorem concurrency_limit (inCa : Bool) (n k : Nat) :
 entries (.land inCa n k) ≤ k ∧ entries (.broadband inCa n k) ≤ k := by
 cases inCa <;> simp [entries,Nat.min_le_right]
def excludedPerson (publicAgency nonprofitHospital nonprofitEducation : Bool) :=
 publicAgency || nonprofitHospital || nonprofitEducation
structure Subscription where
 month : Date
 line : Access
 lifelineOrPublicOrNoCharge : Bool
 excludedPersonOrConstitutionallyExempt : Bool
 alreadyAssessedThisMonth : Nat
 exemptionQuestionReceived : Option Date
 separatelyTaxableLocalAccessOtherwise : Bool
 longDistanceBundle : Bool
 federalExempt : Bool
 localCalculatedBillCents : Nat
 lineGroupingAndIndependentClassificationsVerified : Bool
 deriving ToJson,FromJson,Repr
def us (x : Subscription) :=
 let q : SpecialExcise.Communications :=
   ⟨x.separatelyTaxableLocalAccessOtherwise,false,x.longDistanceBundle,x.federalExempt,[x.localCalculatedBillCents]⟩
 if SpecialExcise.taxablePhone q then (3*x.localCalculatedBillCents+50)/100 else 0
def count (x : Subscription) :=
 if x.lifelineOrPublicOrNoCharge || x.excludedPersonOrConstitutionallyExempt then 0 else
 entries x.line-x.alreadyAssessedThisMonth
def amounts (n : Nat) := (41*n,8*n)
theorem state_independent (x : Subscription) (b : Bool) :
 count {x with longDistanceBundle:=b} = count x := rfl
theorem no_double_month (x : Subscription) (h : x.alreadyAssessedThisMonth=entries x.line) :
 count x = 0 := by simp [count,h]
structure Charges where
 federalCents : Nat
 countBeforeRuling : Nat
 surcharges911and988Cents : Option (Nat × Nat)
 rulingDue : Option Date
 totalCents : Option Nat
 deriving Repr,DecidableEq,ToJson
def rulingDate (day : Option Date) := day.map (Stamped.plus 30)
def bill (x : Subscription) : Except String Charges := do
 if !x.month.valid2025 || !x.lineGroupingAndIndependentClassificationsVerified ||
    x.exemptionQuestionReceived.any (fun d => !d.valid) ||
    x.alreadyAssessedThisMonth > entries x.line then
    throw "Check homogeneous access lines, concurrent capacity, month and federal local-only amount."
 let n := count x
 let pair := if x.exemptionQuestionReceived.isSome && n>0 then none else some (amounts n)
 return ⟨us x,n,pair,rulingDate x.exemptionQuestionReceived,
   pair.map (fun (a,b) => us x+a+b)⟩
def telephone (bundle : Bool) : Subscription :=
 ⟨⟨2025,1,31⟩,.land true 6 2,false,false,0,none,true,bundle,false,5000,true⟩
def already : Subscription := {telephone false with alreadyAssessedThisMonth:=2}
def notRuled : Subscription := {telephone false with exemptionQuestionReceived:=some ⟨2025,2,1⟩}
def name_41001 : Article "CA:41001" :=
  ⟨CivicProperty.institution "Emergency Telephone Users Surcharge Act."⟩
def excluded_41003 : Article "CA:41003" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (publicAgency,hospitalNonprofit,educationalNonprofit) := q
    excludedPerson publicAgency hospitalNonprofit educationalNonprofit)⟩
def department_41004 : Article "CA:41004" :=
  ⟨Utilities.authority_40005.rule⟩
def publicAgency_41006 : Article "CA:41006" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (californiaState,localEnumeratedHere,authorizedOrProvidesEmergency) := q
    californiaState || (localEnumeratedHere && authorizedOrProvidesEmergency))⟩
def supplier_41007 : Article "CA:41007" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (person,suppliesCoveredLineHere) := q
    person && suppliesCoveredLineHere)⟩
def entries_41007_1 : Article "CA:41007.1" :=
  ⟨onFacts entries⟩
def entries_41007_2 : Article "CA:41007.2" :=
  ⟨onFacts entries⟩
def entries_41007_3 : Article "CA:41007.3" :=
  ⟨onFacts entries⟩
def purchase_41007_4 : Article "CA:41007.4" :=
  -- Title, possession, exchange or barter suffices. The second field
  -- (consideration) remains in the input for previously saved requests.
  ⟨onFacts (fun q : Bool × Bool => q.1)⟩
def retail_41007_5 : Article "CA:41007.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (advancedMobileServicesPredetermined,saleForRegularResale) := q
    advancedMobileServicesPredetermined && !saleForRegularResale)⟩
def month_41008 : Article "CA:41008" :=
  ⟨onFacts (fun day : Date => (day.year,day.month))⟩
def user_41009 : Article "CA:41009" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (covered,subscribed,here,liable) := q
    covered && subscribed && here && liable)⟩
def stateLine_41010 : Article "CA:41010" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (line233,caBillingAddress) := q
    line233 && caBillingAddress)⟩
def publicPhone_41012 : Article "CA:41012" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (companyFurnished,coin,publicAccess) := q
    companyFurnished && coin && publicAccess)⟩
def levies_41013 : Article "CA:41013" :=
  ⟨onFacts (fun date : Date => (date.stamp≥20200101,date.stamp≥20230101))⟩
def definition_41016_5 : Article "CA:41016.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (ip,broadband,network,equipment,conversion,mandated) := q
    voip ip broadband network equipment conversion mandated)⟩
def scope_41019_5 : Article "CA:41019.5" :=
  ⟨CivicProperty.institution "The VoIP surcharge amendment does not regulate VoIP telephone communications generally."⟩
def line_41020 : Article "CA:41020" :=
  ⟨onFacts bill⟩
def line_41046 : Article "CA:41046" :=
  ⟨onFacts bill⟩
def constitutional_41027 : Article "CA:41027" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (levyProhibited,liability) := q
    if levyProhibited then 0 else liability)⟩
def pending_41049 : Article "CA:41049" :=
  ⟨onFacts (fun q : Option Date × Bool =>
    let (validRulingRequestReceived,ruled) := q
    (rulingDate validRulingRequestReceived,validRulingRequestReceived.isSome && !ruled))⟩
end TaxLaw.Telephone
