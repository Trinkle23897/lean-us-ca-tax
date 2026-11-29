import TaxLaw.DebtCertificate
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
def taxableAsset : Article "US:7301" :=
   ⟨direct (fun q : Bool × Bool => q.1 && q.2)
     (fun (_propertySubjectToTax,_coveredIntentOrFraudulentCustodyUnderA) => "May be seized and forfeited.")⟩
def noPropertyRights : Article "US:7302" :=
   ⟨direct (fun q : Bool × Bool => q.1 || q.2)
      (fun (_intendedUseForRevenueViolation,_actualSuchUse) => "Unlawful possession. No property rights under this rule.")⟩
def offendingItems : Article "US:7303" :=
   ⟨direct (fun specifiedStampOrArticle7208 : Bool => specifiedStampOrArticle7208)
     (fun _ => "Forfeiture authorized.")⟩
def fraudulentDrawback : Article "US:7304" :=
   ⟨direct (fun q : Nat × Bool => q.1>0)
     (fun (wrongfulClaimFraudEstablished,flatChosen) => if flatChosen then 500 else 3*wrongfulClaimFraudEstablished)⟩
def seizure : Article "US:7321" :=
  ⟨direct (fun forfeitable : Bool => forfeitable) (fun _ => "Secretary may seize.")⟩
def custody : Article "US:7322" :=
  ⟨direct (fun authorityToSeize : Bool => authorityToSeize) (fun _ => "Optional transfer to district marshal.")⟩
def inRem : Article "US:7323" :=
   ⟨onFacts (fun seizureDistrict : String => ("Proceed in rem in US district court of",seizureDistrict))⟩
def requireAppraisal : Article "US:7324" :=
   ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1)
    (fun (_coveredWasteOrExpense,_saleNeededInAgencyOpinion,requiredBond) =>
       ("Appraise",if requiredBond then "Return" else "Order sale on neglect or refusal."))⟩
structure Claimant where
  agencyAppraisedOpinion : Nat
  threeAppraiserValue : Nat
  firstPublication : Date
  noticeAndDescriptionCompliant : Bool
  validClaimInTime : Bool
  statutoryBondFiledInTime : Bool
def contested (x : Claimant) : Option String :=
   if x.validClaimInTime && x.statutoryBondFiledInTime then some "Refer"
   else if !x.validClaimInTime && !x.statutoryBondFiledInTime then some "Notice of sale and sale absent exception"
   else none
def smallerLot : Article "US:7325" :=
   ⟨direct (fun x : Claimant => x.agencyAppraisedOpinion≤100000 && x.threeAppraiserValue≤100000)
    (fun x => (3,days 30 x.firstPublication,2500,if x.noticeAndDescriptionCompliant then contested x else none))⟩
theorem claimed_asset (x : Claimant) (h : x.validClaimInTime) :
    contested x ≠ some "Notice of sale and sale absent exception" := by
  cases paid : x.statutoryBondFiledInTime <;> simp [contested,h,paid]
def customsRelief : Article "US:7327" :=
  ⟨direct (fun taxForfeiture : Bool => taxForfeiture)
     (fun _ => "Apply customs remission or mitigation provisions.")⟩
def forfeitureProcess : Article "US:7328" :=
   ⟨Remedy.references ["28 USC 2465","chapter 51","chapter 52","chapter 53"]⟩
def innocentHolder : Article "US:7341" :=
   ⟨direct (fun q : Bool × Bool × Nat => q.1)
    (fun (_intentOrFraudTaxUnpaidSale,transferredBonaFideInnocent,paid) =>
      (!transferredBonaFideInnocent,paid,50*paid,50*paid))⟩
def entryRefusals : Article "US:7342" :=
  ⟨onFacts (fun coveredRefusalsOf7606 : Nat => 500*coveredRefusalsOf7606)⟩
def corporatePerson : Article "US:7343" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (corporateOfficerOrEmployee,partnerOrEmployee,underRequiredDuty) := q
    (corporateOfficerOrEmployee || partnerOrEmployee) && underRequiredDuty)⟩
def revenueOfficer : Article "US:7344" :=
   ⟨direct (fun designatedOrActingInSuchCapacity : Bool => designatedOrActingInSuchCapacity)
      (fun _ => "Officer penalty provisions extend.")⟩
end TaxLaw.Proceedings
