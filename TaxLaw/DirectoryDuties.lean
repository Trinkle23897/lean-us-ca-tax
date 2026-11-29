import TaxLaw.StampCredit
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
def tier5 (prior5years : Nat) :=
 match prior5years with
 | 0 => (1000,2000) | 1 => (2500,3500)
 | 2 => (4000,5000) | 3 => (5500,6500)
 | _ => (0,10000)
def retailViolation (subject assistedFaceToFace delivery pact licenses escrow stateLocal reports lawfulVending : Bool) :=
 subject && !lawfulVending &&
 !(if delivery then pact && licenses && escrow && stateLocal && reports else assistedFaceToFace)
theorem face_not_enough (p l e r : Bool) :
 retailViolation true true true p l e false r false=true := by simp [retailViolation]
def suspend (breach hearing : Bool) (noticeDays : Nat) := breach && hearing && noticeDays≥10
def reissue (wholesale revoked suspended satisfactory : Bool) :=
 satisfactory || !(revoked || (wholesale && suspended))
theorem suspended_wholesaler : reissue true false true false = false := rfl
def bondWithdrawal (received : Date) :=
 months {received with day:=1} (if received.day≤15 then 1 else 2)
def barred (badLabel exportMarked altered imported5754AfterDate othersTrademark : Bool) :=
 badLabel || exportMarked || altered || imported5754AfterDate || othersTrademark
def violation_30101_7 : Article "CA:30101.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Nat =>
    let (covered,assisted,delivery,pact,license,escrow,stateLocal,reports,lawfulVending,prior5) := q
    if retailViolation covered assisted delivery pact license escrow stateLocal reports lawfulVending then some (5000,12,tier5 prior5) else none)⟩
def distributing_30140 : Article "CA:30140" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (intendsCoveredDistributorSale,solelyOrdersFromOutside,places) := q
    if intendsCoveredDistributorSale && !solelyOrdersFromOutside then places else 0)⟩
def trust_30141 : Article "CA:30141" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (applicant,approvedAmountAndForm,listedCashDepositOrSurety) := q
    (applicant && !approvedAmountAndForm,applicant && approvedAmountAndForm && listedCashDepositOrSurety))⟩
def effective_30143 : Article "CA:30143" :=
  ⟨onFacts bondWithdrawal⟩
def summary_30144 : Article "CA:30144" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (badBond,unpaid,suspended,cured,petitioned) := q
    (badBond || unpaid,suspended && cured,if suspended && petitioned then some 5 else none))⟩
def certificate_30146 : Article "CA:30146" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (certifiedDelinquency,depositedOrRealized) := q
    min certifiedDelinquency depositedOrRealized)⟩
def issue_30147 : Article "CA:30147" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (complete,requiredSecuritySatisfied,caPlaces) := q
    (if complete && requiredSecuritySatisfied then caPlaces else 0,true,false))⟩
def issue_30157 : Article "CA:30157" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (complete,caPlaces) := q
    (if complete then caPlaces else 0,true,false))⟩
def suspend_30148 : Article "CA:30148" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool × Bool =>
    let (violated,properShowCauseHearing,noticeDays,revoked,suspended,satisfactory) := q
    (suspend violated properShowCauseHearing noticeDays,reissue false revoked suspended satisfactory))⟩
def suspend_30158 : Article "CA:30158" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool × Bool =>
    let (violated,properShowCauseHearing,noticeDays,revoked,suspended,satisfactory) := q
    (suspend violated properShowCauseHearing noticeDays,reissue true revoked suspended satisfactory))⟩
def unlicensed_30149 : Article "CA:30149" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (required,operating,validLicense,corporateOfficers) := q
    if required && operating && !validLicense then some (true,corporateOfficers) else none)⟩
def unlicensed_30159 : Article "CA:30159" :=
  ⟨unlicensed_30149.rule⟩
def mustRegister_30151 : Article "CA:30151" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (distributorCollector30108,alreadyLicensedArticle1) := q
    distributorCollector30108 && !alreadyLicensedArticle1)⟩
def perSite_30155 : Article "CA:30155" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (wholesale,places) := q
    if wholesale then places else 0)⟩
def issuance_30156 : Article "CA:30156" :=
  ⟨CivicProperty.institution "RTC wholesaler license issuance has no issuance fee or bond under this part."⟩
def payment_30161 : Article "CA:30161" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (distribution,nonlicensedUse,authorizedException) := q
    distribution && !(nonlicensedUse || authorizedException))⟩
def prescribed_30162 : Article "CA:30162" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (d,approvedScan,encryptedDistributorAndAddress,dateAndDenomination) := q
    d.stamp≥20050101 && approvedScan && encryptedDistributorAndAddress && dateAndDenomination)⟩
def restriction_30163 : Article "CA:30163" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (label,exportOnly,altered,imported5754AfterDate,othersTrademark,appliedInstead,distributedWithoutRequiredIndicia) := q
    let prohibited := barred label exportOnly altered imported5754AfterDate othersTrademark
    (prohibited,(appliedInstead && prohibited) || distributedWithoutRequiredIndicia,appliedInstead && prohibited))⟩
def machine_30164 : Article "CA:30164" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (regulatedActivity,authorizedByRules) := q
    regulatedActivity && !authorizedByRules)⟩
def alternative_30165 : Article "CA:30165" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (particularType,boardRegulation) := q
    particularType && boardRegulation)⟩
def directory_30165_1 : Article "CA:30165.1" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool × Bool × Bool =>
    let (year,manufacturersRenewing,pending,agRetains,manufacturerBrandStyleListed,coveredActivity) := q
    (California.Date.mk year 4 29,California.Date.mk year 4 30,if year≥2023 then 1000*manufacturersRenewing else 0,pending && agRetains,coveredActivity && !manufacturerBrandStyleListed))⟩
def returns_30165_2 : Article "CA:30165.2" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × List Nat =>
    let (violationBCD,properNoticeDaysElapsed,curedByDay30,intentionalMaterialFalseReturnRetailValue) := q
    (violationBCD && properNoticeDaysElapsed≥30 && !curedByDay30,(intentionalMaterialFalseReturnRetailValue.map (fun v => max (5*v) 5000)).sum))⟩
def labor_30166_1 : Article "CA:30166.1" :=
  ⟨CivicProperty.institution "Board to report average stamp costs including labor by July 1, 2005."⟩
def remote_30140_1 : Article "CA:30140.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (notInBusinessHere,authorizingRules,holdsLicense) := q
    (notInBusinessHere && authorizingRules,holdsLicense))⟩
end TaxLaw.Stamped
