import TaxLaw.ContractTaxReserves

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers (SeparateQuarter SeparateFund peak)

inductive SeparateContract where
  | annuity | life | fundingRetiredLives | otherPension | other
  deriving Repr, DecidableEq, FromJson, ToJson

-- §1.817-5(b)(3). Test the non-Treasury balance against the
-- concentration limits increased by half the Treasury percentage.
def treasuryDiverse (treasury : Nat) (others : List Nat) :=
  let assets := others.sum+treasury
  let fits := fun n pct => decide (100*assets*peak others n ≤ (pct*assets+50*treasury)*others.sum)
  treasury > 0 && fits 1 55 && fits 2 70 && fits 3 80 && fits 4 90
theorem ninety_percent_treasury :
    treasuryDiverse 90000 [10000] = true ∧ treasuryDiverse 89999 [10001] = false := by decide +kernel

structure InvestedQuarter where
  treasury : Nat
  distinctOtherIssuers : List Nat
  safeHarbor : Option Funds.Quarter
  otherRelief : Bool
  deriving Repr, FromJson, ToJson
def treasuryAlternative (life : Bool) (q : InvestedQuarter) :=
  life && treasuryDiverse q.treasury q.distinctOtherIssuers
def testedQuarter (life : Bool) (q : InvestedQuarter) : SeparateQuarter :=
  ⟨q.treasury::q.distinctOtherIssuers,q.safeHarbor,treasuryAlternative life q || q.otherRelief⟩

structure VariableInsurer where
  kind : SeparateContract
  stateSegregated : Bool
  appropriateBenefitsOrPaymentsTrackReturnsAndMarket : Bool
  guaranteeExcess : Nat
  reasonableUsualOrPrescribed : Option Bool
  recognizedMortality : Bool
  companyWideExperience : Bool
  alsoWritesFixedPolicies : Bool
  pension : Bool
  earlierUncuredFailure : Bool
  quarters : List InvestedQuarter
  ricOrTrustInsurerOwners : Bool
  permittedManagerOwners : Bool
  anyOtherOwners : Bool
  lookThroughIssuersAndReliefVerified : Bool
  originalBasis : Nat
  appreciationInReserves : Nat
  depreciationInReserves : Nat
  increaseInClaims : Nat
  decreaseInClaims : Nat
  deriving Repr, FromJson, ToJson

def reflectsMarket (x : VariableInsurer) :=
  x.kind != .other && x.stateSegregated && x.appropriateBenefitsOrPaymentsTrackReturnsAndMarket &&
    (x.kind != .otherPension || x.pension)
def usesLookThrough (x : VariableInsurer) :=
  !x.anyOtherOwners && (x.ricOrTrustInsurerOwners || x.permittedManagerOwners)
def testedPolicyFund (x : VariableInsurer) : SeparateFund :=
  ⟨x.pension,x.earlierUncuredFailure,x.quarters.map (testedQuarter (x.kind == .life)),
    x.lookThroughIssuersAndReliefVerified⟩
def reflectedAtClose (x : VariableInsurer) : Int := (x.appreciationInReserves : Int)-x.depreciationInReserves
def reflectedInBenefits (x : VariableInsurer) : Int := (x.increaseInClaims : Int)-x.decreaseInClaims
def basisOfVariable (x : VariableInsurer) :=
  Insurers.variableBasis x.originalBasis (reflectedAtClose x + reflectedInBenefits x)
theorem reflection_reconciles_basis (x : VariableInsurer) :
    basisOfVariable x - reflectedAtClose x - reflectedInBenefits x = x.originalBasis := by
  unfold basisOfVariable Insurers.variableBasis
  omega

def variableRows (x : VariableInsurer) : List Finding :=
  let varPolicy := reflectsMarket x
  let fund := testedPolicyFund x
  let known := varPolicy && Insurers.establishedFund fund
  let tax := known && Insurers.retained fund 4 && x.reasonableUsualOrPrescribed.isSome &&
    basisOfVariable x ≥ 0
  let kind := fun (k : SeparateContract) => varPolicy && x.kind == k
  let annuity := kind .annuity || kind .otherPension
  let generalAnnuity := x.recognizedMortality && (!x.companyWideExperience || !x.alsoWritesFixedPolicies)
  let tests := fun (p : SeparateQuarter → Bool) => countIf known ((fund.quarters.filter p).length)
  let say := instructionIf varPolicy
  [balanceIf tax (-reflectedAtClose x),amountIf tax x.appreciationInReserves,amountIf tax x.depreciationInReserves,
   balanceIf tax (-reflectedInBenefits x),balanceIf tax (basisOfVariable x),
   amountIf tax (x.appreciationInReserves+x.increaseInClaims),
   amountIf tax (x.depreciationInReserves+x.decreaseInClaims),
   balanceIf tax (reflectedAtClose x+reflectedInBenefits x),
   say "Separately account for all attributable tax items and allocate shared items.",
   instructionIf (tax && x.reasonableUsualOrPrescribed == some true) "Use the reasonable regular method.",
   instructionIf (tax && x.reasonableUsualOrPrescribed == some false) "Use the prescribed method.",
   say "Variable contract.",say "State-required segregated account.",say "Eligible contract type.",
   instructionIf annuity "Annuity payments.",instructionIf (kind .life) "Life contract.",
   instructionIf (kind .fundingRetiredLives) "Retired-lives funding under §807(c)(6).",
   say "Current investment return and market value reflected.",
   instructionIf annuity "Annuity contributions or payments vary.",
   instructionIf (kind .life) "Death benefit or coverage period varies.",
   instructionIf (kind .fundingRetiredLives) "Fund receipts or payments vary.",
   amountIf varPolicy x.guaranteeExcess ++
     instructionIf varPolicy "Carry excess guarantee in the general account." ++
     instructionIf (!x.appropriateBenefitsOrPaymentsTrackReturnsAndMarket) "Variable status ends when tracking ceases.",
   instructionIf (kind .otherPension) "Qualifying noninsurance pension treated as an annuity.",
   say "Market and return tracking constitutes assumed interest for §816(b)(1)(A).",
   say "Use prescribed additional separate computations.",
   instructionIf (annuity && generalAnnuity) "Included variable annuity.",
   instructionIf (annuity && x.recognizedMortality) "Recognized mortality tables.",
   instructionIf (annuity && generalAnnuity && !x.companyWideExperience) "Segregated account investment experience.",
   instructionIf (annuity && generalAnnuity && x.companyWideExperience) "Company-wide investment experience.",
   instructionIf (x.companyWideExperience && x.alsoWritesFixedPolicies) "Company-wide alternative unavailable.",
   countIf known (((Insurers.allPeriods fund).filter id).length) ++
     instructionIf (known && !Insurers.retained fund 4) "Lose contract treatment for the failed period and thereafter." ++
     reviewIf (varPolicy && !tax) "Review the failure date, permanent effects, relief, separate accounting and basis.",
   tests (fun q => q.safeBasis.any Insurers.safeQuarter),
   tests (fun q => q.safeBasis.any Funds.diversified),
   tests (fun q => q.safeBasis.any (fun b => 100*b.cashGovAndOtherRIC ≤ 55*Funds.assets b)),
   countIf known ((x.quarters.filter (treasuryAlternative (x.kind == .life))).length),
   instructionIf (usesLookThrough x) "All beneficial interests are held by authorized persons.",
   instructionIf x.ricOrTrustInsurerOwners "Insurers or affiliates hold through general or segregated accounts.",
   instructionIf x.permittedManagerOwners "Managers or affiliates hold for creation or management.",
   instructionIf (usesLookThrough x) "Test underlying RIC or trust assets.",
   say "Independent investment advisers permitted.",say "Treat each federal agency or instrumentality as a distinct issuer."]

def treasuryPolicy (treasury : Nat) : VariableInsurer :=
  let other : InvestedQuarter := ⟨0,[35,30,14,10,7,4],none,false⟩
  let special : InvestedQuarter := ⟨treasury,[100000-treasury],none,false⟩
  ⟨.life,true,true,5000,some true,true,false,true,false,false,[other,special,other,other],
   true,true,false,true,700000,120000,30000,7000,1000⟩
theorem treasury_waiver_limited_to_life :
    Insurers.allPeriods (testedPolicyFund (treasuryPolicy 90000)) = [true,true,true,true] ∧
    Insurers.allPeriods (testedPolicyFund (treasuryPolicy 89999)) = [true,false,false,false] ∧
    Insurers.allPeriods (testedPolicyFund {treasuryPolicy 90000 with kind := .annuity}) =
      [true,false,false,false] := by decide +kernel
end TaxLaw.CorporateEarningsLaw
