import TaxLaw.EmploymentPercentage
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives

def basePool (fiscalStart : Nat) : Nat :=
   if fiscalStart=2013 then 30000000
   else if fiscalStart=2014 then 150000000
   else if fiscalStart≤2017 then 200000000
   else if fiscalStart=2021 then 290000000
   else 180000000

structure CompetesYear where
  fiscalStart : Nat
  precedingUnallocated : Nat
  recaptured : Nat
  trimFor750MillionEstimate : Nat
  estimated23636AB : Nat
  lastDeficit : Nat
  jointDiscretionaryIncrease : Nat
  daysAfterNotices : Nat
  approvedShorterPeriod : Option Nat
  deriving Repr,ToJson,FromJson

def competesRecord (x : CompetesYear) :=
   x.fiscalStart≥2013 && x.fiscalStart≤2032 && x.jointDiscretionaryIncrease≤25000000 &&
   (x.fiscalStart≥2015 || (x.estimated23636AB==0 && x.lastDeficit==0)) &&
   x.lastDeficit+x.trimFor750MillionEstimate≤basePool x.fiscalStart+x.precedingUnallocated+x.recaptured

def beforeContractReduction (x : CompetesYear) :=
  basePool x.fiscalStart+x.precedingUnallocated+x.recaptured-x.lastDeficit-x.trimFor750MillionEstimate

structure Competition where
  combinedPool : Nat
  nextDeficit : Nat
  maximumOneTaxpayer : Nat
  smallBusinessQuarterReserved : Bool
  noticePeriodOver : Bool
  deriving Repr,ToJson,DecidableEq

def competesBudget (x : CompetesYear) : Option Competition :=
  if competesRecord x then
    let a := beforeContractReduction x
    let annual := a-x.estimated23636AB+x.jointDiscretionaryIncrease
    some ⟨annual,x.estimated23636AB-a,annual/5,x.fiscalStart≤2017,
          min 30 (x.approvedShorterPeriod.getD 30)≤x.daysAfterNotices⟩
  else none

theorem protected_other_credit (x : CompetesYear) (v : Competition) :
    competesBudget x=some v ↔ competesRecord x ∧
     v.combinedPool+x.estimated23636AB=beforeContractReduction x+x.jointDiscretionaryIncrease+v.nextDeficit ∧
     v.combinedPool≥x.jointDiscretionaryIncrease ∧
     (v.combinedPool=x.jointDiscretionaryIncrease ∨ v.nextDeficit=0) ∧
     5*v.maximumOneTaxpayer≤v.combinedPool ∧ v.combinedPool<5*(v.maximumOneTaxpayer+1) ∧
     (v.smallBusinessQuarterReserved ↔ x.fiscalStart≤2017) ∧
     (v.noticePeriodOver ↔ 30≤x.daysAfterNotices ∨ x.approvedShorterPeriod.getD 30≤x.daysAfterNotices) := by
   cases v with
   | mk p d c q w =>
     by_cases h : competesRecord x
     · simp only [competesBudget,h,ite_true,true_and,Option.some.injEq,Competition.mk.injEq]
       rw [Bool.eq_iff_iff (b:=q),Bool.eq_iff_iff (b:=w)]
       have earliest (i j : Nat) : min 30 i≤j ↔ 30≤j ∨ i≤j := by omega
       simp only [decide_eq_true_eq,earliest]
       constructor
       · rintro ⟨hp,hd,hc,hq,hw⟩
         refine ⟨?_,?_,?_,?_,?_,hq.symm,hw.symm⟩ <;> omega
       · rintro ⟨hp,hd,ex,lo,hi,hq,hw⟩
         refine ⟨?_,?_,?_,hq.symm,hw.symm⟩ <;> omega
     · simp [competesBudget,h]

structure Committee where
  treasurerOrDelegate : Bool
  financeOrDelegate : Bool
  goBizOrDelegateChairs : Bool
  speakerAndRulesAppointees : Bool
  appointedLegislator : Bool
  noticedPublicMeetingAndResolution : Bool
  signedAgreementReceived : Bool
  goBizRecaptureRecommendationUnderSignedTerms : Bool
  memberRequestedNecessaryInformation : Bool
  applicantConsidersProtected : Bool
  deriving Repr,ToJson,FromJson

def constituted (x : Committee) :=
  x.treasurerOrDelegate && x.financeOrDelegate && x.goBizOrDelegateChairs &&
  x.speakerAndRulesAppointees && !x.appointedLegislator

def committeeAction (x : Committee) :=
  let hearing := constituted x && x.noticedPublicMeetingAndResolution
  (hearing && x.signedAgreementReceived, hearing && x.goBizRecaptureRecommendationUnderSignedTerms,
    x.memberRequestedNecessaryInformation && !x.applicantConsidersProtected)

theorem received_before_resolution (x : Committee) (v : Bool × Bool × Bool) :
    some (committeeAction x)=some v ↔
     let publicDecision := x.treasurerOrDelegate ∧ x.financeOrDelegate ∧ x.goBizOrDelegateChairs ∧
       x.speakerAndRulesAppointees ∧ ¬x.appointedLegislator ∧ x.noticedPublicMeetingAndResolution
     (v.1 ↔ publicDecision ∧ x.signedAgreementReceived) ∧
     (v.2.1 ↔ publicDecision ∧ x.goBizRecaptureRecommendationUnderSignedTerms) ∧
     (v.2.2 ↔ x.memberRequestedNecessaryInformation ∧ ¬x.applicantConsidersProtected) := by
   obtain ⟨a,b,c⟩ := v
   simp only [committeeAction,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c)]
   simp [constituted,and_assoc,iff_comm]

def competesExample (cut : Nat) : CompetesYear :=
   ⟨2025,1200000,800000,cut,28000000,0,0,19,some 15⟩
def meeting (closed : Bool) : Committee :=
  ⟨true,true,true,true,false,true,true,true,true,closed⟩
end TaxLaw.StateCreditLaw
