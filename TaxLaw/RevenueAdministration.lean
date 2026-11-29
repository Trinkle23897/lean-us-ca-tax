import TaxLaw.RevenueLanguage
namespace TaxLaw.Construction
open SourceReading Procedure Merchants Lean
structure LocalCash where
  paidState : Nat
  identifiableAsDirectLocal : Nat
  governingResolutionAcceptingTimeliness : Bool
  resolutionAcceptingClaimsAsDirect : Bool
  timelyWhenReceivedByState : Bool
  stateElectsToForward : Bool
  deriving Repr,ToJson,FromJson
def maySend (x : LocalCash) := x.identifiableAsDirectLocal>0 && x.identifiableAsDirectLocal≤x.paidState &&
 x.governingResolutionAcceptingTimeliness && x.resolutionAcceptingClaimsAsDirect
def remitted (x : LocalCash) := if maySend x && x.stateElectsToForward then x.identifiableAsDirectLocal else 0
theorem local_conservation (x : LocalCash) :
 x.paidState - remitted x + remitted x = x.paidState := by
 unfold remitted maySend; split <;> grind
structure ForwardResult where
  priorResolutionAllowsForwarding : Bool
  stateSends : Nat
  retainedByState : Nat
  mustNotify : Bool
  recognizesTimelyReceiptInThisProcedure : Bool
  deriving Repr,ToJson,DecidableEq
def forward (x : LocalCash) : ForwardResult :=
  let a := remitted x
  ⟨maySend x,a,x.paidState-a,a>0,a>0 && x.timelyWhenReceivedByState⟩
def cash (x : LocalCash) : Except String ForwardResult :=
 if x.identifiableAsDirectLocal>x.paidState then .error "Identify the amount intended for a California local tax."
 else .ok (forward x)
def mistake (claims elects : Bool) : LocalCash := ⟨5200,900,true,claims,true,elects⟩
def interestRelief (d : Date) (covered1978RollOrOtherReadjustedAmount : Bool) (charges : Nat) :=
  if covered1978RollOrOtherReadjustedAmount && d.stamp≤19811231 then charges else 0
theorem late_cancellation (d : Date) (b : Bool) (i : Nat) (y : d.year=2025) :
 interestRelief d b i=0 := by
 unfold interestRelief
 simp [California.Date.stamp,y]; omega
def irregularity : Article "CA:24" :=
  ⟨binds "Informality or lateness alone does not make a revenue-raising act illegal."⟩
def mail : Article "CA:25" :=
  ⟨direct (fun expressContrary : Bool => !expressContrary)
    (fun _ => "Required notice may be given by CCP mail procedure.")⟩
def sever : Article "CA:26" :=
  ⟨binds "Invalid provision or application leaves unaffected remainder and other applications intact."⟩
def originalSession : Article "CA:27" :=
  ⟨direct (fun originalCodeOr53rdSessionAmendment : Bool => originalCodeOr53rdSessionAmendment)
    (fun _ => (⟨1941,2,1⟩ : Date))⟩
def venue : Article "CA:29" :=
  ⟨direct (fun p : Bool × Bool => p.1 && !p.2)
    (fun (_authorizedRevenueAction,_otherVenueLaw) => "Official may choose county to commence and prosecute.")⟩
def reciprocal : Article "CA:30" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2)
    (fun (_lawfullyImposedStateOrLocalTax,_comity) => "California courts shall recognize and enforce.")⟩
def outsideSuit : Article "CA:31" :=
  ⟨direct (fun q : Nat × Nat × Bool × Bool × Bool => !(q.1==2 && [8,9].contains q.2.1))
    (fun (_division,_part,caAuthorizedOfficialsOutwardForLegallyDueTax,otherOfficialFromReciprocatingState,greatSealCertificate) =>
     (caAuthorizedOfficialsOutwardForLegallyDueTax,otherOfficialFromReciprocatingState,
        "Conclusive evidence if certified by Secretary of State",greatSealCertificate))⟩
def medical : Article "CA:33" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
   (fun (_coveredHumanBloodOrDerivative,_humanBodyPartBankedForMedicine) => "Exempt for all tax purposes.")⟩
def mistakenRemittance : Article "CA:34" :=
  ⟨onFacts forward⟩
def population : Article "CA:35" :=
  ⟨direct (fun q : Date × Date × Bool × Nat × Nat =>
      q.1.stamp≥19850101 && q.1.stamp<q.2.1.stamp && q.2.2.1 && q.2.2.2.2>0)
    (fun (asOf,_certified1990,_specifiedCityWith38925,annualCaliforniaGrowthFactorNumerator,denominator) =>
      if asOf.year==1985 then (38925,1) else (38925*annualCaliforniaGrowthFactorNumerator,denominator))⟩
def newspaper : Article "CA:36.5" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat × Bool × Bool => q.1)
   (fun (_taxCollectorMustPublishRegularPaper,postedOwnSite,requiredPeriod,onlinePeriod,pdfOrNewspaperLink,publishedGeneralCirculation) =>
     publishedGeneralCirculation && postedOwnSite && pdfOrNewspaperLink && onlinePeriod≥requiredPeriod)⟩
def readjustment : Article "CA:37" :=
  ⟨onFacts (fun q : Date × Bool × Nat × Nat × Nat =>
   let (d,covered,interestAndPenalties,eligibleUnsecured1978RateBps,voterDebtBps) := q
   (interestRelief d covered interestAndPenalties, eligibleUnsecured1978RateBps-voterDebtBps-400))⟩
end TaxLaw.Construction
