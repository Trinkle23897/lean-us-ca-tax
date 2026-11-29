import TaxLaw.ExemptSupply
import TaxLaw.FuelPenalty
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
structure NoticeFacts where
 terminalAtItsRack : Bool
 sellerOutsideBulk : Bool
 retailPumpToUser : Bool
 pumpPosted : Bool
 prescribedWording : Bool
 onAccompanyingPapers : Bool
 timelyProvided : Bool
 deriving Repr, FromJson, ToJson
def paperDuty (x : NoticeFacts) :=
 x.terminalAtItsRack || (x.sellerOutsideBulk && !(x.retailPumpToUser && x.pumpPosted))
def papers (x : NoticeFacts) :=
 x.prescribedWording && x.onAccompanyingPapers && x.timelyProvided
def missingNotice (x : NoticeFacts) :=
 (paperDuty x && !papers x) || (x.retailPumpToUser && !x.pumpPosted)
inductive FuelAct where
 | saleOrHold (knowsOrShouldKnowUseNotExemptUS knowsOrShouldKnowTaxableCA : Bool)
 | useOrHold (knowsOrShouldKnowDyed notExemptUS notExemptCA : Bool)
 | alterationOrAttempt (under4082 willful knowing : Bool)
 | knowingSaleOrHoldAfterAlteration (knowsOrShouldKnowNotExemptUS knowsOrShouldKnowTaxableCA : Bool)
 | notice (x : NoticeFacts)
 deriving Repr, FromJson, ToJson
def federalViolation : FuelAct → Bool
 | .saleOrHold bad _ => bad
 | .useOrHold knows bad _ => knows && bad
 | .alterationOrAttempt prescribed willful _ => prescribed && willful
 | .knowingSaleOrHoldAfterAlteration bad _ => bad
 | .notice _ => false
def stateViolation : FuelAct → Bool
 | .saleOrHold _ bad => bad
 | .useOrHold knows _ bad => knows && bad
 | .alterationOrAttempt _ _ knowing => knowing
 | .knowingSaleOrHoldAfterAlteration _ bad => bad
 | .notice n => missingNotice n
structure Marked where
 dyedDiesel : Bool
 dyedKerosene : Bool
 act : FuelAct
 gallons : Nat
 earlierUSIncludingRelated : Nat
 earlierCAIncludingRelated : Nat
 participatingOfficerEmployeeAgentOfPenalizedEntity : Bool
 participationWillful : Bool
 deriving Repr, FromJson, ToJson
structure ActResult where
 us : Nat
 ca : Nat
 jointlyUS : Bool
 jointlyCA : Bool
 presumesKnowledgeCA : Bool
 deriving Repr, DecidableEq, ToJson
def perAct (x : Marked) : ActResult :=
 let u := (x.dyedDiesel || x.dyedKerosene) && federalViolation x.act
 let c := x.dyedDiesel && stateViolation x.act
 let jointly := x.participatingOfficerEmployeeAgentOfPenalizedEntity
 let presumed := match x.act with
   | .notice _ => c
   | _ => false
 ⟨if u then Preparers.fuelDollars false x.earlierUSIncludingRelated x.gallons else 0,
  if c then Preparers.fuelDollars false x.earlierCAIncludingRelated x.gallons else 0,
  u && jointly && x.participationWillful,c && jointly,presumed⟩
def barUSAdministrativeReview (foundAfterAnalysis : Bool) (timesPenalizedAfterEnactment : Nat)
 (claimsFraudOrMistakeInAnalysis claimsMathError : Bool) :=
 foundAfterAnalysis && decide (timesPenalizedAfterEnactment ≥ 2) &&
 !(claimsFraudOrMistakeInAnalysis || claimsMathError)
def employee (willful : Bool) : Marked :=
 ⟨true,false,.useOrHold true true true,100,0,1,true,willful⟩
def unposted : Marked :=
 ⟨true,false,.notice ⟨false,true,true,false,true,true,true⟩,160,0,0,true,false⟩
theorem participation_distinction (x : Marked) (hd : x.dyedDiesel)
 (hs : stateViolation x.act) (hj : x.participatingOfficerEmployeeAgentOfPenalizedEntity)
 (hw : x.participationWillful = false) :
 (perAct x).jointlyCA = true ∧ (perAct x).jointlyUS = false := by simp [perAct,hd,hs,hj,hw]
theorem pump_papers_alone_insufficient (n : NoticeFacts)
 (p : n.retailPumpToUser) (h : n.pumpPosted = false) : missingNotice n := by
 simp [missingNotice,p,h]
theorem analysis_exception (n : Nat) (a b : Bool) :
 barUSAdministrativeReview a n true b = false ∧ barUSAdministrativeReview a n b true = false := by
 simp [barUSAdministrativeReview]
def dyeStandards_60101 : Article "CA:60101" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (meetsEPA,meetsIRS,meetsMarking,highwayTank,lawfulFederalUse,registeredPermittedCategory) := q
    (meetsEPA && meetsIRS,meetsMarking,highwayTank && !(lawfulFederalUse && registeredPermittedCategory)))⟩
def noticeDuties_60102 : Article "CA:60102" :=
  ⟨onFacts (fun n : NoticeFacts => (paperDuty n,n.retailPumpToUser))⟩
def documentaryNotice_60103 : Article "CA:60103" :=
  ⟨direct paperDuty papers⟩
def penaltyForAct_60105 : Article "CA:60105" :=
  ⟨direct (fun x : Marked => x.dyedDiesel && stateViolation x.act) perAct⟩
end TaxLaw.FuelSale
