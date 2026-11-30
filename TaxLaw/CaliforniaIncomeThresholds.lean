import TaxLaw.BeforeIncomeTaxFiling
import TaxLaw.ReturnDates
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (Principal Agent StateIncome Substitute ExemptTrust CoAgents TrustReport Cutoffs)
open California (Date)
deriving instance Repr, ToJson, FromJson for Principal, Agent, StateIncome, Substitute, ExemptTrust, CoAgents

-- The filing test uses global income, including the spouse or registered
-- partner even if the couple files separately. The dependent test uses
-- this person's income and applicable limited standard deduction alone.
structure HouseholdThreshold where
  taxpayerSubjectToPart10 : Bool
  spouseOrRegisteredPartner : Bool
  headSeniorCredit : Bool
  otherSeniorCredit : Bool
  dependentCredits : Nat
  ownGross : Nat
  ownAGI : Int
  spouseGross : Nat
  spouseAGI : Int
  standardUnder63c5 : Option Nat
  deriving Repr, ToJson, FromJson

def combineReturns (q : HouseholdThreshold) : StateIncome :=
  let both := q.spouseOrRegisteredPartner
  ⟨q.taxpayerSubjectToPart10,both,(if q.headSeniorCredit then 1 else 0) +
    (if both && q.otherSeniorCredit then 1 else 0),q.dependentCredits,
    q.ownGross+(if both then q.spouseGross else 0),
    q.ownAGI+(if both then q.spouseAGI else 0),q.ownGross,q.standardUnder63c5⟩

def indexedDollar (prior : Nat) (percentInHundredths : Int) :=
   (California.nearest (prior*(10000+percentInHundredths)) 10000).toNat

def indexedLimits2025 (married : Bool) (seniors dependents : Nat) : Cutoffs :=
  let bonus := Returns.adjustment seniors dependents
  ⟨indexedDollar (if married then 44550 else 22273) 300 + bonus,
    indexedDollar (if married then 35642 else 17818) 300 + bonus⟩

theorem indexing_agrees (joint : Bool) (s d : Nat) :
    indexedLimits2025 joint s d = Returns.limits joint s d := by cases joint <;> rfl

def duty18501 (x : HouseholdThreshold) :=
   let s := combineReturns x
   s.taxablePart10 && Returns.overState s

def householdReturns (q : HouseholdThreshold) : Plan FilingEffect :=
  let s := combineReturns q
  let cap := indexedLimits2025 s.couple s.seniors s.dependents
  let above := s.allAGI > cap.agi
  let gross := s.allGross > cap.gross
  let hasDependent := s.dependents>0
  let age := s.seniors>0
  ⟨"18501", [
   [clause True False (.dutyToFile (duty18501 q)),
    fileNotice (duty18501 q) false "Report itemized worldwide gross, allowed deductions and credits to FTB."],
   [fileNotice (!s.couple && above) false "Exceeds indexed $8,000 AGI threshold."],
   [fileNotice (s.couple && above) false "Exceeds indexed $16,000 AGI threshold."],
   [fileNotice gross false "Exceeds indexed $10,000 single or $20,000 married/RDP gross threshold."],
   [fileNotice (s.standardIfDependent.any (s.ownGross > ·)) false
       "Dependent's gross exceeds applicable standard deduction."],
   [fileNotice (s.taxablePart10 && s.couple && (above || gross)) false
       "Both spouses report by separate returns or on a permitted joint return."],
   [clause True False (.caThresholds cap)],
   [clause age False (.boundary "Senior credit divided by 2%" (s.seniors*153*50))],
   [clause hasDependent False (.boundary "First two §17054(d) dependent credits"
       (Returns.adjustment s.seniors s.dependents-s.seniors*7650))],
   [fileNotice hasDependent age "Use 3% and 4% divisors in dependent order."],
   [fileNotice (hasDependent && age) false "Use 4% and 5% divisors in dependent order."],
   [fileNotice true false "Index §18501(a)(1)–(3) and (b) for tax years beginning in 1996 and later."],
   [fileNotice true false "DIR must send June-to-June all-items California CPI change to FTB annually by August 1."],
   [fileNotice true false "FTB must compute and apply the adjustment."],
   [fileNotice true false "2025 multiplier is (100% + 3%)/100%."],
   [clause True False (.caThresholds (indexedLimits2025 s.couple 0 0))],
   [fileNotice true false "Apply amended credit increases in (c) to years starting from January 1, 1999."]]⟩

theorem combined_threshold (q : HouseholdThreshold) :
   let v := combineReturns q
   let limit := indexedLimits2025 v.couple v.seniors v.dependents
   duty18501 q ↔ v.taxablePart10 ∧ (v.allGross > limit.gross ∨ v.allAGI > limit.agi ∨
       ∃ t, v.standardIfDependent = some t ∧ t < v.ownGross) := by
  cases e : (combineReturns q).standardIfDependent <;>
     simp [duty18501,Returns.overState,indexing_agrees,or_assoc,e]

def thresholdFamily (second : Nat) : HouseholdThreshold :=
    ⟨true,true,false,false,0,18000,18000,second,second,none⟩

theorem household_at_threshold :
   duty18501 (thresholdFamily 18711)=false ∧ duty18501 (thresholdFamily 18712)=true ∧
   duty18501 {thresholdFamily 18711 with standardUnder63c5:=some 5706}=true :=
   by decide +kernel

-- §18505 has its own amounts. Its text does not borrow the annual
-- indexation in §18501.
structure AgentMeasures where
  unmarried : Bool := false
  married : Bool := false
  estate : Bool := false
  trust : Bool := false
  missing : Bool := false
  gross : Nat := 0
  netOrAGI : Int := 0

def principalMeasures : Principal → AgentMeasures
 | .individual m g n => {unmarried:= !m, married:=m,gross:=g,netOrAGI:=n}
 | .estate g n => {estate:=true,gross:=g,netOrAGI:=n}
 | .trust g n corporate => {trust:= !corporate,gross:=g,netOrAGI:=n}
 | .deathYearOrEarlier missing => {missing}

def agentConditions (s : AgentMeasures) : List Bool :=
  [s.unmarried && s.netOrAGI>8000,s.married && s.netOrAGI>16000,
   (s.unmarried && s.gross>10000)||(s.married && s.gross>20000),
   s.estate && s.netOrAGI>1000,s.trust && s.netOrAGI>100,
   (s.estate || s.trust) && s.gross>10000,s.missing]

theorem all_agent_tests (p : Principal) :
    (agentConditions (principalMeasures p)).any id = Returns.needs p := by
  cases p with
  | individual m g n => cases m <;> simp [principalMeasures,agentConditions,Returns.needs]
  | estate => simp [principalMeasures,agentConditions,Returns.needs,Bool.or_comm]
  | trust g n c => cases c <;> simp [principalMeasures,agentConditions,Returns.needs,Bool.or_comm]
  | deathYearOrEarlier => simp [principalMeasures,agentConditions,Returns.needs]

def fiduciaryRows (a : Agent) : FilingRows :=
  let due := Returns.requiredAgent a
  [clause True False (.dutyToFile due),fileNotice due false
       "Fiduciary states gross income, allowed deductions and credits with written declaration under penalty of perjury."] ::
    (agentConditions (principalMeasures a.actsFor)).map (fun (trigger : Bool) =>
       [clause (trigger ∧ a.taxablePart10) a.partialIndividualReceiver (.filingAgent .fiduciary)])
end TaxLaw.CodeConstructionLaw
