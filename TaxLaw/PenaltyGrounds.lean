import TaxLaw.ServiceExpiry
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
structure Finding where
 deficient : Bool
 principal : Nat
 negligentOrDeliberateDisregard : Bool
 fraudOrIntentToEvade : Bool
 falseOrWithheldInfo : Bool
 knowingOrWillful : Bool
 deficiencyBecauseOfThatInfo : Bool
 provenMoreLikelyThanNot : Bool
 deriving Repr,ToJson,FromJson
structure Exposure where
 specialProcedure : Bool
 negligence : Nat
 fraud : Nat
 incorrectInformation : Nat
 deriving Repr,DecidableEq,ToJson
def proved (x : Finding) :=
 x.deficient && x.falseOrWithheldInfo && x.knowingOrWillful &&
 x.deficiencyBecauseOfThatInfo && x.provenMoreLikelyThanNot
def penalty (special : Bool) (x : Finding) : Exposure :=
 ⟨special,
  if x.deficient && x.negligentOrDeliberateDisregard then penaltyTen x.principal else 0,
  if !special && x.deficient && x.fraudOrIntentToEvade then (x.principal+2)/4 else 0,
  if special && proved x then 3*x.principal else 0⟩
theorem distinct_charges (s : Bool) (x : Finding) :
 (penalty s x).fraud = 0 ∨ (penalty s x).incorrectInformation = 0 := by
 cases s <;> simp [penalty]
theorem proof_required (s : Bool) (x : Finding) (h : x.provenMoreLikelyThanNot = false) :
 (penalty s x).incorrectInformation = 0 := by simp [penalty,proved,h]
structure WasteFee where
 generation25205_5orFormer : Bool
 due : Date
 facts : Finding
 deriving Repr,ToJson,FromJson
def separate (f : WasteFee) := f.generation25205_5orFormer && f.due.stamp ≥ 20241130
def aggregate (f : WasteFee) := penalty (separate f) f.facts
def hazardFee (f : WasteFee) : Except String Exposure :=
 if !f.due.valid then .error "Confirm due date and the applicable version." else .ok (aggregate f)
def reported (generation proven : Bool) : WasteFee :=
 ⟨generation,⟨2025,2,28⟩,⟨true,120000,false,true,true,true,true,proven⟩⟩
def estimated (noReturn fraudulent : Bool) (due : Nat) :=
 if noReturn then (penaltyTen due,if fraudulent then (due+2)/4 else 0) else (0,0)
theorem fraud_adds (due : Nat) : (estimated true true due).1 = (estimated true false due).1 := by rfl
def deficiencyInterest (periodEnd : Bool) (date : Date) (charge : Nat)
 (latePaid : Date) (monthlyRatesBP : List Nat) :=
 let beginOn := if periodEnd then monthEndAfter date 1 else date
 (beginOn,latePaid,if latePaid.stamp > beginOn.stamp then Insurers.simpleCents charge false monthlyRatesBP else 0)
def interest_30202 : Article "CA:30202" :=
  ⟨onFacts (fun q : Date × Nat × Date × List Nat =>
    let (basis,excludingPenalties,paid,applicableAPRByMonth) := q
    deficiencyInterest false basis excludingPenalties paid applicableAPRByMonth)⟩
def interest_30223 : Article "CA:30223" :=
  ⟨interest_30202.rule⟩
def interest_38412 : Article "CA:38412" :=
  ⟨onFacts (fun q : Date × Nat × Date × List Nat =>
    let (basis,excludingPenalties,paid,applicableAPRByMonth) := q
    deficiencyInterest true basis excludingPenalties paid applicableAPRByMonth)⟩
def interest_38423 : Article "CA:38423" :=
  ⟨interest_38412.rule⟩
def interest_40072 : Article "CA:40072" :=
  ⟨interest_38412.rule⟩
def interest_41071 : Article "CA:41071" :=
  ⟨interest_30202.rule⟩
def interest_41082 : Article "CA:41082" :=
  ⟨interest_30202.rule⟩
def interest_46253 : Article "CA:46253" :=
  ⟨interest_30202.rule⟩
def interest_8777 : Article "CA:8777" :=
  ⟨interest_38412.rule⟩
def interest_8803 : Article "CA:8803" :=
  ⟨interest_38412.rule⟩
def interest_60314 : Article "CA:60314" :=
  ⟨interest_38412.rule⟩
def interest_7674 : Article "CA:7674" :=
  ⟨interest_38412.rule⟩
def interest_60302 : Article "CA:60302" :=
  ⟨interest_38412.rule⟩
def interest_7661 : Article "CA:7661" :=
  ⟨interest_38412.rule⟩
def add_30204 : Article "CA:30204" :=
  ⟨onFacts (fun x : Finding => (penalty false x).negligence)⟩
def add_30205 : Article "CA:30205" :=
  ⟨onFacts (fun x : Finding => (penalty false x).fraud)⟩
def add_40075 : Article "CA:40075" :=
  ⟨add_30205.rule⟩
def add_7672 : Article "CA:7672" :=
  ⟨add_30204.rule⟩
def add_8779 : Article "CA:8779" :=
  ⟨add_30204.rule⟩
def add_8780 : Article "CA:8780" :=
  ⟨add_30205.rule⟩
def failure_38421 : Article "CA:38421" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (missing,mustPay) := q
    (missing,(estimated missing false mustPay).1))⟩
def failure_40081 : Article "CA:40081" :=
  ⟨failure_38421.rule⟩
def failure_41080 : Article "CA:41080" :=
  ⟨failure_38421.rule⟩
def failure_46251 : Article "CA:46251" :=
  ⟨failure_38421.rule⟩
def failure_8801 : Article "CA:8801" :=
  ⟨failure_38421.rule⟩
def failure_60301 : Article "CA:60301" :=
  ⟨failure_38421.rule⟩
def failure_7660 : Article "CA:7660" :=
  ⟨failure_38421.rule⟩
def failure_30221 : Article "CA:30221" :=
  ⟨failure_38421.rule⟩
def fraudulent_38424 : Article "CA:38424" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (missing,fraudulent,due) := q
    estimated missing fraudulent due)⟩
def fraudulent_40084 : Article "CA:40084" :=
  ⟨fraudulent_38424.rule⟩
def fraudulent_41083 : Article "CA:41083" :=
  ⟨fraudulent_38424.rule⟩
def fraudulent_46254 : Article "CA:46254" :=
  ⟨fraudulent_38424.rule⟩
def fraudulent_60303 : Article "CA:60303" :=
  ⟨fraudulent_38424.rule⟩
def fraudulent_7662 : Article "CA:7662" :=
  ⟨fraudulent_38424.rule⟩
def fraudulent_30224 : Article "CA:30224" :=
  ⟨fraudulent_38424.rule⟩
def fraudulent_8804 : Article "CA:8804" :=
  ⟨fraudulent_38424.rule⟩
def alcohol_32291 : Article "CA:32291" :=
  ⟨onFacts (fun q : Bool × Finding =>
    let (absent,x) := q
    (estimated absent x.fraudOrIntentToEvade x.principal,(penalty false x).negligence))⟩
def served_30206 : Article "CA:30206" :=
  ⟨Merchants.writtenService.rule⟩
def served_60311 : Article "CA:60311" :=
  ⟨served_30206.rule⟩
def served_7671 : Article "CA:7671" :=
  ⟨served_30206.rule⟩
def served_8781 : Article "CA:8781" :=
  ⟨served_30206.rule⟩
def served_38416 : Article "CA:38416" :=
  ⟨served_30206.rule⟩
def served_46202 : Article "CA:46202" :=
  ⟨served_30206.rule⟩
def served_40076 : Article "CA:40076" :=
  ⟨served_30206.rule⟩
def served_41075 : Article "CA:41075" :=
  ⟨served_30206.rule⟩
def prompt_30225 : Article "CA:30225" :=
  ⟨onFacts (fun q : Bool × Merchants.Service =>
    let (prompt,s) := q
    if prompt then served s else none)⟩
def prompt_60304 : Article "CA:60304" :=
  ⟨prompt_30225.rule⟩
def prompt_7663 : Article "CA:7663" :=
  ⟨prompt_30225.rule⟩
def prompt_8805 : Article "CA:8805" :=
  ⟨prompt_30225.rule⟩
def amend_38442 : Article "CA:38442" :=
  ⟨asRule petitionGrounds⟩
def amend_45302 : Article "CA:45302" :=
  ⟨amend_38442.rule⟩
def amend_50115 : Article "CA:50115" :=
  ⟨amend_38442.rule⟩
def amend_7710_5 : Article "CA:7710.5" :=
  ⟨amend_38442.rule⟩
def otherPeriod_41072 : Article "CA:41072" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (over,_,under,penaltyDue,debitInterest) := q
    min over (under + penaltyDue + debitInterest))⟩
def otherPeriod_46252 : Article "CA:46252" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (over,itsInterest,under,penaltyDue,debitInterest) := q
    min (over + itsInterest) (under + penaltyDue + debitInterest))⟩
def otherPeriod_60356 : Article "CA:60356" :=
  ⟨otherPeriod_46252.rule⟩
def otherPeriod_7714 : Article "CA:7714" :=
  ⟨otherPeriod_46252.rule⟩
def otherPeriod_38422 : Article "CA:38422" :=
  ⟨otherPeriod_46252.rule⟩
def determine_32271 : Article "CA:32271" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Finding =>
    let (satisfied,noPayment,authorizedDespiteNoReturn,x) := q
    if !satisfied || noPayment || (authorizedDespiteNoReturn && false) then some (penalty false x) else none)⟩
def determine_46201 : Article "CA:46201" :=
  ⟨determine_32271.rule⟩
def determine_55061 : Article "CA:55061" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Finding =>
    let (satisfied,noPayment,authorizedDespiteNoReturn,x) := q
    if !satisfied || noPayment || (authorizedDespiteNoReturn && true) then some (penalty false x) else none)⟩
def determine_45201 : Article "CA:45201" :=
  ⟨determine_32271.rule⟩
def determine_50113 : Article "CA:50113" :=
  ⟨determine_32271.rule⟩
def recompute_38411 : Article "CA:38411" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (notSatisfied,dataDetermine) := q
    if notSatisfied then some dataDetermine else none)⟩
def recompute_60310 : Article "CA:60310" :=
  ⟨recompute_38411.rule⟩
def recompute_7670 : Article "CA:7670" :=
  ⟨recompute_38411.rule⟩
def recompute_40071 : Article "CA:40071" :=
  ⟨recompute_38411.rule⟩
def recompute_41070 : Article "CA:41070" :=
  ⟨recompute_38411.rule⟩
def recompute_30201 : Article "CA:30201" :=
  ⟨recompute_38411.rule⟩
def recompute_8776 : Article "CA:8776" :=
  ⟨recompute_38411.rule⟩
def scope_43201_01 : Article "CA:43201.01" :=
  ⟨direct (fun f : WasteFee => separate f) aggregate⟩
def scope_43201 : Article "CA:43201" :=
  ⟨direct (fun f : WasteFee => !separate f) aggregate⟩
end TaxLaw.ExciseAssessment
