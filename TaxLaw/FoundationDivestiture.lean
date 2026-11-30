import TaxLaw.BusinessExcessYears

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def independentRows (x : BusinessInterests) (r : Option HoldingLimit) : TradeRows :=
  let s := x.independent
  let f := x.holder
  let pf := f==.privateFund && r.isSome
  let accepted := traceIf (r.any (·.allRetainedIndependently)) "Independent charitable operator"
  let board := ratioIf pf s.independentDirectors s.directors
  let amount := fun n : Nat => valueIf pf n
  let outside := fun b => traceIf b "Independent business exception unavailable"
  [[accepted],[traceIf (pf && s.noPurchases && s.allVotesAllYear) "Entire interest retained"],
   [countIf (pf && s.allVotesAllYear) x.ownedVotes],[traceIf (pf && s.noPurchases) "Acquired other than purchase"],
   [amount s.returnedWithin120Days],[amount s.net],[amount s.connectedChapterOneDeductions],
   [amount s.chapterOneTax],[amount s.reasonableReserve],[accepted],
   [traceIf (pf && s.noInsiderWork) "No donor or family staffing"],[board],[board],[board],
   [traceIf (pf && s.noInsiderLoans) "No donor or family loans"],
   [outside (!pf)],[outside (f.supporting || f==.daf)],
   [outside (f==.trustCharitable)],[outside (f==.trustSplitOther || f==.trustSplitLimited)]]

def divestitureRows (s : BusinessYear) : TradeRows :=
  let x := s.peak
  let f := x.holder
  let h := businessExcessTax s
  let r := h.map (·.peak)
  let z := h.map (·.assessed)
  let valid := h.isSome
  let contact := x.contacts[s.inspectParty]?.getD {agent := {},votes := 0}
  let limit := ratioIf valid ((r.map (·.rightsLimitBP)).getD 0 : Nat) 10000
  let other := countIf valid ((r.map (·.otherVotes)).getD 0)
  let excess := valueIf valid ((r.map (·.excessValue)).getD 0 : Nat)
  let n := countIf valid ((r.map (·.excessVotes)).getD 0)
  let independent := x.unrelatedController && r.any (fun a => a.rightsLimitBP≥3500)
  let corp := x.form==.corporation
  let nonbusiness := x.functionallyRelated || r.any (·.passive)
  [[chargeRow z (·.firstCents)],[excess],[dateIf (h.any (·.yearEndsDuringPeriod)) ⟨2025,12,31⟩],
   [dateIf valid x.atDate],[chargeRow z (·.secondCents)],[excess],[n],
   [countIf (valid && corp) (x.ownedVotes-(r.map (·.excessVotes)).getD 0)],
   [limit],[other],[countIf (r.any (·.nonvotingPermitted)) x.ownedNonvotes],
   [traceIf independent "Third-party control"],[other],[traceIf independent "Effective third-party control established"],
   [limit],[valueIf (r.any (·.deMinimis)) 0],[traceIf (!corp) "Unincorporated enterprise"],
   [traceIf (x.form==.partnership) "Profits and capital interests"],[countIf (x.form==.proprietorship) 0],
   [traceIf (x.form==.other) "Beneficial interests"]] ++ legacyLimitsRows x r ++
  [[other],[countIf valid contact.votes,checkIf valid "Proportional ownership after trust exception"]] ++
    taxablePeriodRows s.clock false ++
  [[valueIf nonbusiness 0],[traceIf x.functionallyRelated "Related business"],[valueIf (r.any (·.passive)) 0],
   [valueIf valid x.passiveIncomeIncludingEligibleGoods],
   [traceIf (x.legacy.isSome && contact.employeeOwnershipPlan) "ESOP exclusion"]] ++
    coveredOwnerRows f contact x.communityUnderStateDirectionSince20051118 x.authorizedSupportingWaiver ++
    independentRows x r

def divestitureTaxRule (k : String) (x : BusinessYear) : Option (Resolution BusinessHoldingTax) := do
  guard (["US:4943"].contains k)
  let r ← businessExcessTax x
  return .onlyWhen true r r

theorem divestitureTax_exact (k : String) (x : BusinessYear) (r : BusinessHoldingTax) :
    resolve (divestitureTaxRule k) x = some r ↔ permits (divestitureTaxRule k) x r :=
  prescribed_effect _ _ _

inductive ControlQuestion where
  | holdings (facts : BusinessYear)
  deriving Repr, ToJson, FromJson

def restrictedStakePlan : ControlQuestion → Plan TradeEffect
  | .holdings x => ⟨"US:4943",divestitureRows x⟩

abbrev restrictedStakeRule := readPlan restrictedStakePlan
theorem restrictedStake_cases (k : String) (x : ControlQuestion) (v : Judgments TradeEffect) :
    resolve (restrictedStakeRule k) x = some v ↔ permits (restrictedStakeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
