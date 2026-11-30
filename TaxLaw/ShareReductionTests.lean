import TaxLaw.RedemptionAgreements

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive Holder302 where
  | individual | corporation | partnershipEstateTrust (noncorporate whole : Nat)
  deriving Repr, DecidableEq, FromJson, ToJson
def noncompanyShare : Holder302 → Nat × Nat
  | .individual => (1,1)
  | .corporation => (0,1)
  | .partnershipEstateTrust n d => (n,d)
structure ShareExit where
  on : Date
  holder : Holder302
  before : ShareRegister
  after : ShareRegister
  propertyRedemptionAndShareClassesVerified : Bool
  essentiallyDifferentAtShareholder : Option Bool := none
  coordinatedPlanFailsOverall : Bool := false
  waiver : Option NoticeHistory := none
  contraction : Option PartialWindUp := none
  publicRICWithoutRegulatoryException : Bool := false
  onDemand : Bool := false
  onlyDemandShares : Bool := false
  deriving Repr, FromJson, ToJson
def ownership302 (related : Bool) := if related then ShareUse.exchange304 else .ordinary
def control302 (related : Bool) (e : ShareExit) : Payout.Control :=
  let mode := ownership302 related
  ⟨asStockHolding e.before mode .vote,asStockHolding e.after mode .vote,
    asStockHolding e.before mode .common,asStockHolding e.after mode .common,e.coordinatedPlanFailsOverall⟩
def statement302 (state : Bool) (e : ShareExit) : Payout.Waiver :=
  let corp := e.holder == .corporation
  (e.waiver.map (conditions302 (state && corp) e.on)).getD ⟨false,false,false,false,false,false⟩
def redemptiveStatus (related state nonCorporate : Bool) (e : ShareExit) : Payout.Redemption :=
  let skipFamily := if related then ShareUse.termination304 else .termination302
  ⟨e.essentiallyDifferentAtShareholder.getD false,control302 related e,
   decide (equityRatio e.after skipFamily .allValue = 0),
   decide (equityRatio e.after (ownership302 related) .allValue > 0),
   statement302 state e,nonCorporate,e.contraction.any (contractionInTime e.on),
   e.contraction.any (·.corporateDividendDissimilarityIndependentlyProved),
   e.contraction.any (qualifiedWindUp e.on),
   e.publicRICWithoutRegulatoryException && e.onDemand && e.onlyDemandShares⟩
def establishedExchange (e : ShareExit) (r : Payout.Redemption) :=
  r.demandRedemptionOpenPublicRIC || e.essentiallyDifferentAtShareholder.isSome ||
    (Payout.exchange r && !Payout.relyOnWaiver r)
def testableOwnership (r : ShareRegister) :=
  validShareRegister r && totalWeight r .vote > 0 && totalWeight r .common > 0
def testableExit (e : ShareExit) :=
  let h := noncompanyShare e.holder
  e.on.valid2025 && e.propertyRedemptionAndShareClassesVerified && h.1 ≤ h.2 && h.2 > 0 &&
    testableOwnership e.before && testableOwnership e.after &&
    equityRatio e.before .direct .allValue > 0 &&
    e.contraction.all (validWindUp e.on) && e.waiver.all (history302Valid (e.holder != .individual) e.on)
def countHolders (h : Nat × Nat) (individual company : Bool) :=
  (if individual then h.1 else 0) + (if company then h.2-h.1 else 0)
theorem each_holder_at_most_once (h : Nat × Nat) (valid : h.1 ≤ h.2) (i c : Bool) :
    countHolders h i c + countHolders h (!i) (!c) = h.2 := by
  cases i <;> cases c <;> simp [countHolders] <;> omega

structure Classification302 where
  exchanged : Nat
  total : Nat
  substantiallyDisproportionate : Bool
  waiverReliedUpon : Nat
  reopened : Nat
  noticesExtendThrough : List (Option Date)
  deriving DecidableEq, Repr, ToJson
def classifyExit (related state : Bool) (e : ShareExit) : Option Classification302 := do
  guard (testableExit e)
  let h := noncompanyShare e.holder
  let person := redemptiveStatus related state true e
  let corp := redemptiveStatus related state false e
  guard ((h.1 == 0 || establishedExchange e person) &&
    (h.1 == h.2 || establishedExchange e corp))
  let use := fun pred => countHolders h (pred person) (pred corp)
  -- A demand redemption qualifying under (b)(5) stands on its
  -- own even after a later acquisition. There is no resulting
  -- deficiency. The express (b)(6) list itself is (1), (2) and (4).
  let needed := if person.demandRedemptionOpenPublicRIC then 0 else use Payout.relyOnWaiver
  let revisited := if needed == 0 then 0 else use Payout.reopened
  let later := (e.waiver.map (regainedInterests e.on)).getD []
  let through := if revisited > 0 then later.map (oneYearFromNotice state) else []
  return ⟨use Payout.exchange,h.2,Payout.disproportionate person.control,
    needed,revisited,through⟩

def familyExit (statement reenters : Bool) : ShareExit :=
  let outside := commonBlock 2 70 70 [[.via (.byRelative .parent)]]
  let later : Acquisition302 :=
    ⟨⟨2026,3,4⟩,.managementOrEmployment,some ⟨2026,3,12⟩,some ⟨2026,3,16⟩⟩
  let party : AgreementParty :=
    {statementWithFirstReturnAndRecords := statement,reentries := if reenters then [later] else []}
  {on := familyExitDate,holder := .individual,
   before := ⟨[commonBlock 1 30 30 [[]],outside],true,true⟩,after := ⟨[outside],true,true⟩,
   propertyRedemptionAndShareClassesVerified := true,essentiallyDifferentAtShareholder := some false,
   waiver := some ⟨⟨2026,4,5⟩,party,[],true⟩}
def noncorporateWindUp (p : Nat) : ShareExit :=
  let contract : PartialWindUp :=
    ⟨⟨2024,4,15⟩,⟨2024,1,1⟩,false,some ⟨⟨2015,1,1⟩,none⟩,some ⟨⟨2017,5,1⟩,none⟩,true⟩
  let before := simpleOwners 4000 4000
  {on := familyExitDate,holder := .partnershipEstateTrust p 10,before,
   after := ⟨[commonBlock 1 2000 2000 [[]],commonBlock 2 3000 3000 []],true,true⟩,
   propertyRedemptionAndShareClassesVerified := true,essentiallyDifferentAtShareholder := some false,
   contraction := some contract}
def controlMargin (vote common : Nat) : ShareExit :=
  {on := familyExitDate,holder := .individual,before := simpleOwners 5000 5000,
   after := simpleOwners vote common,propertyRedemptionAndShareClassesVerified := true,
   essentiallyDifferentAtShareholder := some false}
theorem termination_reopened_on_employment :
    classifyExit false false (familyExit true false) = some ⟨1,1,false,1,0,[]⟩ ∧
    classifyExit false false (familyExit true true) = some ⟨0,1,false,1,1,[some ⟨2027,3,12⟩]⟩ ∧
    classifyExit false true (familyExit true true) = some ⟨0,1,false,1,1,[some ⟨2027,3,16⟩]⟩ :=
  by decide +kernel
theorem only_noncompany_members_get_partial_liquidation :
    classifyExit false false (noncorporateWindUp 7) = some ⟨7,10,false,0,0,[]⟩ ∧
    classifyExit false false (noncorporateWindUp 11) = none := by decide +kernel
theorem eighty_percent_applies_twice :
    (classifyExit false false (controlMargin 3999 4000)).map (·.exchanged) = some 0 ∧
    (classifyExit false false (controlMargin 4000 3999)).map (·.exchanged) = some 0 ∧
    (classifyExit false false (controlMargin 3999 3999)).map (·.exchanged) = some 1 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
