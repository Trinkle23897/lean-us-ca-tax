import TaxLaw.CheckCorporateCeilingAmounts

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CreditCeiling
open ConstructionLaw (CapClass)

structure Claims where
  yearBegan : Nat
  reportingUnit : Reporting
  taxBeforeCreditsByMemberCents : List Nat
  corporateTaxableIncomeCents : Int
  personalBusinessItems : List LossThreshold.BusinessItem
  orderedCredits : List Credit
  deriving Repr, ToJson, FromJson

def Claims.memberCount (q : Claims) := q.taxBeforeCreditsByMemberCents.length
def Claims.taxBeforeCreditsCents (q : Claims) := q.taxBeforeCreditsByMemberCents.sum

def reachesIncomeThreshold (p : Period) (co : Bool) (q : Claims) :=
  p != Period.half ||
    (if co then q.corporateTaxableIncomeCents else (q.personalBusinessItems.map LossThreshold.includedIncome).sum)
     ≥ 50000000

def preTaxLimit (q : Claims) (p : Period) :=
  if p != .half then 500000000 else q.taxBeforeCreditsCents / 2

def Ceiling (x : Claims) (p : Period) (cap : Nat) :=
  (p ≠ .half ∧ cap = 500000000) ∨
  (p = .half ∧ 2*cap ≤ x.taxBeforeCreditsCents ∧ x.taxBeforeCreditsCents < 2*(cap+1))

theorem old_and_new_ceiling (x : Claims) (p : Period) (cap : Nat) :
    preTaxLimit x p = cap ↔ Ceiling x p cap := by
  unfold Ceiling preTaxLimit
  grind

def priority : CapClass → Nat
  | .beforeBusiness => 0
  | .chargeable => 1
  | .afterBusiness => 2
  | .outside => 3

def respects (p : Period) (co : Bool) (a b : Credit) :=
  let first := treatment p co a
  let next := treatment p co b
  a.ownerIndex != b.ownerIndex || first == .outside || next == .outside || priority first ≤ priority next

def inOrder (p : Period) (co : Bool) (credits : List Credit) : Bool :=
  decide (credits.Pairwise (fun a b => respects p co a b = true))

def ownerAmount (p : Period) (co : Bool) (credits : List Credit) (owner : Nat) :=
  ((credits.filter fun c => c.ownerIndex == owner && treatment p co c == .chargeable &&
    c.use != Use.program4Annual).map available).sum

def limitsByOwner (p : Period) (co : Bool) (q : Claims) :=
  q.taxBeforeCreditsByMemberCents.zipIdx.all fun (tax,index) =>
    decide (ownerAmount p co q.orderedCredits index ≤ tax)

def roster (p : Period) (co : Bool) (q : Claims) :=
  q.memberCount > 0 && (q.memberCount == 1 || q.reportingUnit != .alone) &&
    q.orderedCredits.all (fun c => c.ownerIndex < q.memberCount && statute p co q.yearBegan c) &&
    limitsByOwner p co q && inOrder p co q.orderedCredits

def Roster (p : Period) (co : Bool) (q : Claims) :=
  q.memberCount ≠ 0 ∧
  (q.memberCount > 1 → q.reportingUnit ∈ [Reporting.required25101,.required25110,.authorized25101_15]) ∧
  (∀ c ∈ q.orderedCredits, c.ownerIndex < q.memberCount ∧ statute p co q.yearBegan c) ∧
  (∀ pair ∈ q.taxBeforeCreditsByMemberCents.zipIdx, ownerAmount p co q.orderedCredits pair.2 ≤ pair.1) ∧
  q.orderedCredits.Pairwise (fun a b => respects p co a b = true)

theorem proper_roster (p : Period) (co : Bool) (q : Claims) :
    roster p co q ↔ Roster p co q := by
  cases h : q.reportingUnit <;>
    simp [roster,limitsByOwner,inOrder,Roster,List.all_eq_true,h,and_assoc] <;> grind

/-- A roster shares one ceiling only under the later dollar caps. -/
def members (p : Period) (co : Bool) (q : Claims) :=
  roster p co q && (p != .half || q.memberCount == 1)

def RelatedAccounts (p : Period) (co : Bool) (q : Claims) :=
  Roster p co q ∧ (p = .half → q.memberCount = 1)

theorem proper_unit (p : Period) (co : Bool) (q : Claims) :
    members p co q ↔ RelatedAccounts p co q := by
  simp [members,RelatedAccounts,proper_roster]
  grind

structure Report where
  period : Period
  ceilingCents : Nat
  portions : List Effect
  ordinaryBlockedCents : Nat
  deferredFilmRefundCents : Nat
  deriving Repr, DecidableEq, ToJson

def breakdown (p : Period) (co : Bool) (x : Claims) : Report :=
  let cap := preTaxLimit x p
  let portions := applyAll p co cap x.orderedCredits
  ⟨p,cap,portions,(portions.map Effect.ordinaryCarryOr3870Cents).sum,
    (portions.map Effect.filmRefundDeferredTo2027Cents).sum⟩

def Accounting (p : Period) (co : Bool) (x : Claims) (r : Report) :=
  r.period = p ∧ Ceiling x p r.ceilingCents ∧
  AllMembers p co r.ceilingCents x.orderedCredits r.portions ∧
  r.ordinaryBlockedCents = (r.portions.map Effect.ordinaryCarryOr3870Cents).sum ∧
  r.deferredFilmRefundCents = (r.portions.map Effect.filmRefundDeferredTo2027Cents).sum

theorem at_each_turn (p : Period) (co : Bool) (x : Claims) (v : Report) :
    breakdown p co x = v ↔ Accounting p co x v := by
  cases v
  simp [breakdown,Accounting,←old_and_new_ceiling,←group_reduction]
  grind

def gap := "核实成员和条款版本、合法抵免途径及其他抵免与营业抵免的先后次序"

def limit (p : Period) (co : Bool) (x : Claims) : Outcome Report :=
  if !forYear p x.yearBegan || !reachesIncomeThreshold p co x then .outside
  else requireFacts (members p co x) gap (.ordinary (breakdown p co x))

def Limited (p : Period) (co : Bool) (x : Claims) (y : Outcome Report) :=
  let applies := RelevantHistory p x.yearBegan ∧ (p = .half →
    50000000 ≤ (if co then x.corporateTaxableIncomeCents else (x.personalBusinessItems.map LossThreshold.includedIncome).sum))
  (¬ applies ∧ y = .outside) ∨
  (applies ∧ Supported (RelatedAccounts p co x) gap
    (∃ r, y = .ordinary r ∧ Accounting p co x r) y)

theorem annual_and_carried (p : Period) (co : Bool) (x : Claims) (y : Outcome Report) :
    limit p co x = y ↔ Limited p co x y := by
  simp [limit,Limited,reachesIncomeThreshold,←in_window,Supported,requireFacts,←proper_unit,←at_each_turn]
  grind

def personalResearch := { regularResearch with
  sectionNumber := 17052, decimalPart := some "12", entitlement := .partnership 640000000 }

def oneCredit (co : Bool) (year : Nat) : Claims :=
  ⟨year,.alone,[600000000],50000000,[⟨.directTrade,50000000⟩],
    [if co then regularResearch else personalResearch]⟩

def combinedExample (co : Bool) (year : Nat) : Claims :=
  let test := if co then regularResearch else personalResearch
  let a := {test with entitlement := .earnedOrCarried 350000000}
  let b := {test with ownerIndex := 1, entitlement := .receivedByAssignment 240000000}
  ⟨year,.required25101,[400000000,240000000],1000000000,[],[a,b]⟩

structure CompanySubject where
  taxableIncomeCents : Int
  taxBeforeCreditsCents : Nat
  deriving Repr, ToJson, FromJson

structure HistoricalClaims where
  yearBegan : Nat
  reportingUnit : Reporting
  taxpayers : List CompanySubject
  orderedCredits : List Credit
  deriving Repr, ToJson, FromJson

/-- Assignment can predate 2010, but under §23663 the assignee
    cannot offset its 2008 or 2009 tax with that credit. -/
def before2010 (c : Credit) :=
  match c.entitlement with
  | .receivedByAssignment _ => {c with creditCapacityIgnoringThisLimitCents := 0}
  | _ => c

def companyRoster (x : HistoricalClaims) : Claims :=
  ⟨x.yearBegan,x.reportingUnit,x.taxpayers.map (·.taxBeforeCreditsCents),0,[],
    x.orderedCredits.map before2010⟩

def ownerRecord (x : HistoricalClaims) (t : CompanySubject × Nat) : Claims :=
  ⟨x.yearBegan,.alone,[t.1.taxBeforeCreditsCents],t.1.taxableIncomeCents,[],
    (companyRoster x).orderedCredits.filter (·.ownerIndex == t.2)⟩

/-- A null slot in a mixed return is the corporation below the threshold. -/
def memberCeiling (x : HistoricalClaims) (t : CompanySubject × Nat) : Option Report :=
  if t.1.taxableIncomeCents < 50000000 then none
  else some (breakdown .half true (ownerRecord x t))

def SeparateAccount (x : HistoricalClaims) (t : CompanySubject × Nat) : Option Report → Prop
  | none => t.1.taxableIncomeCents < 50000000
  | some r => 50000000 ≤ t.1.taxableIncomeCents ∧ Accounting .half true (ownerRecord x t) r

theorem one_taxpayer_one_floor (x : HistoricalClaims) (t : CompanySubject × Nat) (a : Option Report) :
    memberCeiling x t = a ↔ SeparateAccount x t a := by
  cases a <;> simp [memberCeiling,SeparateAccount,←at_each_turn]

def SeparateAccounts (x : HistoricalClaims) : List (CompanySubject × Nat) → List (Option Report) → Prop
  | [], [] => True
  | t :: ts, a :: reports => SeparateAccount x t a ∧ SeparateAccounts x ts reports
  | _, _ => False

theorem per_member_reporting (x : HistoricalClaims) (ts : List (CompanySubject × Nat))
    (reports : List (Option Report)) :
    ts.map (memberCeiling x) = reports ↔ SeparateAccounts x ts reports := by
  induction ts generalizing reports with
  | nil => cases reports <;> simp [SeparateAccounts]
  | cons t ts ih => cases reports <;> simp [SeparateAccounts,one_taxpayer_one_floor,ih]

def companyHalf (x : HistoricalClaims) : Outcome (List (Option Report)) :=
  if !forYear .half x.yearBegan then .outside else
   requireFacts (roster .half true (companyRoster x)) gap <|
    assess (x.taxpayers.any (fun t => 50000000 ≤ t.taxableIncomeCents)) false
      (x.taxpayers.zipIdx.map (memberCeiling x))

def PriorCompanyLimits (x : HistoricalClaims) (y : Outcome (List (Option Report))) :=
  (¬RelevantHistory .half x.yearBegan ∧ y = .outside) ∨
  (RelevantHistory .half x.yearBegan ∧ Supported (Roster .half true (companyRoster x)) gap
    (Determination (∃ t ∈ x.taxpayers, 50000000 ≤ t.taxableIncomeCents)
      False (SeparateAccounts x x.taxpayers.zipIdx) y) y)

theorem both_filings_per_taxpayer (x : HistoricalClaims) (y : Outcome (List (Option Report))) :
    companyHalf x = y ↔ PriorCompanyLimits x y := by
  simp only [companyHalf,PriorCompanyLimits,←in_window]
  cases forYear .half x.yearBegan
  · simp [eq_comm]
  · simp only [Bool.not_true,Bool.false_eq_true,not_true_eq_false,false_and,false_or,true_and,↓reduceIte]
    apply supported (proper_roster _ _ _)
    exact determines (by simp [List.any_eq_true]) (by simp) (per_member_reporting x _) y

def twoResearchers : HistoricalClaims :=
  let lot := { regularResearch with
    entitlement := .earnedOrCarried 4000000
    creditCapacityIgnoringThisLimitCents := 4000000 }
  ⟨2009,.required25101,[⟨50000000,4420000⟩,⟨50000000,4420000⟩],[lot,{lot with ownerIndex := 1}]⟩

def half : Bool → Rule
  | true => rule PriorCompanyLimits companyHalf both_filings_per_taxpayer twoResearchers
  | false => rule (Limited .half false) (limit .half false) (annual_and_carried .half false)
      { (oneCredit false 2009) with
        taxBeforeCreditsByMemberCents := [200000000]
        orderedCredits := [{personalResearch with creditCapacityIgnoringThisLimitCents := 180000000}] }

theorem same_combined_report_distinct_thresholds :
    let first : Report := ⟨.half,2210000,[⟨0,"23609",.chargeable,2210000,0,1790000,1790000,0,1,0⟩],1790000,0⟩
    let second := {first with portions := first.portions.map (fun p => {p with owner := 1})}
    companyHalf twoResearchers = .ordinary [some first,some second] ∧
    companyHalf {twoResearchers with taxpayers := [⟨49999999,4420000⟩,⟨50000000,4420000⟩]} =
      .ordinary [none,some second] ∧ available (before2010 regularResearch) = 0 := by decide +kernel

theorem aggregate_only_after_other_limits :
    (breakdown .budget2024 true (combinedExample true 2025)).ordinaryBlockedCents = 90000000 ∧
    (breakdown .budget2024 true (oneCredit true 2025)).ordinaryBlockedCents = 50000000 ∧
    limit .recovery true (combinedExample true 2025) = .outside := by decide +kernel

end CreditCeiling
end TaxLaw.CheckCorporate
