import TaxLaw.CreditOrder

namespace TaxLaw.Conform
open SourceReading Lean

/-! Dated §17039/§23036 limitations. This calendar is read
    against the frozen text, including prospective amendments.
    The combined calculator is fixed at 2025. -/
inductive Era where
  | oldHalf | early | fiveMillion | percentage | noCapHere
  deriving DecidableEq, Repr, ToJson

def era (startYear : Nat) :=
  if startYear == 2008 || startYear == 2009 then Era.oldHalf
  else if startYear == 2020 || startYear == 2021 then .early
  else if 2024 ≤ startYear && startYear < 2030 then .fiveMillion
  else if 2030 ≤ startYear then .percentage else .noCapHere

/-- Section numbers denote the relevant operative editions.
    Film sales and sales/use-tax elections require separate tests. -/
def exceptions (corp : Bool) (kind : Era) : List String :=
  if corp then if kind == .oldHalf then ["23623"] else ["23610.5"]
  else
    let common := ["17052.6","17052.25","17053.5","17054","17054.5","17054.7","17061"]
    common ++ match kind with
      | .oldHalf => ["17053.80"]
      | .early => ["17052","17052.1","17058"]
      | _ => ["17052","17052.1","17052.2","17052.10","17052.11","17058"]

def businessLimited (corp : Bool) (year : Nat) (sec : String)
    (fromDesignatedChapter election6902_5 authorizedFilmElectionOrSale : Bool) :=
  let k := era year
  fromDesignatedChapter && k != .noCapHere && !(exceptions corp k).contains sec &&
    !(k != .oldHalf && election6902_5) && !(year ≥ 2027 && authorizedFilmElectionOrSale)

structure Member where
  netTaxBefore : Nat
  businessAvailable : Nat
  otherwiseUsableSubjectToCap : Nat
  deriving Repr, ToJson, FromJson

structure GroupCredits where
  year : Nat
  requiredOrAuthorizedCombined : Bool
  /-- Net business income for PIT in 2008-09, income subject
      to tax for corporations. Other years do not use this input. -/
  incomeThen : Int
  members : List Member
  relevantEarlierCreditsThen : Nat
  capOperativeAndExclusionsVerified : Bool
  deriving Repr, ToJson, FromJson

def belongs (g : GroupCredits) :=
  g.capOperativeAndExclusionsVerified && !g.members.isEmpty &&
  (g.members.length == 1 || (g.requiredOrAuthorizedCombined && era g.year != .oldHalf)) &&
    g.members.all (fun z => z.otherwiseUsableSubjectToCap ≤ min z.businessAvailable z.netTaxBefore)

def aggregateTax (g : GroupCredits) := (g.members.map Member.netTaxBefore).sum
def available (g : GroupCredits) := (g.members.map Member.businessAvailable).sum
def otherwiseUsable (g : GroupCredits) := (g.members.map Member.otherwiseUsableSubjectToCap).sum

/-- Whole-dollar credits. Round down fractional headroom.
    Mathematically, there is one aggregate ceiling per group. -/
def allowance (g : GroupCredits) : Nat :=
  let base := aggregateTax g
  match era g.year with
  | .oldHalf => if g.incomeThen < 500000 then base else base/2-g.relevantEarlierCreditsThen
  | .early | .fiveMillion => 5000000
  | .percentage => max 5000000 (base*7/10)
  | .noCapHere => base

structure Capped where
  category : Era
  available : Nat
  otherwiseUsable : Nat
  aggregateCeiling : Nat
  current : Nat
  solelyBecauseOfCap : Nat
  unavailableForOtherReasons : Nat
  extendUnusedCarry : Bool
  deriving DecidableEq, Repr, ToJson

def capped (g : GroupCredits) : Capped :=
  let k := era g.year
  let used := min (otherwiseUsable g) (allowance g)
  ⟨k,available g,otherwiseUsable g,allowance g,used,otherwiseUsable g-used,
   available g-otherwiseUsable g,used < otherwiseUsable g && [.oldHalf,.early,.fiveMillion].contains k⟩

def capRule (k : Era) :=
  direct (fun g => belongs g && era g.year == k && (k != .oldHalf || g.incomeThen ≥ 500000)) capped

def halfPIT : Article "CA:17039.2" := ⟨capRule .oldHalf⟩
def halfCompany : Article "CA:23036.2" := ⟨capRule .oldHalf⟩
def temporaryPIT : Article "CA:17039.3" := ⟨capRule .early⟩
def temporaryCompany : Article "CA:23036.3" := ⟨capRule .early⟩
def limitPIT : Article "CA:17039.4" := ⟨capRule .fiveMillion⟩
def limitCompany : Article "CA:23036.4" := ⟨capRule .fiveMillion⟩
def percentagePIT : Article "CA:17039.6" := ⟨capRule .percentage⟩
def percentageCompany : Article "CA:23036.6" := ⟨capRule .percentage⟩

theorem group_limit (x : GroupCredits) (year : x.year = 2025) :
    (capped x).current ≤ 5000000 ∧
     (capped x).solelyBecauseOfCap = otherwiseUsable x - 5000000 := by
  simp [capped,allowance,era,year]; omega

theorem available_limit (g : GroupCredits) (h : belongs g = true) :
    otherwiseUsable g ≤ available g := by
  simp only [belongs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hh := h.2
  unfold otherwiseUsable available
  generalize g.members = ms at hh ⊢
  induction ms with
  | nil => simp
  | cons m t ih =>
    have k := hh m (List.mem_cons_self ..)
    have b := ih (fun a hm => hh a (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem denied_reasons (g : GroupCredits) (h : belongs g = true) :
    let a := capped g
    a.current+a.solelyBecauseOfCap+a.unavailableForOtherReasons = a.available := by
  have k := available_limit g h
  simp only [capped]; omega

theorem prospective_dates :
    era 2022 = .noCapHere ∧ era 2025 = .fiveMillion ∧ era 2029 = .fiveMillion ∧
      era 2030 = .percentage ∧ businessLimited false 2025 "17052.10" true false false = false :=
  by decide +kernel

end TaxLaw.Conform
