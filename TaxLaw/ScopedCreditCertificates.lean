import TaxLaw.PropertyCreditsApplied
namespace TaxLaw.StateCreditLaw
open Lean
open Whole (Specification Draft Approval Certificate)
open Evidence (Anchor)
open Incentives (grant)

/-- Per-vintage readings. The external facts include the operative
    date, incorporated definitions, aggregate annual amounts and the
    tax capacity after the applicable limitations. -/
inductive Subject where
  | sumAssets | pay | freight | waiver | hearing | protect

abbrev Facts : Subject → Type
  | .sumAssets => Incentives.Assets
  | .pay => Corrections
  | .freight => Shipment
  | .waiver => LicenseYear
  | .hearing => Committee
  | .protect => SingleLLC

def query : (i : Subject) → Facts i → Question
  | .freight => Question.freight
  | .pay => Question.pay
  | .waiver => Question.waiver
  | .hearing => Question.hearing
  | .sumAssets => Question.sumAssets
  | .protect => Question.protect

inductive Focus where
  | transit
  | fleet
  | jointVenture
  | prisoner
  | equity
  | license
  | committee
  | investment
  | singleLLC
  deriving DecidableEq

def Focus.point : Focus → Code × Subject × String
  | .transit => (.transit,.freight,"CA:17053.12@RTC17053.12.19969549")
  | .fleet => (.fleet,.freight,"CA:23608@RTC23608.200086268")
  | .jointVenture => (.jointVenture,.pay,"CA:17053.6@RTC17053.6.19914726")
  | .prisoner => (.prisoner,.pay,"CA:23624@RTC23624.200086280")
  | .equity => (.equity,.waiver,"CA:17053.82@RTC17053.82.20225615")
  | .license => (.license,.waiver,"CA:23682@RTC23682.20225617")
  | .committee => (.committee,.hearing,"CA:18410.2@RTC18410.2.202228146")
  | .investment => (.investment,.sumAssets,"US:46")
  | .singleLLC => (.singleLLC,.protect,"CA:23696@RTC23696.20254624")

def creditFocus : List Focus :=
  [.transit,.fleet,.jointVenture,.prisoner,.equity,.license,.committee,.investment,.singleLLC]

/-- Failure to obtain the wage agreement leaves the annual list in
    place. An unclaimed shipment can still generate receipt duties.
    A protected record changes only the disclosure obligation. -/
def alternativeRule : (i : Subject) → Facts i → Bool
  | .sumAssets, _ => false
  | .pay, x => !x.directorAgreement2717
  | .freight, x => !x.claims
  | .waiver, x => x.databaseAvailableToFTB
  | .hearing, x => x.applicantConsidersProtected
  | .protect, x => x.disregardedAndProperOwnerOrAffiliate && x.assignedAndClaimed>0 &&
     x.timelyFiled && x.yearBegan.stamp≤20250101 &&
     (x.program==.first || x.program==.second || x.program==.third) &&
     x.assertedOnlyQualificationOrExcessObstacle

def statutoryCredit : (i : Subject) → Facts i → Bool → Option Reply
  | .sumAssets, x, _ => some (.sumAssets
      [x.rehabilitation,x.energy,x.coal,x.gasification,x.advancedEnergy,
         x.advancedManufacture,x.cleanElectric].sum)
  | .pay, x, absent =>
      let n := if absent then 0 else x.wagesEachPrisonerInProgram.sum
      some (.pay ⟨n,(n+5)/10,x.certifiedActiveParticipant⟩)
  | .freight, x, noClaim =>
      if x.ownPaidOrIncurred>x.totalCost then none else
      let n := if CarrierQualifies x ∧ ¬noClaim then (x.ownPaidOrIncurred+1)/2 else 0
      some (.freight ⟨if CarrierQualifies x then 50*x.ownPaidOrIncurred else 0,
          grant n none n, ⟨min x.taxCapacity n,n-x.taxCapacity,0⟩,
          requireReceipt true (decide (CarrierQualifies x)) x.receipt⟩)
  | .waiver, x, database =>
      let accepted := x.equityLicense ∧ (x.approval=.approved ∨ x.approval=.fundsContingent)
      let n := if accepted ∧ 2023≤x.yearBeginning ∧ x.yearBeginning<2028 then 10000 else 0
      let scheduled := decide (accepted ∧ 2024≤x.yearBeginning ∧ x.yearBeginning≤2028)
      some (.waiver ⟨grant n (some 8),⟨min x.capacity n,n-x.capacity,0⟩,
         scheduled && !database,scheduled && database,true,20281201⟩)
  | .hearing, x, exempt =>
      let h := x.noticedPublicMeetingAndResolution && constituted x
      some (.hearing (h && x.signedAgreementReceived,h && x.goBizRecaptureRecommendationUnderSignedTerms,
           if exempt then false else x.memberRequestedNecessaryInformation))
  | .protect, x, override => if x.yearBegan.valid then some (.protect override) else none

def expected (i : Subject) (x : Facts i) := statutoryCredit i x (alternativeRule i x)

private theorem sum_reading (x : Incentives.Assets) :
    some (.sumAssets (Incentives.investmentTotal x))=expected .sumAssets x := by
  have a := (investment_sum x _).mp rfl
  simpa [expected,statutoryCredit] using a

private theorem venture_reading (x : Corrections) : some (.pay (venture x))=expected .pay x := by
  have a := (agreement_or_list x _).mp rfl
  generalize venture x=y at a ⊢
  cases y; cases h : x.directorAgreement2717 <;>
    simp [expected,statutoryCredit,alternativeRule,h] at a ⊢ <;> grind

private theorem freight_reading (x : Shipment) :
    (transport x).map Reply.freight=expected .freight x := by
  by_cases high : x.totalCost<x.ownPaidOrIncurred
  · simp [transport,expected,statutoryCredit,high]
  · have a := (carrier_terms x _).mpr ⟨by omega,rfl⟩
    rw [a]
    simp [expected,statutoryCredit,alternativeRule,high]

private theorem waiver_reading (x : LicenseYear) :
    some (.waiver (licenseOffset x))=expected .waiver x := by
  have a := (contingent_approval x _).mp rfl
  generalize licenseOffset x=y at a ⊢
  cases y
  simp [expected,statutoryCredit,alternativeRule] at a ⊢; grind

private theorem board_reading (x : Committee) :
    some (.hearing (committeeAction x))=expected .hearing x := by
  cases h : x.applicantConsidersProtected <;>
    simp [expected,statutoryCredit,alternativeRule,committeeAction,h,Bool.and_comm]

private theorem override_reading (x : SingleLLC) :
    (protectAssignment x).map Reply.protect=expected .protect x := by
  cases h : x.yearBegan.valid
  · simp [expected,statutoryCredit,protectAssignment,h]
  · have ok : protectAssignment x=some (alternativeRule .protect x) := by
      rw [single_owner_override]; simp [alternativeRule,h,and_assoc,or_assoc]
    simp [expected,statutoryCredit,ok,h]

theorem answers_each_clause (r : Focus) (x : Facts r.point.2.1) :
    (findRule r.point.1 (query r.point.2.1 x)).result=expected r.point.2.1 x := by
  cases r
  · exact freight_reading x
  · exact freight_reading x
  · exact venture_reading x
  · exact venture_reading x
  · exact waiver_reading x
  · exact waiver_reading x
  · exact board_reading x
  · exact sum_reading x
  · exact override_reading x

def readCredit (r : Focus) (g : Option Bool) (x : Facts r.point.2.1) : Disposition :=
  consequence ⟨r.point.1,g,query r.point.2.1 x⟩

def account : Option Reply → Disposition
  | none => .review
  | some v => .effect v

def creditSpec (i : Subject) : Specification where
  Case := Option Bool × Facts i
  Effect := Disposition
  applies := fun p => p.1=some true
  exception := fun p => alternativeRule i p.2
  outside := fun p => if p.1=some false then .outside else .review
  ordinary := fun p => account (statutoryCredit i p.2 false)
  special := fun p => account (statutoryCredit i p.2 true)

theorem credit_by_case (r : Focus) (g : Option Bool) (x : Facts r.point.2.1) :
   let s := creditSpec r.point.2.1
   Rules.Clauses (s.applies (g,x)) (s.exception (g,x)) (s.outside (g,x))
                 (s.ordinary (g,x)) (s.special (g,x)) (readCredit r g x) := by
  cases g with
  | none => simp [creditSpec,Rules.Clauses];rfl
  | some g =>
    cases g
    · simp [creditSpec,Rules.Clauses];rfl
    · have ok : readCredit r (some true) x=account (expected r.point.2.1 x) := by
        rw [←answers_each_clause]
        simp only [readCredit,consequence,ByText.Group.apply,LiteralLaw.attach,ByText.Group.program,library]
        cases (findRule r.point.1 (query r.point.2.1 x)).result <;> rfl
      rw [ok]
      cases b : alternativeRule r.point.2.1 x <;> simp [creditSpec,Rules.Clauses,expected,b]

theorem credit_iff (r : Focus) (g : Option Bool) (x : Facts r.point.2.1) (v : Reply) :
    readCredit r g x=.effect v ↔ g=some true ∧ expected r.point.2.1 x=some v := by
  rw [←answers_each_clause]
  exact (LiteralLaw.complete_effect (program r.point.1) g _ v).trans
    (and_congr_right fun _ => ((findRule _ _).correct v).symm)

variable (source : Focus → Paragraphs.Page)
def exactCredits : Prop := ∀ r, (source r).model.sectionVersion.key=r.point.2.2 ∧
     (source r).model.year=2025 ∧ (source r).body.map Prod.snd=r.point.1.words

def creditStandard : Approval := fun a y s =>
   ∃ r, a=(source r).model.sectionVersion ∧ a.key=r.point.2.2 ∧ y=2025 ∧
      (source r).model.year=y ∧ (source r).body.map Prod.snd=r.point.1.words ∧
      s=creditSpec r.point.2.1

def creditDraft (r : Focus) : Draft where
   sectionVersion := (source r).model.sectionVersion
   year := 2025
   spec := creditSpec r.point.2.1
   evaluate := fun x => readCredit r x.1 x.2
   correct := fun x => credit_by_case r x.1 x.2

def creditCertificate (src : exactCredits source) (r : Focus) : Certificate (creditStandard source) :=
   Whole.attest (creditDraft source r) ⟨r,rfl,(src r).1,rfl,(src r).2.1,(src r).2.2,rfl⟩

def creditKeys := creditFocus.map (fun r => (source r).model.sectionVersion)
def creditProofs (src : exactCredits source) := creditFocus.map (creditCertificate source src)

theorem for_these_credits (src : exactCredits source) (k : Anchor) (y : Nat) :
    Whole.approved (creditProofs source src) k y ↔ y=2025 ∧ k∈creditKeys source := by
  simp [creditProofs,Whole.approved,creditCertificate,Whole.attest,creditDraft,
        creditKeys,List.any_eq_true];grind

theorem all_credit_versions (src : exactCredits source) :
    Whole.complete (creditKeys source) (creditProofs source src) 2025 := by
  simp only [Whole.complete,Bool.and_eq_true,List.all_eq_true,for_these_credits]
  exact ⟨rfl,fun _ h=>⟨True.intro,h⟩⟩
end TaxLaw.StateCreditLaw
