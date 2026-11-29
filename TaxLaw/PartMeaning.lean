import TaxLaw.StateChoice
import TaxLaw.GrossIncome

namespace TaxLaw.Conform
open SourceReading Lean
open California (Date)

/-! A positive "includes" clause supplies one sufficient route.
    Failing it does not establish the negation of the category. -/
def includes {F : Type} (test : F → Bool) (term : String) :=
  direct test (fun _ => term)

def personalTitle : Article "CA:17001" :=
  ⟨includes (fun p : Nat => p == 10) "Personal Income Tax Law"⟩
def companyTitle : Article "CA:23001" :=
  ⟨includes (fun p : Nat => p == 11) "Corporation Tax Law"⟩

inductive TaxPart where
  | ch1_5 | ch2 | ch2_5 | ch3 | ch4 | franchisePredecessor | incomePredecessor | other
  deriving DecidableEq

def companyChapters (p : TaxPart) := p == .ch2 || p == .ch2_5 || p == .ch3

def applyingPart11 : Article "CA:23002" :=
  ⟨includes (fun x : TaxPart × Bool => !x.2 && (companyChapters x.1 ||
    x.1 == .franchisePredecessor || x.1 == .incomePredecessor)) "Apply part 11 provisions"⟩

inductive Numbered where | division | part | chapter | article

def referenceContext : Numbered → String
  | .division => "this code"
  | .part => "this division"
  | .chapter => "the chapter in which the reference is made"
  | .article => "in the chapter in which the reference is made"

def relativeReference : Article "CA:23003" :=
  ⟨direct (fun x : Numbered × String × Bool => x.2.2) (fun x => (referenceContext x.1,x.2.1))⟩
def ftbAuthorization : Article "CA:23004" :=
  ⟨direct (fun x : Bool × String => x.1) (fun x => ("FTB may regulate",x.2))⟩
def companyDefinitions : Article "CA:23050" :=
  ⟨direct (fun x : Bool × TaxPart => !x.1) (fun x => x.2)⟩

def agency : String → Option String
  | "Franchise Tax Board" => some "FTB under Gov. Code title 2 division 3 part 10"
  | "Board" => some "State Board of Equalization"
  | _ => none

def personalBoard : Article "CA:17003" := ⟨direct (fun k => (agency k).isSome) agency⟩
def companyBoard : Article "CA:23031" := ⟨personalBoard.rule⟩

def qualifiedCounsel (appointedOrEmployedByFTB attorney agApproval agSupervision : Bool) :=
  attorney && appointedOrEmployedByFTB && agApproval && agSupervision

def attorneyOfFTB : Article "CA:17023" :=
  ⟨includes (fun f : Bool × Bool × Bool × Bool =>
    qualifiedCounsel f.1 f.2.1 f.2.2.1 f.2.2.2) "Counsel for the Franchise Tax Board"⟩
def companyCounsel : Article "CA:23035" := ⟨attorneyOfFTB.rule⟩

inductive Person where
  | natural | fiduciary | estate | trust | partnership | llc | corporation | other
  deriving DecidableEq

def listedTaxpayer (k : Person) (subject : Bool) :=
  k == .partnership || (subject && [.natural,.fiduciary,.estate,.trust].contains k)

def taxpayer : Article "CA:17004" :=
  ⟨includes (fun x : Person × Bool => listedTaxpayer x.1 x.2) "Part 10 taxpayer"⟩
def companyTaxpayer : Article "CA:23037" :=
  ⟨includes (fun x : TaxPart × Bool => x.2 && companyChapters x.1) "Part 11 taxpayer"⟩
def individual : Article "CA:17005" :=
  ⟨direct (fun _ : Person => true) (fun k => k == .natural)⟩

inductive Capacity where
  | guardian | trustee | executor | administrator | receiver | conservator | other
  deriving DecidableEq

def fiduciary : Article "CA:17006" :=
  ⟨includes (fun c : Capacity × Bool => c.1 != .other || c.2) "fiduciary for a person, estate or trust"⟩
def person : Article "CA:17007" :=
  ⟨includes (fun k : Person => [.natural,.fiduciary,.partnership,.llc,.corporation].contains k) "person"⟩

theorem partnership_taxpayer (subject : Bool) :
    listedTaxpayer .partnership subject = true ∧ listedTaxpayer .estate subject = subject := by
  cases subject <;> decide

structure Venture where
  unincorporated : Bool
  carriesVenture : Bool
  treatedAs : Person
  memberOrPartner : Bool
  ownsCapitalInterest : Bool
  capitalMaterial : Bool
  acquiredByGift : Bool

def unincorporatedVenture (v : Venture) :=
  v.unincorporated && v.carriesVenture && ![.trust,.estate,.corporation].contains v.treatedAs
def capitalPartner (v : Venture) :=
  (unincorporatedVenture v || v.treatedAs == .partnership) &&
    (v.memberOrPartner || (v.ownsCapitalInterest && v.capitalMaterial))

def partnerships : Article "CA:17008" :=
  ⟨direct (fun v => unincorporatedVenture v || v.treatedAs == .partnership) capitalPartner⟩

theorem gift_neutral (v : Venture) :
    capitalPartner {v with acquiredByGift := true} = capitalPartner {v with acquiredByGift := false} := rfl

def actsOrBorrowsOrOwns (services borrows owns : Bool) := services || borrows || owns

inductive SpecialEntity where
  | jointStock | association | nonprofit (services borrows owns : Bool)
  | classifiedBusiness | insurance | exclusivelyOrganizedAndOperated23701d | other

def additionalCompanies : SpecialEntity → Bool
  | .nonprofit a b c => actsOrBorrowsOrOwns a b c
  | .other => false
  | _ => true

def pitCorporation : Article "CA:17009" := ⟨includes additionalCompanies "corporation"⟩

inductive Place where | state | dc | possession | foreign
  deriving DecidableEq

def geographical (p : Place) := p != .foreign

def unitedStates : Article "CA:17017" := ⟨includes geographical "United States geographically"⟩
def caState : Article "CA:17018" := ⟨includes geographical "state"⟩
def companyState : Article "CA:23034" := ⟨caState.rule⟩
def foreignPlace : Article "CA:17019" :=
  ⟨direct (fun _ : Place => true) (fun x => !geographical x)⟩
def trade : Article "CA:17020" := ⟨includes (fun publicFunctions : Bool => publicFunctions) "trade or business"⟩
def withholdingAgent : Article "CA:17035" :=
  ⟨includes (fun required18662 : Bool => required18662) "withholding agent"⟩
def ordinaryGain : Article "CA:23049.1" := ⟨Definitions.treatGain.rule⟩
def ordinaryLoss : Article "CA:23049.2" := ⟨Definitions.treatLoss.rule⟩

def mixedResidence (resYear nonresYear : Option Nat) :=
  resYear.isSome && resYear == nonresYear

def partYear : Article "CA:17015.5" :=
  ⟨includes (fun p : Option Nat × Option Nat => mixedResidence p.1 p.2) "part-year resident"⟩

theorem same_year (a b : Nat) :
    mixedResidence (some a) (some b) = true ↔ a = b := by simp [mixedResidence]

def armed (coastGuard uniformedRegularOrReserve defenseArmyNavyOrAirForce : Bool) :=
  coastGuard || (uniformedRegularOrReserve && defenseArmyNavyOrAirForce)

def military : Article "CA:17022" :=
  ⟨includes (fun p : Bool × Bool × Bool => armed p.1 p.2.1 p.2.2) "armed forces, commissioned or lower grade"⟩

end TaxLaw.Conform
