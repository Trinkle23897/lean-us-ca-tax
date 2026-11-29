import TaxLaw.AllocatingTheRemainder
namespace TaxLaw.FiduciaryLaw
open Lean
open California.Enterprise (Factor)
open TrustIncome (Situs Division)

/-- FTB Schedule G uses counts. Here an individual seat is
    resident as determined under the general rules. Administration
    of this trust, not the state of incorporation, fixes a corporate
    seat. Beneficiaries have equal interests in this calculation. -/
inductive Seat where
  | natural (resident : Bool)
  | corporate (majorAdministrationHere : Bool)
  deriving Repr, ToJson, FromJson

def location : Seat → Bool
  | .natural here => here
  | .corporate here => TrustIncome.corporateFiduciary here

structure Interest where
  resident : Bool
  subjectToConditionPrecedent : Bool
  deriving Repr, ToJson, FromJson

structure Fiduciaries where
  seats : List Seat
  beneficiaries : List Interest
  equalInterestSourceAndStatusEstablished : Bool
  sourcedHere : Nat
  elsewhere : Nat
  deriving Repr, ToJson, FromJson

def census (s : Fiduciaries) : Situs :=
  let vested := s.beneficiaries.filter (fun p => !p.subjectToConditionPrecedent)
  ⟨false,false,s.sourcedHere,s.elsewhere,
    ⟨(s.seats.filter location).length,s.seats.length⟩,
    ⟨(vested.filter Interest.resident).length,vested.length⟩,
    s.equalInterestSourceAndStatusEstablished⟩

def fromCounts (s : Fiduciaries) := statePart (census s)

theorem no_count_for_contingent (p : Interest) (c : p.subjectToConditionPrecedent) (s : Fiduciaries) :
    fromCounts {s with beneficiaries:=p::s.beneficiaries} = fromCounts s := by
  simp [fromCounts,census,c]

theorem using_each_residence (s : Fiduciaries) (v : Division) :
    fromCounts s=some v ↔ s.seats≠[] ∧ s.equalInterestSourceAndStatusEstablished ∧
    v.stateSourced=s.sourcedHere ∧ v.additionalForEstate=0 ∧
    v.additionalForTrustee=share (census s).trusteeCounts s.elsewhere ∧
    v.additionalForInterest=share (census s).noncontingentBeneficialInterests
                                  (s.elsewhere-v.additionalForTrustee) ∧
    v.totalHere=v.stateSourced+v.additionalForTrustee+v.additionalForInterest ∧
    v.totalHere+v.remaining=s.sourcedHere+s.elsewhere := by
  rw [fromCounts,beneficiaries_take_remainder]
  simp [CountedOnce,ResidentSitus,census,List.length_filter_le,-List.filter_filter];grind

def ftbSeats (condition : Bool) : Fiduciaries :=
  ⟨[.natural false,.corporate true,.natural false],
   [⟨false,false⟩,⟨true,condition⟩],true,0,90000⟩

theorem example_G_and_contingent :
    fromCounts (ftbSeats false)=some ⟨0,0,30000,30000,60000,30000⟩ ∧
    fromCounts (ftbSeats true)=some ⟨0,0,30000,0,30000,60000⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
