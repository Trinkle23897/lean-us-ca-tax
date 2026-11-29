import TaxLaw.HistoricHomeOnBothForms
import TaxLaw.FilmReturn
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Program grant)
inductive ParticipatingEntity where
 | self | directOrIndirectSubsidiary | alsoOwnedByCommonOwner | outside
 deriving Repr,ToJson,FromJson,DecidableEq

structure FourthParticipation where
  role : ParticipatingEntity
  outstandingAllocationWithoutCertificate : Bool
  certificateIssuedThisYear : Bool
  deriving Repr,ToJson,FromJson

def participating (w : FourthParticipation) :=
   w.role != .outside && (w.outstandingAllocationWithoutCertificate || w.certificateIssuedThisYear)

/-- Ordinary income use of an unexhausted certificate. Separate
    extensions for the aggregate credit limitation are resolved elsewhere.
    Chapter 344 §3(c)(2)(D) covers carryovers beginning 1/1/2025,
    including amounts previously treated as expired. -/
structure FilmCarry where
  firstAllowedYear : Nat
  claimYear : Nat
  certified : Nat
  alreadyUsedTransferredOrSold : Nat
  capacity : Nat
  soundstageK : Bool
  participants : List FourthParticipation
  regularIncomeChannelAndNoTolling : Bool
  deriving Repr,ToJson,FromJson

def launch : Program → Nat
  | .first => 2011 | .second => 2016 | .third => 2020 | .fourth => 2025

def longCarry (p : Program) (x : FilmCarry) :=
   (p==.second || p==.third) && !x.soundstageK && x.claimYear≥2025

def yearsToUse (p : Program) (x : FilmCarry) :=
   if longCarry p x then 15 else if p==.first then 6 else 9

def carryOK (p : Program) (x : FilmCarry) :=
   x.regularIncomeChannelAndNoTolling && launch p≤x.firstAllowedYear &&
   x.firstAllowedYear≤x.claimYear && x.alreadyUsedTransferredOrSold≤x.certified &&
   (!x.soundstageK || (p==.third && 2022≤x.firstAllowedYear && x.firstAllowedYear<2032))

structure CarryResult where
  lastOrdinaryYear : Nat
  participantRequired : Bool
  barredThisYear : Bool
  balance : Posting
  deriving Repr,ToJson,DecidableEq

def currentFilm (p : Program) (x : FilmCarry) : Option CarryResult :=
   if carryOK p x then
     let span := yearsToUse p x
     let age := x.claimYear-x.firstAllowedYear
     let special := span==15 && age≥10 && age≤15
     let barred := special && !x.participants.any participating
     let n := x.certified-x.alreadyUsedTransferredOrSold
     some ⟨x.firstAllowedYear+span,special,barred,
       post (grant n (some span)) (if barred then 0 else x.capacity) age⟩
   else none

def Active (x : FilmCarry) : Prop := ∃ e ∈ x.participants, e.role≠.outside ∧
     (e.outstandingAllocationWithoutCertificate ∨ e.certificateIssuedThisYear)

theorem no_clock_extension (p : Program) (x : FilmCarry) (v : CarryResult) :
    currentFilm p x=some v ↔ carryOK p x ∧
     v.lastOrdinaryYear=x.firstAllowedYear+yearsToUse p x ∧
     (v.participantRequired ↔ yearsToUse p x=15 ∧
        x.firstAllowedYear+10≤x.claimYear ∧ x.claimYear≤x.firstAllowedYear+15) ∧
     (v.barredThisYear ↔ v.participantRequired ∧ ¬Active x) ∧
     v.balance=post (grant (x.certified-x.alreadyUsedTransferredOrSold) (some (yearsToUse p x)))
                      (if v.barredThisYear then 0 else x.capacity) (x.claimYear-x.firstAllowedYear) := by
  have active : x.participants.any participating ↔ Active x := by
    simp [Active,participating]
  cases v
  simp [currentFilm,←active];grind

theorem skip_year_preserves_remainder (p : Program) (x : FilmCarry) {v}
    (h : currentFilm p x=some v) (stop : v.barredThisYear) (more : x.claimYear<v.lastOrdinaryYear) :
    v.balance=⟨0,x.certified-x.alreadyUsedTransferredOrSold,0⟩ := by
  obtain ⟨_,last,gate,deny,b⟩ := (no_clock_extension p x v).mp h
  have needed := gate.mp (deny.mp stop).1
  have age : x.claimYear-x.firstAllowedYear<yearsToUse p x := by omega
  simp [b,stop,post,grant,show ¬x.claimYear-x.firstAllowedYear>yearsToUse p x by omega,
        show ¬x.claimYear-x.firstAllowedYear=yearsToUse p x by omega]

def revive (year : Nat) (active : Bool) : FilmCarry :=
   ⟨2016,year,300000,211000,17000,false,[⟨.alsoOwnedByCommonOwner,active,false⟩],true⟩

theorem active_tenth_taxable_year :
    (currentFilm .second (revive 2026 true)).map (·.balance.used)=some 17000 ∧
    (currentFilm .second (revive 2026 false)).map (·.balance.carried)=some 89000 ∧
    (currentFilm .second (revive 2031 false)).map (·.balance.expired)=some 89000 ∧
    (currentFilm .second (revive 2032 true)).map (·.balance.used)=some 0 := by decide +kernel
end TaxLaw.StateCreditLaw
