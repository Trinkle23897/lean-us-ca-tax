import TaxLaw.ExcludedTransfers
namespace TaxLaw.Shops
open Lean SourceReading
structure Project where
  date : Date
  projectAndPartyUnderOperative26003 : Bool
  leaseOrTransferToParticipant : Bool
  toContractorIntegralConstructionForParty : Bool
def projectBefore (s : Project) :=
  s.date.valid && s.date.year < 2028 && s.projectAndPartyUnderOperative26003 &&
  (s.leaseOrTransferToParticipant ||
    (s.date.stamp ≥ 20180921 && s.toContractorIntegralConstructionForParty))
def projectAfter (s : Project) :=
  s.date.valid && s.date.year ≥ 2028 && s.projectAndPartyUnderOperative26003 && s.leaseOrTransferToParticipant
def beforeLease : Article "CA:6010.8" := ⟨excluded projectBefore⟩
def afterLease : Article "CA:6010.8" := ⟨excluded projectAfter⟩
theorem no_extension (q : Project) (later : q.date.year ≥ 2028)
    (contractOnly : q.leaseOrTransferToParticipant = false) :
    projectBefore q = false ∧ projectAfter q = false := by
  have h : ¬q.date.year < 2028 := by omega
  simp [projectBefore,projectAfter,h,contractOnly]

structure Pollution where
  division27AndAlso1999Definition : Bool
  participantToAuthorityTitle : Bool
  authorityToParticipantLeaseOrTitle : Bool
  refundsOutsideBonds : Bool
  authorityFindsQualified : Bool
def climateLease : Article "CA:6010.10" :=
  ⟨excluded (fun a : Pollution => a.division27AndAlso1999Definition &&
      (a.participantToAuthorityTitle || a.authorityToParticipantLeaseOrTitle) &&
      !(a.refundsOutsideBonds && a.authorityFindsQualified))⟩
def commuters : Article "CA:6010.11" :=
  ⟨excluded (fun x : Bool × Bool => x.1 && x.2)⟩

structure Pawn where
  fromPawnbrokerToOriginalPledgorAfter21201 : Bool
  vested : Date
  boughtBack : Date
  loanCents : Nat
  outstandingIncludingAccruedAtVesting : Nat
  statutoryChargesAndInterestToTransfer : Nat
  lastContractRateChargesAndInterestToTransfer : Nat
  requiredConsideration : Nat
  originalSalesTaxDocumented : Bool
def mayCharge (v : Pawn) :=
  v.outstandingIncludingAccruedAtVesting + if v.loanCents < 250000 then
      v.statutoryChargesAndInterestToTransfer else v.lastContractRateChargesAndInterestToTransfer
def timelyRedemption (x : Pawn) :=
  x.fromPawnbrokerToOriginalPledgorAfter21201 && x.vested.valid && x.boughtBack.valid &&
    x.boughtBack.stamp ≥ x.vested.stamp && x.boughtBack.stamp ≤ (Procedure.months x.vested 6).stamp &&
    x.boughtBack.year < 2032 && x.originalSalesTaxDocumented && x.requiredConsideration == mayCharge x
def returnedPledge : Article "CA:6010.15" := ⟨excluded timelyRedemption⟩
theorem paid_proof (x : Pawn) (missing : x.originalSalesTaxDocumented = false) :
    timelyRedemption x = false := by simp [timelyRedemption,missing]

def prohibitedLabel : Article "CA:6263" :=
  ⟨direct (fun v : Bool × Bool × Bool =>
       let (installed,authorized,interferedWithProtectedLabel) := v
       (installed && !authorized) || interferedWithProtectedLabel)
    (fun _ => ("misdemeanor",5000,1,"fine or county jail maxima or both"))⟩
end TaxLaw.Shops
