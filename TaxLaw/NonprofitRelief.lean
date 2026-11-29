import TaxLaw.CompanyInterval
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
open Franchise (Abatement Nonprofit)
deriving instance Repr,ToJson for Abatement
inductive Charter where
  | under5059 | under5060 | under5061
  | foreign5053Qualified | foreignUnqualified | other
  deriving Repr,ToJson,FromJson,DecidableEq
structure Request where
  charter : Charter
  operatedAndLostFTBStatus23777a : Bool
  operatedAndLostIRSStatus6033j : Bool
  neverActiveFromIncorporationHere : Bool
  certifiedUnderPerjuryNoActivity23101aInClaimYear : Bool
  establishedCeasedAllWhenRequestFiled : Bool
  writtenRequestFiled : Date
  asOf : Date
  dissolved : Option Date
  restartedAfterRequest : Bool
  stillUnpaidMinimum23153WithAdditions : Nat
  stillUnpaid19141Penalty : Nat
  stillUnpaid23501Or23731WithAdditions : Nat
  otherUnpaid : Nat
  deriving Repr,ToJson,FromJson
def applicant (r : Request) : Nonprofit :=
  ⟨r.charter != .other && r.charter != .foreignUnqualified,
   r.operatedAndLostFTBStatus23777a || r.operatedAndLostIRSStatus6033j,
   r.neverActiveFromIncorporationHere, r.certifiedUnderPerjuryNoActivity23101aInClaimYear,
   r.establishedCeasedAllWhenRequestFiled, r.writtenRequestFiled,r.asOf,r.dissolved,
   r.restartedAfterRequest,r.stillUnpaidMinimum23153WithAdditions,r.stillUnpaid19141Penalty,
   r.stillUnpaid23501Or23731WithAdditions⟩
def Qualified (r : Request) :=
  (r.charter = .under5059 ∨ r.charter = .under5060 ∨ r.charter = .under5061 ∨
     r.charter = .foreign5053Qualified) ∧
  (r.operatedAndLostFTBStatus23777a ∨ r.operatedAndLostIRSStatus6033j ∨ r.neverActiveFromIncorporationHere) ∧
     r.certifiedUnderPerjuryNoActivity23101aInClaimYear ∧ r.establishedCeasedAllWhenRequestFiled
def anniversary (r : Request) := ISO.afterMonths r.writtenRequestFiled 12
def hasRecord (r : Request) :=
   r.writtenRequestFiled.valid && r.asOf.valid && (anniversary r).valid &&
    r.writtenRequestFiled.stamp ≤ r.asOf.stamp &&
     r.dissolved.all fun d => d.valid && r.writtenRequestFiled.stamp ≤ d.stamp && d.stamp ≤ r.asOf.stamp
def InTime (r : Request) := ∃ d, r.dissolved = some d ∧ d.stamp ≤ (anniversary r).stamp
def Stage (r : Request) : Abatement → Prop
  | .barred => ¬Qualified r
  | .undone => Qualified r ∧ (r.restartedAfterRequest ∨ (¬InTime r ∧ (anniversary r).stamp < r.asOf.stamp))
  | .sustained => Qualified r ∧ ¬r.restartedAfterRequest ∧ InTime r
  | .conditional => Qualified r ∧ ¬r.restartedAfterRequest ∧ ¬InTime r ∧ r.asOf.stamp ≤ (anniversary r).stamp
theorem abatement_state (r : Request) (ok : hasRecord r) (out : Abatement) :
    Franchise.abate (applicant r) = out ↔ Stage r out := by
  have q : Qualified r ↔ (applicant r).formEligible ∧
     ((applicant r).operatedExemptionRevoked23777aOr6033j ∨ (applicant r).neverActiveSinceFormation) ∧
      (applicant r).noActiveTransactionsThisYearCertified ∧ (applicant r).stoppedAll := by
    cases p : r.charter <;> simp [Qualified,applicant,p,or_assoc]
  have s : r.dissolved.any (fun d => ISO.within r.writtenRequestFiled 12 d && d.stamp ≤ r.asOf.stamp)
              ↔ InTime r := by
    cases d : r.dissolved <;> simp [hasRecord,InTime,ISO.within,anniversary,d] at *;grind
  unfold Franchise.abate
  cases out <;> simp only [Stage,q,←s,applicant,anniversary] <;> grind
structure Reduced where
    statusAsOf : Abatement
    remaining : Nat
    ftbRulesRequiredOutsideGovernmentCh3_5 : Bool
    deriving Repr,ToJson,DecidableEq
def unpaid (r : Request) : Option Reduced :=
  if hasRecord r then some ⟨Franchise.abate (applicant r),Franchise.remaining (applicant r)+r.otherUnpaid,true⟩
  else none
def ReducedBill (r : Request) (c : Reduced) :=
  hasRecord r ∧ Stage r c.statusAsOf ∧ c.ftbRulesRequiredOutsideGovernmentCh3_5 ∧
     c.remaining = r.otherUnpaid+r.stillUnpaid23501Or23731WithAdditions +
       if c.statusAsOf = .barred ∨ c.statusAsOf = .undone
       then r.stillUnpaidMinimum23153WithAdditions+r.stillUnpaid19141Penalty else 0
theorem cancellation_restores_qualified_only (r : Request) (c : Reduced) :
     unpaid r = some c ↔ ReducedBill r c := by
  unfold unpaid ReducedBill
  split
  · rename_i ok
    rw [←abatement_state r ok]
    cases c; simp only [Franchise.remaining]
    grind [applicant]
  · grind
end TaxLaw.EnterpriseLaw
