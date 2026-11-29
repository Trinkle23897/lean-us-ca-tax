import TaxLaw.ControlledEmployers
import TaxLaw.UsingOwnerCredits
namespace TaxLaw.StateCreditLaw
open Lean
open ExpenseLaw
open California (Date)

/-- One newly hired worker in one uniform-rate block; all pay deductible,
    for the trade, no subsidy or disqualified services. A state certificate
    and WOTC certification are distinct. §17270(b) decouples §280C(a);
    on the state form §17053.80(f) reduces wages even on a carry. -/
structure CertifiedHire where
  owner : SoleBusiness
  service : ServiceBlock
  targeted : WOTCGroup
  usCertificate : Notice
  federalOptOut : Bool
  caAllocation : Nat
  standardBusinessPayFirstYearNoDisqualifier : Bool
  deriving Repr,ToJson,FromJson

def grossPayroll (p : CertifiedHire) :=
   (p.service.job.hourlyWageCents*p.service.job.actualHours+50)/100

def usHire (p : CertifiedHire) : JobCredit :=
   {placed p.service.job.startOrRecertified p.service.job.actualHours (grossPayroll p) p.targeted 0 with
     notice:=p.usCertificate,electedOut:=p.federalOptOut}

def caHire (p : CertifiedHire) : HiringYear :=
   ⟨[[p.service]],true,0,0,p.caAllocation,0⟩

def sameHire (p : CertifiedHire) :=
   p.service.job.startOrRecertified.valid2025 && !p.service.job.renewedAfterPriorReservation &&
   p.standardBusinessPayFirstYearNoDisqualifier && !needsCommunity p.targeted &&
   p.owner.previousCACredit==0 && p.caAllocation≤10000

def hiringAmounts (p : CertifiedHire) (usCents ca : Nat) : AnnualBusiness :=
   let us := (usCents+50)/100
   let wages := grossPayroll p
   ⟨wages-us,wages-ca,us,ca,.supportedHire⟩

def certifiedAmounts (p : CertifiedHire) : Option AnnualBusiness := do
   if !sameHire p then none
   else
     let a ← jobCredit (usHire p)
     let b ← paidOnHire (caHire p)
     let s := hiringAmounts p a b.1.awarded.earned
     if max s.usCredit s.caCredit>grossPayroll p then none else some s

theorem salaries_reconciled (p : CertifiedHire) (v : AnnualBusiness)
    (h : certifiedAmounts p=some v) :
    ∃ a b, sameHire p ∧ jobCredit (usHire p)=some a ∧ paidOnHire (caHire p)=some b ∧
      v.usCredit=(a+50)/100 ∧ v.caCredit=b.1.awarded.earned ∧
      v.usCredit+v.usExpense=grossPayroll p ∧ v.caCredit+v.caExpense=grossPayroll p ∧
      v.kind=.supportedHire := by
   cases ha : jobCredit (usHire p) <;> cases hb : paidOnHire (caHire p) <;>
     simp [certifiedAmounts,ha,hb] at h
   obtain ⟨e,bound,rfl⟩ := h
   refine ⟨_,_,e,rfl,rfl,rfl,rfl,?_,?_,rfl⟩ <;> simp [hiringAmounts] at * <;> omega

def hiringTrade (p : CertifiedHire) : Except String BusinessReport :=
  match certifiedAmounts p with
  | none => .error "Review the 2025 first hire, wage allocation, both certifications and other credits."
  | some s => jointOwner p.owner s

theorem supported_credit_limits :
    BusinessCredit.supportedHire.group=.specified ∧
    Conform.statutoryBelow2025 false false BusinessCredit.supportedHire.code=false ∧
    Conform.statutoryBelow2025 true false "23629"=false := by
  refine ⟨rfl,?_⟩; decide +kernel

def hiredCompany (p : CertifiedHire) : Except String Incentives.Applied :=
  match certifiedAmounts p with
  | none => .error "Check wage periods and the state and federal approvals."
  | some s =>
    if ScheduleProfitsValid p.owner s then
      Incentives.oneCompany "23629" ((p.owner.profitBeforeExpenses:Int)-s.usExpense)
         ((p.owner.profitBeforeExpenses:Int)-s.caExpense) s.usCredit s.caCredit
    else .error "Require one ordinary California C corporation and no other credits or adjustments."

def doubleHire (profit usDays caDays : Nat) : CertifiedHire :=
  let first := Date.mk 2025 1 1
  let job := Incentives.Worker.mk false first first (California.Statute.plusDays caDays first) true 2000 900
  let service := ServiceBlock.mk job first first ⟨2025,12,31⟩ true true
  ⟨⟨200000,profit,0,true⟩,service,.felony true true,.jointRequest true usDays true,false,2500,true⟩
end TaxLaw.StateCreditLaw
