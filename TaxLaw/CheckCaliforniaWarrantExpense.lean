import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive ExecutingOfficer where
  | sheriff | marshal | californiaHighwayPatrol | other
  deriving Repr, DecidableEq, ToJson, FromJson

def properOfficer (p : Account) (o : ExecutingOfficer) : Bool :=
  o == .sheriff || o == .marshal ||
    (o == .californiaHighwayPatrol && [Account.sales,.feeCollection,.income].contains p)

def mayExecute (p : Account) (o : ExecutingOfficer) : Prop :=
  o = .marshal ∨ o = .sheriff ∨
    ((p = .income ∨ p = .sales ∨ p = .feeCollection) ∧ o = .californiaHighwayPatrol)

theorem officer_agrees (p : Account) (o : ExecutingOfficer) : properOfficer p o = true ↔ mayExecute p o := by
  simp [properOfficer,mayExecute]; grind

def warrantSource : Account → String
  | .income => "19231" | .sales => "6776" | .motorFuel => "7881" | .useFuel => "9001"
  | .privateRail => "11501" | .cigarettes => "30341" | .alcohol => "32365" | .timber => "38541"
  | .energy => "40161" | .emergencyPhone => "41125" | .hazardous => "43421"
  | .waste => "45501" | .oil => "46431" | .feeCollection => "55161" | .diesel => "60451"
  | .storage => "50125" | .stateProperty => "3201" | _ => ""

inductive FundingDuty where
  | agencyMayPayOrAdvance | agencyMustPayOrAdvance | agencyMustPayNow | agencyMustPayOnCompletion
  deriving Repr, DecidableEq, ToJson

structure ExecutionCosts where
  account : Account
  officer : ExecutingOfficer
  warrantIssuedUnder : String
  completed : Bool
  /-- Cents fixed for similar services on an execution writ, excluding publication. -/
  writFees : Nat
  commissions : Nat
  expenses : Nat
  newspaperFees : Nat
  publicationApprovedByPayingAuthority : Bool
  deriving Repr, ToJson, FromJson

structure WarrantFunding where
  payment : FundingDuty
  authorizedWritEquivalentCents : Nat
  newspaperCentsStillRequiringAgencyApproval : Nat
  deriving Repr, DecidableEq, ToJson

def officerPayment (p : Account) (done : Bool) : FundingDuty :=
  if p == .income || p == .stateProperty then .agencyMustPayOrAdvance
  else if p == .energy || p == .emergencyPhone || p == .cigarettes then
    if done then .agencyMustPayNow else .agencyMustPayOnCompletion
  else .agencyMayPayOrAdvance

def fundingDuty (p : Account) (done : Bool) : FundingDuty → Prop
  | .agencyMustPayOrAdvance => p = .stateProperty ∨ p = .income
  | .agencyMayPayOrAdvance => p ∉ [Account.income,.stateProperty,.energy,.emergencyPhone,.cigarettes]
  | .agencyMustPayNow => done ∧ p ∈ [Account.energy,.cigarettes,.emergencyPhone]
  | .agencyMustPayOnCompletion => ¬done ∧ p ∈ [Account.energy,.cigarettes,.emergencyPhone]

theorem paymentDuty_agrees (p : Account) (done : Bool) (d : FundingDuty) :
    officerPayment p done = d ↔ fundingDuty p done d := by
  cases d <;> simp [officerPayment,fundingDuty] <;> grind

def executingOfficerRun (p : Account) (x : ExecutionCosts) : Outcome WarrantFunding :=
  let news := if x.publicationApprovedByPayingAuthority then x.newspaperFees else 0
  ordinaryWhen (p == x.account && x.warrantIssuedUnder == warrantSource p && properOfficer p x.officer)
    ⟨officerPayment p x.completed,x.writFees + x.commissions + x.expenses + news,x.newspaperFees - news⟩

def executingOfficerLaw (p : Account) (x : ExecutionCosts) : Outcome WarrantFunding → Prop :=
  effectLaw (mayExecute p x.officer ∧ x.warrantIssuedUnder = warrantSource p ∧ x.account = p) fun r =>
    fundingDuty p x.completed r.payment ∧
    r.authorizedWritEquivalentCents + r.newspaperCentsStillRequiringAgencyApproval =
      x.newspaperFees + x.commissions + x.writFees + x.expenses ∧
    (if x.publicationApprovedByPayingAuthority then r.newspaperCentsStillRequiringAgencyApproval = 0
     else r.newspaperCentsStillRequiringAgencyApproval = x.newspaperFees)

theorem executingOfficer_agrees (p : Account) (x : ExecutionCosts) (y : Outcome WarrantFunding) :
    executingOfficerRun p x = y ↔ executingOfficerLaw p x y := by
  apply effect_agrees
  · simp [officer_agrees]; grind
  · rintro ⟨f,a,b⟩
    rw [WarrantFunding.mk.injEq,paymentDuty_agrees]; grind

def warrantService (p : Account) : Rule :=
  rule (executingOfficerLaw p) (executingOfficerRun p) (executingOfficer_agrees p)
    ⟨p,.marshal,warrantSource p,false,3500,700,100,2400,false⟩

theorem completed_and_approved :
    executingOfficerRun .energy ⟨.energy,.marshal,"40161",false,500,300,200,60,false⟩ =
      .ordinary ⟨.agencyMustPayOnCompletion,1000,60⟩ ∧
    executingOfficerRun .energy ⟨.energy,.marshal,"40161",true,500,300,200,60,true⟩ =
      .ordinary ⟨.agencyMustPayNow,1060,0⟩ ∧
    executingOfficerRun .income ⟨.income,.californiaHighwayPatrol,"19231",false,500,300,200,60,false⟩ =
      .ordinary ⟨.agencyMustPayOrAdvance,1000,60⟩ := by decide +kernel

structure WarrantBill where
  account : Account
  warrantIssuedUnder : String
  personChargedID : Nat
  warrantDebtorID : Nat
  /-- Authorized costs of these warrant services, including approved publication. -/
  feesCents : Nat
  commissionsCents : Nat
  expenseCents : Nat
  deriving Repr, ToJson, FromJson

inductive CostLiability where
  | debtorOwesCollectibleByWarrantOrPartMethods (cents : Nat)
  deriving Repr, DecidableEq, ToJson

def debtorRun (p : Account) (x : WarrantBill) : Outcome CostLiability :=
  ordinaryWhen (p == x.account && x.warrantIssuedUnder == warrantSource p &&
      x.personChargedID == x.warrantDebtorID)
    (.debtorOwesCollectibleByWarrantOrPartMethods (x.feesCents + x.commissionsCents + x.expenseCents))

def debtorLaw (p : Account) (x : WarrantBill) : Outcome CostLiability → Prop :=
  effectLaw (x.personChargedID = x.warrantDebtorID ∧ p = x.account ∧ x.warrantIssuedUnder = warrantSource p)
    fun (.debtorOwesCollectibleByWarrantOrPartMethods n) =>
      n = x.commissionsCents + x.expenseCents + x.feesCents

theorem debtor_agrees (p : Account) (x : WarrantBill) (y : Outcome CostLiability) :
    debtorRun p x = y ↔ debtorLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨n⟩; simp; omega

def warrantLiability (p : Account) : Rule :=
  rule (debtorLaw p) (debtorRun p) (debtor_agrees p) ⟨p,warrantSource p,42,42,7000,2300,500⟩

end TaxLaw.CheckCalifornia
