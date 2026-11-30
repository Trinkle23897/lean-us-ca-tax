import TaxLaw.EntitiesFromStatutes
namespace TaxLaw.EntityIncomeLaw
open Lean
def branchesMember (k : Nat) : LocalCases.Branches (TaxExempt.Entity) (CategoryResult) where
   subject := fun x => kindUse k x
   overrideRule := fun x => !TaxExempt.satisfies (k != 0) x
   elsewhere := fun _ => none
   normal := fun x => some (resultOfKind k x true)
   exceptional := fun x => some (resultOfKind k x false)

theorem decideMember (k : Nat) (x : TaxExempt.Entity) :
   membershipByClass k x = (branchesMember k).assigned x := by
   cases h : TaxExempt.satisfies (k != 0) x <;> cases s : kindUse k x <;> simp [LocalCases.Branches.assigned,branchesMember,membershipByClass,h,s]

def branchesInstitution (k : Bool) : LocalCases.Branches (FinanceLevy) (Bool) where
   subject := fun x => x.meetsGov57600OrFin14002 && x.imposedOnInstitution
   overrideRule := fun x => !k && x.levy != .residual
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideInstitution (k : Bool) (x : FinanceLevy) :
   some (financialExemption k x) = (branchesInstitution k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesInstitution,financialExemption] <;> grind

def branchesStateRate : LocalCases.Branches (Status23731) (Tariff) where
   subject := fun x => subject23731 x
   overrideRule := fun x => x.articleException
   elsewhere := fun _ => some (.outside)
   normal := fun x => some (caTariff x.form)
   exceptional := fun _ => some (.outside)

theorem decideStateRate (x : Status23731) :
   some (imposeCA x) = (branchesStateRate).assigned x := by
   simp [LocalCases.Branches.assigned,branchesStateRate,imposeCA] <;> grind

def branchesFeeder (k : Bool) : LocalCases.Branches (ConductingProfits) (Bool) where
   subject := fun x => passOn k x
   overrideRule := fun x => exemptOperation x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideFeeder (k : Bool) (x : ConductingProfits) :
   some (feeder k x) = (branchesFeeder k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFeeder,feeder] <;> grind

def branchesWelfare : LocalCases.Branches (LobbyLoss) (Bool) where
   subject := fun x => x.onceExemptOrDeterminedExemptClass3 && (x.ceasedClass3ForLobbying || x.ceasedClass3ForIntervention)
   overrideRule := fun x => x.disqualified501h5ImmediatelyBeforeFirstLoss
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideWelfare (x : LobbyLoss) :
   some (politicalBar x) = (branchesWelfare).assigned x := by
   simp [LocalCases.Branches.assigned,branchesWelfare,politicalBar,TaxExempt.notWelfare] <;> grind

def branchesProvider : LocalCases.Branches (Provider) (Bool × Bool) where
   subject := fun x => x.ownedAndOperatedHospitalParticipates1855d
   overrideRule := fun x => x.materialInterestOfPerson
   elsewhere := fun _ => some (false,false)
   normal := fun _ => some (true,false)
   exceptional := fun _ => some (true,true)

theorem decideProvider (x : Provider) :
   some (protectedSponsor x) = (branchesProvider).assigned x := by
   simp [LocalCases.Branches.assigned,branchesProvider,protectedSponsor] <;> grind

def branchesCare : LocalCases.Branches (Nursery) (Bool × Bool) where
   subject := fun x => x.offsite && x.substantiallyAllEnablesGainfulEmployment
   overrideRule := fun x => !x.availableToPublic
   elsewhere := fun _ => some (false,false)
   normal := fun _ => some (true,false)
   exceptional := fun _ => some (false,false)

theorem decideCare (x : Nursery) :
   some (educationalCare true x) = (branchesCare).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCare,educationalCare] <;> grind

def branchesLease : LocalCases.Branches (ChurchLet) (Nat) where
   subject := fun x => x.landlordExemptChurch && x.exemptFunctionChurchProperty
   overrideRule := fun x => !x.rentFromOtherExemptChurch
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.proceeds)
   exceptional := fun _ => some (0)

theorem decideLease (x : ChurchLet) :
   some (protectedRent x) = (branchesLease).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLease,protectedRent,caChurches] <;> grind

def branchesAssociation (k : Bool) : LocalCases.Branches (HOA) (TaxExempt.Assessment) where
   subject := fun x => housingScope k x
   overrideRule := fun x => !housingLimits k x
   elsewhere := fun _ => none
   normal := fun x => some (housingAssessment k x)
   exceptional := fun _ => none

theorem decideAssociation (k : Bool) (x : HOA) :
   memberAssociation k x = (branchesAssociation k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAssociation,memberAssociation] <;> grind

def branchesLevy : LocalCases.Branches (AdvocacyPayments) (LobbyLevy) where
   subject := fun x => beforeExceptions x
   overrideRule := fun x => except4912 x
   elsewhere := fun x => some (levyWith x false)
   normal := fun x => some (levyWith x true)
   exceptional := fun x => some (levyWith x false)

theorem decideLevy (x : AdvocacyPayments) :
   some (levy4912 x) = (branchesLevy).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLevy,levy4912] <;> grind

def branchesAdvice : LocalCases.Branches (ConsumerAdvice) (Bool) where
   subject := fun x => x.publicEducationOrCounselingSubstantialPurpose
   overrideRule := fun x => practicesAllowed x.practice && categoryExtra x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideAdvice (x : ConsumerAdvice) :
   some (adviceDisqualifies x) = (branchesAdvice).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAdvice,adviceDisqualifies] <;> grind

def branchesHoldings : LocalCases.Branches (HeldIncome) (Bool) where
   subject := fun x => retainedIncome x
   overrideRule := fun x => disallowedHolding x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (false)
   exceptional := fun _ => some (true)

theorem decideHoldings (x : HeldIncome) :
   some (holdingBar x) = (branchesHoldings).assigned x := by
   simp [LocalCases.Branches.assigned,branchesHoldings,holdingBar] <;> grind

def branchesEvent (k : Bool) : LocalCases.Branches (Activity) (Bool) where
   subject := fun x => !forcedUnrelated x.event
   overrideRule := fun x => eventExclusion k x.event
   elsewhere := fun _ => some (true)
   normal := fun x => some (x.incomeFromSalesOrServicesOrOtherTrade && generalTrade x)
   exceptional := fun _ => some (false)

theorem decideEvent (k : Bool) (x : Activity) :
   some (separateTrade k x) = (branchesEvent k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesEvent,separateTrade] <;> grind
end TaxLaw.EntityIncomeLaw
