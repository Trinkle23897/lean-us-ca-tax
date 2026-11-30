import TaxLaw.CorporationBenefitBranches
namespace TaxLaw.CompanyGroupLaw
open Lean
instance (p : Inquiry) (x : AgencyAction) : Decidable (invoked p x) := by
   cases p <;> unfold invoked <;> infer_instance
instance (p : Inquiry) (x : AgencyAction) : Decidable (limited p x) := by
   unfold limited
   infer_instance

theorem optionCases {Y : Type} {a b : Option Y} (fits : ∀ y, a=some y ↔ b=some y) : a=b := by
   cases a with
   | some z => exact ((fits z).mp rfl).symm
   | none => cases b with
       | none => rfl
       | some z => cases (fits z).mpr rfl

def compactAnswer (k : Compact) (qualify : Bool) (c : Context) : Construction :=
   match k with
    | .uniformity => .uniformInterpretation qualify
    | .name => .mayCiteUniformDivisionOfIncomeForTaxPurposesAct
    | .dividendBooks => .reflectDividendRevenueSeparately c.dividendRevenueCADomiciled qualify

def placeAllocation (here : Bool) (n : Multistate.Allocated) :=
   let s := hereFraction here n.category
   (s,rounded n.net s)

def branchesBoardPower (k : Inquiry) : LocalCases.Branches (AgencyAction) (Authority) where
   subject := fun x => decide (invoked k x)
   overrideRule := fun x => decide (limited k x)
   elsewhere := fun _ => some (.noGrant)
   normal := fun _ => some (ordinaryPower k)
   exceptional := fun _ => some (reducedPower k)

theorem decideBoardPower (k : Inquiry) (x : AgencyAction) :
   some (powerOf k x) = (branchesBoardPower k).assigned x := by
   have e := (powers_and_limits k x _).mp rfl
   simp only [LocalCases.Branches.assigned,branchesBoardPower,decide_eq_true_eq,Rules.Clauses] at *
   split
   · split <;> grind
   · grind

def branchesEquitable : LocalCases.Branches (EquitableRequest) (Option (Multistate.Substitute × Option String)) where
   subject := fun x => x.ordinaryFormulaFailsToFairlyRepresent
   overrideRule := fun x => !x.reasonable || !supportedMethod x
   elsewhere := fun _ => some (none)
   normal := fun x => some (some (x.substitute,x.wholeOrSelectedPart))
   exceptional := fun _ => some (none)

theorem decideEquitable (x : EquitableRequest) :
   some (proposedMethod x) = (branchesEquitable).assigned x := by
   simp [LocalCases.Branches.assigned,branchesEquitable,proposedMethod];grind

def branchesCompact (k : Compact) : LocalCases.Branches (Context) (Construction) where
   subject := fun x => k==.dividendBooks || (2512000≤x.provisionTimes100 && x.provisionTimes100≤2513900)
   overrideRule := fun x => (k==.uniformity && x.provisionTimes100≤2513700) || (k==.dividendBooks && x.pendingDividendLitigation)
   elsewhere := fun _ => some (.outsideRange)
   normal := fun x => some (compactAnswer k false x)
   exceptional := fun x => some (compactAnswer k true x)

theorem decideCompact (k : Compact) (x : Context) :
   some (interpretCompact k x) = (branchesCompact k).assigned x := by
   cases k <;> simp [LocalCases.Branches.assigned,branchesCompact,interpretCompact,compactAnswer] <;> grind

def branchesJurisdiction : LocalCases.Branches (Interstate) (Bool) where
   subject := fun x => x.elsewhere != .other
   overrideRule := fun x => x.jurisdictionOverNet
   elsewhere := fun _ => some (false)
   normal := fun x => some (decide (x.subjectTo∈[.netIncome,.franchiseNet,.privilege,.corporateStock]))
   exceptional := fun _ => some (true)

theorem decideJurisdiction (x : Interstate) :
   some (foreignTaxable x) = (branchesJurisdiction).assigned x := by
   have h := (listed_tax_or_jurisdiction x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesJurisdiction,Elsewhere] at *;grind

def branchesDivide : LocalCases.Branches (Interstate) (Bool) where
   subject := fun x => x.incomeFromBusinessTaxedHere
   overrideRule := fun x => !foreignTaxable x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideDivide (x : Interstate) :
   some (requiredDivision x) = (branchesDivide).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDivide,requiredDivision];grind

def branchesPath : LocalCases.Branches (Bool × Multistate.Nonbusiness) (Option Nat) where
   subject := fun _ => true
   overrideRule := fun x => x.1
   elsewhere := fun _ => none
   normal := fun x => some (some (ruleFor x.2))
   exceptional := fun _ => some (none)

theorem decidePath (x : Bool × Multistate.Nonbusiness) :
   some (destination x) = (branchesPath).assigned x := by
   have eq := (nonbusiness_only x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesPath];grind

def branchesPiece (k : Nat) : LocalCases.Branches (Multistate.Allocated) (California.Enterprise.Factor × Int) where
   subject := fun x => Multistate.meets x && ruleFor x.category==k
   overrideRule := fun x => !x.commercialDomicileHere
   elsewhere := fun _ => none
   normal := fun x => some (placeAllocation true x)
   exceptional := fun x => some (placeAllocation false x)

theorem decidePiece (k : Nat) (x : Multistate.Allocated) :
   taxablePiece k x = (branchesPiece k).assigned x := by
   apply optionCases
   intro y
   rw [allocation_and_exact_share]
   cases h : x.commercialDomicileHere <;> simp [LocalCases.Branches.assigned,branchesPiece,placeAllocation,h] <;> grind
end TaxLaw.CompanyGroupLaw
