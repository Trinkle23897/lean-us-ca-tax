import TaxLaw.StateDirectionOfReference
namespace TaxLaw.ExpenseLaw
open Lean
inductive Express where
  | caSulfur
  | caFilmCost
  | caQualifiedBusiness
  | caMsaRollover
  | caHealth
  | caNonitemizedGift
  | caCleanVehicle
  | caEnergyBuilding
  | caRefinery
  | caSafetyEquipment
  | caFoodGift
  | caDisasterCost
  | caInterestCarry
  | caRealEstateEarnings
  | caBondDeferred
  | caForeignState
  | caAid
  | caReacquisition
  | caParachute
  | caIntangibleExclusion
  | caGoodwill
  | caConservation
  | caLease
  | caEmployee
  | caInsurance
  | caRelatedLoss
  | caHybrid
  | caPoliticalCost
  | caMemberTrade
  | caMeals
  | caPreferredSource
  | caCorpRealEstate
  | caCorpCarry
  | caReceiptMethod
  | caUtilitySale
  | caAdvanceRent
  | caResourceCost
  | caLeasedProperty
  | caInventory
  | caDeferredPayments
  | caRemicTransactions
  deriving DecidableEq, Repr

def Express.direction : Express → Direction
  -- RTC §17201.4
  | .caSulfur => ⟨.individual,"179B",[],
        "deductions for capital costs incurred in complying with Environmental Protection Agency sulfur regulations",.exclude⟩
  -- RTC §17201.5
  | .caFilmCost => ⟨.individual,"181",[],
        "treatment of certain qualified film and television productions",.exclude⟩
  -- RTC §17201.6
  | .caQualifiedBusiness => ⟨.individual,"199A",[],
        "qualified business income",.exclude⟩
  -- RTC §17215.1
  | .caMsaRollover => ⟨.individual,"220",["f","5"],
        "rollover contributions",.exclude⟩
  -- RTC §17215.4
  | .caHealth => ⟨.individual,"223",[],
        "health savings accounts",.exclude⟩
  -- RTC §17250.2
  | .caNonitemizedGift => ⟨.individual,"170",["p"],
        "special rule for taxpayers who do not elect to itemize deductions",.exclude⟩
  -- RTC §17256
  | .caCleanVehicle => ⟨.individual,"179A",[],
        "deduction for clean-fuel vehicles and certain refueling property",.exclude⟩
  -- RTC §17257.2
  | .caEnergyBuilding => ⟨.individual,"179D",[],
        "energy efficient commercial buildings deduction",.exclude⟩
  -- RTC §17257
  | .caRefinery => ⟨.individual,"179C",[],
        "election to expense certain refineries",.exclude⟩
  -- RTC §17257.4
  | .caSafetyEquipment => ⟨.individual,"179E",[],
        "election to expense advanced mine safety equipment",.exclude⟩
  -- RTC §17275.2
  | .caFoodGift => ⟨.individual,"170",["e","3","C"],
        "special rule for contributions of food inventory",.exclude⟩
  -- RTC §17279.6
  | .caDisasterCost => ⟨.individual,"198A",[],
        "expensing of qualified disaster expenses",.exclude⟩
  -- RTC §17322.5
  | .caInterestCarry => ⟨.individual,"381",["c","20"],
        "carryforward of disallowed business interest",.exclude⟩
  -- RTC §17324
  | .caRealEstateEarnings => ⟨.individual,"312",["k","3","B","ii"],
        "special rule for real estate investment trusts",.exclude⟩
  -- RTC §17553
  | .caBondDeferred => ⟨.individual,"454",["c"],
        "matured United States Savings Bonds",.exclude⟩
  -- RTC §24327
  | .caForeignState => ⟨.corporation,"892",[],
        "the tax treatment of foreign governments and international organizations",.include⟩
  -- RTC §24329
  | .caAid => ⟨.corporation,"139",[],
        "disaster relief payments",.subjectToOtherLaw⟩
  -- RTC §24343.7
  | .caReacquisition => ⟨.corporation,"162",["k","2","A","ii"],
        "",.exclude⟩
  -- RTC §24349.2
  | .caParachute => ⟨.corporation,"280G",[],
        "golden parachute payments",.subjectToOtherLaw⟩
  -- RTC §24355
  | .caIntangibleExclusion => ⟨.corporation,"167",["f"],
        "treatment of property excluded from Section 197",.subjectToOtherLaw⟩
  -- RTC §24355.5
  | .caGoodwill => ⟨.corporation,"197",[],
        "amortization of goodwill and certain other intangibles",.include⟩
  -- RTC §24369
  | .caConservation => ⟨.corporation,"175",[],
        "soil and water conservation expenditures",.subjectToOtherLaw⟩
  -- RTC §24373
  | .caLease => ⟨.corporation,"178",[],
        "the amortization of cost of acquiring a lease",.include⟩
  -- RTC §24379
  | .caEmployee => ⟨.corporation,"83",[],
        "property transferred in connection with performance of services",.subjectToOtherLaw⟩
  -- RTC §24424
  | .caInsurance => ⟨.corporation,"264",[],
        "certain amounts paid in connection with insurance contracts",.subjectToOtherLaw⟩
  -- RTC §24427
  | .caRelatedLoss => ⟨.corporation,"267",[],
        "losses, expenses, and interest with respect to transactions between related taxpayers",.subjectToOtherLaw⟩
  -- RTC §24428
  | .caHybrid => ⟨.corporation,"267A",[],
        "certain related party amounts paid or accrued in hybrid transactions or with hybrid entities",.include⟩
  -- RTC §24429
  | .caPoliticalCost => ⟨.corporation,"276",[],
        "certain indirect contributions to political parties",.subjectToOtherLaw⟩
  -- RTC §24437
  | .caMemberTrade => ⟨.corporation,"277",[],
        "deductions incurred by certain membership organizations in transactions with members",.subjectToOtherLaw⟩
  -- RTC §24443
  | .caMeals => ⟨.corporation,"274",[],
        "the disallowance of certain entertainment, gift, travel, etc., expenses",.subjectToOtherLaw⟩
  -- RTC §24456
  | .caPreferredSource => ⟨.corporation,"306",["f"],
        "source of gain",.exclude⟩
  -- RTC §24457
  | .caCorpRealEstate => ⟨.corporation,"312",["k","3","B","ii"],
        "special rule for real estate investment trusts",.exclude⟩
  -- RTC §24471.5
  | .caCorpCarry => ⟨.corporation,"381",["c","20"],
        "carryforward of disallowed business interest",.exclude⟩
  -- RTC §24661
  | .caReceiptMethod => ⟨.corporation,"451",[],
        "the general rule for taxable year of inclusion",.subjectToOtherLaw⟩
  -- RTC §24661.6
  | .caUtilitySale => ⟨.corporation,"451",["k"],
        "special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy",.exclude⟩
  -- RTC §24688
  | .caAdvanceRent => ⟨.corporation,"467",[],
        "certain payments for the use of property or services",.subjectToOtherLaw⟩
  -- RTC §24689
  | .caResourceCost => ⟨.corporation,"468",[],
        "special rules for mining and solid waste reclamation and closing costs",.subjectToOtherLaw⟩
  -- RTC §24694
  | .caLeasedProperty => ⟨.corporation,"470",[],
        "limitation on deductions allocable to property used by governments or other tax-exempt entities",.subjectToOtherLaw⟩
  -- RTC §24708
  | .caInventory => ⟨.corporation,"474",[],
        "simplified dollar-value LIFO method for certain small businesses",.subjectToOtherLaw⟩
  -- RTC §24726
  | .caDeferredPayments => ⟨.corporation,"483",[],
        "interest on certain deferred payments",.subjectToOtherLaw⟩
  -- RTC §24873
  | .caRemicTransactions => ⟨.corporation,"860F",["a"],
        "the 100 percent tax on prohibited transactions",.exclude⟩

def questionAt (r : Express) : AtPoint :=
   ⟨r.direction.regime,r.direction.number,r.direction.path,some false,some 20250101⟩

def selfReference (d : Direction) :=
  if d.op = .exclude then Incorporation.Effect.excludedHere else .refer 20250101

theorem self_reference (r : Express) :
    resolvePoint r.direction (questionAt r) = selfReference r.direction := by
  have yes : r.direction.covers (questionAt r) :=
    (entire_target ..).mpr ⟨rfl,rfl,[],(List.append_nil _).symm⟩
  simp only [resolvePoint,yes]
  simp [questionAt,Incorporation.specified,selfReference]

theorem both_carryover_denials (x : AtPoint) (additional : List String)
    (sectionNumber : x.number="381") (path : x.path=["c","20"]++additional)
    (clear : x.higherRuleApplies=some false) :
   (resolvePoint Express.caInterestCarry.direction x=.excludedHere ↔ x.regime=.individual) ∧
   (resolvePoint Express.caCorpCarry.direction x=.excludedHere ↔ x.regime=.corporation) := by
  simp [resolvePoint,Express.direction,Direction.covers,sectionNumber,path,clear]
end TaxLaw.ExpenseLaw
