import TaxLaw.IncomeDeductionsVoluntaryGiftsRules
namespace TaxLaw.IncomeDeductionsVoluntaryGiftsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def voluntaryGiftsCode : ContributionTask → Code
  | .stateElection449 .. => .stateElection449
  | .stateElection448 .. => .stateElection448
  | .stateElection438 .. => .stateElection438
  | .stateElection403 .. => .stateElection403
  | .stateElection424 .. => .stateElection424
  | .stateElection439 .. => .stateElection439
  | .stateElection401 .. => .stateElection401
  | .stateElection400 .. => .stateElection400
  | .stateElection405 .. => .stateElection405
  | .stateElection406 .. => .stateElection406
  | .stateElection408 .. => .stateElection408
  | .stateElection407 .. => .stateElection407
  | .stateElection445 .. => .stateElection445
  | .stateElection413 .. => .stateElection413
  | .stateElection447 .. => .stateElection447
  | .stateElection422 .. => .stateElection422
  | .stateElection423 .. => .stateElection423
  | .stateElection431 .. => .stateElection431
  | .stateAccount449 .. => .stateAccount449
  | .stateAccount448 .. => .stateAccount448
  | .stateAccount438 .. => .stateAccount438
  | .stateAccount403 .. => .stateAccount403
  | .stateAccount424 .. => .stateAccount424
  | .stateAccount439 .. => .stateAccount439
  | .stateAccount401 .. => .stateAccount401
  | .stateAccount400 .. => .stateAccount400
  | .stateAccount405 .. => .stateAccount405
  | .stateAccount406 .. => .stateAccount406
  | .stateAccount408 .. => .stateAccount408
  | .stateAccount407 .. => .stateAccount407
  | .stateAccount445 .. => .stateAccount445
  | .stateAccount413 .. => .stateAccount413
  | .stateAccount447 .. => .stateAccount447
  | .stateAccount422 .. => .stateAccount422
  | .stateAccount423 .. => .stateAccount423
  | .stateAccount431 .. => .stateAccount431
  | .stateProgram449 .. => .stateProgram449
  | .stateProgram448 .. => .stateProgram448
  | .stateProgram438 .. => .stateProgram438
  | .stateProgram424 .. => .stateProgram424
  | .stateProgram439 .. => .stateProgram439
  | .stateProgram401 .. => .stateProgram401
  | .stateProgram405 .. => .stateProgram405
  | .stateProgram406 .. => .stateProgram406
  | .stateProgram408 .. => .stateProgram408
  | .stateProgram407 .. => .stateProgram407
  | .stateProgram445 .. => .stateProgram445
  | .stateProgram413 .. => .stateProgram413
  | .stateProgram447 .. => .stateProgram447
  | .stateProgram422 .. => .stateProgram422
  | .stateProgram423 .. => .stateProgram423
  | .stateProgram431 .. => .stateProgram431
  | .stateExpires449 .. => .stateExpires449
  | .stateExpires448 .. => .stateExpires448
  | .stateExpires438 .. => .stateExpires438
  | .stateExpires403 .. => .stateExpires403
  | .stateExpires424 .. => .stateExpires424
  | .stateExpires439 .. => .stateExpires439
  | .stateExpires401 .. => .stateExpires401
  | .stateExpires405 .. => .stateExpires405
  | .stateExpires406 .. => .stateExpires406
  | .stateExpires408 .. => .stateExpires408
  | .stateExpires407 .. => .stateExpires407
  | .stateExpires445 .. => .stateExpires445
  | .stateExpires413 .. => .stateExpires413
  | .stateExpires447 .. => .stateExpires447
  | .stateExpires422 .. => .stateExpires422
  | .stateExpires423 .. => .stateExpires423
  | .stateExpires431 .. => .stateExpires431
  | .fund18743 .. => .fund18743
  | .fund18761 .. => .fund18761
  | .fund18762 .. => .fund18762
  | .fund18773 .. => .fund18773
  | .fund18791 .. => .fund18791
  | .fund18792 .. => .fund18792
  | .fund18854 .. => .fund18854
  | .fund18871 .. => .fund18871
  | .fund18872 .. => .fund18872
  | .fund18873 .. => .fund18873
  | .fund18874 .. => .fund18874
  | .fund18881 .. => .fund18881
  | .ballot6096 .. => .ballot6096

theorem voluntaryGifts_every_paragraph (x : ContributionTask) :
    coveredRows (contributionsPlan x) (voluntaryGiftsCode x).words ∧
    consequence ⟨voluntaryGiftsCode x,some true,.voluntaryGifts x⟩ = .effect (.voluntaryGifts (decidePlan (contributionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def industryChargesCode : UseAndCosts → Code
  | .homeUse280A .. => .homeUse280A
  | .subsidiary176 .. => .subsidiary176
  | .leaseTerm178 .. => .leaseTerm178
  | .damage186 .. => .damage186
  | .mineClaims192 .. => .mineClaims192
  | .withdraw194A .. => .withdraw194A
  | .political276 .. => .political276
  | .terminal281 .. => .terminal281

theorem industryCharges_every_paragraph (x : UseAndCosts) :
    coveredRows (useAndCosts x) (industryChargesCode x).words ∧
    consequence ⟨industryChargesCode x,some true,.industryCharges x⟩ = .effect (.industryCharges (decidePlan (useAndCosts x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def capitalElectionsCode : CapitalElection → Code
  | .sulfur179B .. => .sulfur179B
  | .refinery179C .. => .refinery179C
  | .building179D .. => .building179D
  | .safety179E .. => .safety179E
  | .production181 .. => .production181
  | .california17201_4 .. => .california17201_4
  | .california17257 .. => .california17257
  | .california17257_2 .. => .california17257_2
  | .california17257_4 .. => .california17257_4
  | .california17201_5 .. => .california17201_5

theorem capitalElections_every_paragraph (x : CapitalElection) :
    coveredRows (capitalExpensePlan x) (capitalElectionsCode x).words ∧
    consequence ⟨capitalElectionsCode x,some true,.capitalElections x⟩ = .effect (.capitalElections (decidePlan (capitalExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def tradingBooksCode : TradingFacts → Code
  | .rent467 .. => .rent467
  | .tenant470 .. => .tenant470
  | .method471 .. => .method471
  | .stock472 .. => .stock472
  | .restore473 .. => .restore473
  | .index474 .. => .index474
  | .state24688 .. => .state24688
  | .state24694 .. => .state24694
  | .state24701 .. => .state24701
  | .state24708 .. => .state24708

theorem tradingBooks_every_paragraph (x : TradingFacts) :
    coveredRows (tradingPlan x) (tradingBooksCode x).words ∧
    consequence ⟨tradingBooksCode x,some true,.tradingBooks x⟩ = .effect (.tradingBooks (decidePlan (tradingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .stateElection449 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection449 (sampleElection .parkinson))
  | .stateElection448 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection448 (sampleElection .pediatric))
  | .stateElection438 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection438 (sampleElection .advocacy))
  | .stateElection403 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection403 (sampleElection .endangered))
  | .stateElection424 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection424 (sampleElection .coast))
  | .stateElection439 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection439 (sampleElection .wildlife))
  | .stateElection401 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection401 (sampleElection .dementia))
  | .stateElection400 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection400 (sampleElection .seniors))
  | .stateElection405 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection405 (sampleElection .breast))
  | .stateElection406 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection406 (sampleElection .firefighters))
  | .stateElection408 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection408 (sampleElection .officers))
  | .stateElection407 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection407 (sampleElection .food))
  | .stateElection445 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection445 (sampleElection .mental))
  | .stateElection413 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection413 (sampleElection .cancer))
  | .stateElection447 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection447 (sampleElection .als))
  | .stateElection422 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection422 (sampleElection .supplies))
  | .stateElection423 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection423 (sampleElection .parks))
  | .stateElection431 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateElection431 (sampleElection .animals))
  | .stateAccount449 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount449 (sampleBudget .parkinson))
  | .stateAccount448 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount448 (sampleBudget .pediatric))
  | .stateAccount438 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount438 (sampleBudget .advocacy))
  | .stateAccount403 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount403 (sampleBudget .endangered))
  | .stateAccount424 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount424 (sampleBudget .coast))
  | .stateAccount439 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount439 (sampleBudget .wildlife))
  | .stateAccount401 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount401 (sampleBudget .dementia))
  | .stateAccount400 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount400 (sampleBudget .seniors))
  | .stateAccount405 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount405 (sampleBudget .breast))
  | .stateAccount406 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount406 (sampleBudget .firefighters))
  | .stateAccount408 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount408 (sampleBudget .officers))
  | .stateAccount407 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount407 (sampleBudget .food))
  | .stateAccount445 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount445 (sampleBudget .mental))
  | .stateAccount413 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount413 (sampleBudget .cancer))
  | .stateAccount447 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount447 (sampleBudget .als))
  | .stateAccount422 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount422 (sampleBudget .supplies))
  | .stateAccount423 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount423 (sampleBudget .parks))
  | .stateAccount431 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateAccount431 (sampleBudget .animals))
  | .stateProgram449 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram449 (sampleBudget .parkinson))
  | .stateProgram448 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram448 (sampleBudget .pediatric))
  | .stateProgram438 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram438 (sampleBudget .advocacy))
  | .stateProgram424 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram424 (sampleBudget .coast))
  | .stateProgram439 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram439 (sampleBudget .wildlife))
  | .stateProgram401 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram401 (sampleBudget .dementia))
  | .stateProgram405 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram405 (sampleBudget .breast))
  | .stateProgram406 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram406 (sampleBudget .firefighters))
  | .stateProgram408 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram408 (sampleBudget .officers))
  | .stateProgram407 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram407 (sampleBudget .food))
  | .stateProgram445 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram445 (sampleBudget .mental))
  | .stateProgram413 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram413 (sampleBudget .cancer))
  | .stateProgram447 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram447 (sampleBudget .als))
  | .stateProgram422 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram422 (sampleBudget .supplies))
  | .stateProgram423 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram423 (sampleBudget .parks))
  | .stateProgram431 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateProgram431 (sampleBudget .animals))
  | .stateExpires449 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires449 (sampleGrantYear))
  | .stateExpires448 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires448 (sampleGrantYear))
  | .stateExpires438 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires438 (sampleGrantYear))
  | .stateExpires403 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires403 (sampleGrantYear))
  | .stateExpires424 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires424 (sampleGrantYear))
  | .stateExpires439 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires439 (sampleGrantYear))
  | .stateExpires401 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires401 (sampleGrantYear))
  | .stateExpires405 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires405 (sampleGrantYear))
  | .stateExpires406 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires406 (sampleGrantYear))
  | .stateExpires408 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires408 (sampleGrantYear))
  | .stateExpires407 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires407 (sampleGrantYear))
  | .stateExpires445 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires445 (sampleGrantYear))
  | .stateExpires413 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires413 (sampleGrantYear))
  | .stateExpires447 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires447 (sampleGrantYear))
  | .stateExpires422 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires422 (sampleGrantYear))
  | .stateExpires423 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires423 (sampleGrantYear))
  | .stateExpires431 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.stateExpires431 (sampleGrantYear))
  | .fund18743 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18743 (sampleBudget .endangered))
  | .fund18761 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18761 (sampleBudget .dementia))
  | .fund18762 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18762 (sampleBudget .dementia))
  | .fund18773 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18773 (sampleBudget .seniors))
  | .fund18791 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18791 (sampleBudget .breast))
  | .fund18792 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18792 (sampleBudget .breast))
  | .fund18854 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18854 (sampleBudget .food))
  | .fund18871 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18871 (sampleChapter))
  | .fund18872 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18872 (sampleBudget .seniors))
  | .fund18873 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18873 (sampleChapter))
  | .fund18874 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18874 ({sampleChapter with taxYear:=2018}))
  | .fund18881 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.fund18881 (sampleBudget .als))
  | .ballot6096 => interpretationOf library voluntaryGiftsCode contributionsPlan
      .voluntaryGifts .voluntaryGifts voluntaryGifts_every_paragraph (.ballot6096 (⟨12,6,true,false,2,true,false,true,true⟩))
  | .homeUse280A => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.homeUse280A (vacationLet 15))
  | .subsidiary176 => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.subsidiary176 (⟨true,true,true,1500,300,75⟩))
  | .leaseTerm178 => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.leaseTerm178 (⟨true,30000,22499,60,36,12⟩))
  | .damage186 => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.damage186 (sampleInjury))
  | .mineClaims192 => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.mineClaims192 (⟨[⟨true,true,false,true,80000⟩],1200,84,0,false,false,120,56000,[38000,22000],true,true,true,false⟩))
  | .withdraw194A => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.withdraw194A (⟨true,true,27000,true,true,9,18,true⟩))
  | .political276 => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.political276 (⟨.candidate,.dinnerOrProgram,true,true,false,true,100⟩))
  | .terminal281 => interpretationOf library industryChargesCode useAndCosts
      .industryCharges .industryCharges industryCharges_every_paragraph (.terminal281 (⟨true,false,true,true,true,true,true,true,true,[⟨.usMail,false,false,false,true,1200,800⟩],1600⟩))
  | .sulfur179B => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.sulfur179B (sulfurSample))
  | .refinery179C => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.refinery179C (refinerySample))
  | .building179D => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.building179D (upgradeSample true))
  | .safety179E => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.safety179E (safetySample))
  | .production181 => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.production181 (albumProduction))
  | .california17201_4 => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.california17201_4 (true))
  | .california17257 => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.california17257 (true))
  | .california17257_2 => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.california17257_2 (true))
  | .california17257_4 => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.california17257_4 (true))
  | .california17201_5 => interpretationOf library capitalElectionsCode capitalExpensePlan
      .capitalElections .capitalElections capitalElections_every_paragraph (.california17201_5 (true))
  | .rent467 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.rent467 (rentExample true))
  | .tenant470 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.tenant470 (exemptLetting 60 true))
  | .method471 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.method471 (ordinaryGoods))
  | .stock472 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.stock472 (stockFacts true))
  | .restore473 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.restore473 (interruptionCase))
  | .index474 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.index474 (poolExample 0))
  | .state24688 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.state24688 (firstPeriodSale))
  | .state24694 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.state24694 (exemptLetting 61))
  | .state24701 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.state24701 (ordinaryGoods))
  | .state24708 => interpretationOf library tradingBooksCode tradingPlan
      .tradingBooks .tradingBooks tradingBooks_every_paragraph (.state24708 (poolExample 0))

def catalog : List Code := [
  .stateElection449, .stateElection448, .stateElection438, .stateElection403, .stateElection424,
  .stateElection439, .stateElection401, .stateElection400, .stateElection405, .stateElection406,
  .stateElection408, .stateElection407, .stateElection445, .stateElection413, .stateElection447,
  .stateElection422, .stateElection423, .stateElection431, .stateAccount449, .stateAccount448,
  .stateAccount438, .stateAccount403, .stateAccount424, .stateAccount439, .stateAccount401,
  .stateAccount400, .stateAccount405, .stateAccount406, .stateAccount408, .stateAccount407,
  .stateAccount445, .stateAccount413, .stateAccount447, .stateAccount422, .stateAccount423,
  .stateAccount431, .stateProgram449, .stateProgram448, .stateProgram438, .stateProgram424,
  .stateProgram439, .stateProgram401, .stateProgram405, .stateProgram406, .stateProgram408,
  .stateProgram407, .stateProgram445, .stateProgram413, .stateProgram447, .stateProgram422,
  .stateProgram423, .stateProgram431, .stateExpires449, .stateExpires448, .stateExpires438,
  .stateExpires403, .stateExpires424, .stateExpires439, .stateExpires401, .stateExpires405,
  .stateExpires406, .stateExpires408, .stateExpires407, .stateExpires445, .stateExpires413,
  .stateExpires447, .stateExpires422, .stateExpires423, .stateExpires431, .fund18743,
  .fund18761, .fund18762, .fund18773, .fund18791, .fund18792,
  .fund18854, .fund18871, .fund18872, .fund18873, .fund18874,
  .fund18881, .ballot6096, .homeUse280A, .subsidiary176, .leaseTerm178,
  .damage186, .mineClaims192, .withdraw194A, .political276, .terminal281,
  .sulfur179B, .refinery179C, .building179D, .safety179E, .production181,
  .california17201_4, .california17257, .california17257_2, .california17257_4, .california17201_5,
  .rent467, .tenant470, .method471, .stock472, .restore473,
  .index474, .state24688, .state24694, .state24701, .state24708]
end TaxLaw.IncomeDeductionsVoluntaryGiftsLaw
