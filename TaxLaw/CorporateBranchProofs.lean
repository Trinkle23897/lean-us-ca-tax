import TaxLaw.EntityAndEmployerBranches
namespace TaxLaw.CompanyGroupLaw
open Lean
open LocalCases (LocalRule allBound)

inductive GroupFocus where
  | carryingUS | carryingCA | demolitionUS | demolitionCA | ownShares
  | stockExcise | drugExcise | interestAmendment | benefitAmendment | bondMeaning
  | premiumElection | restoredAsset | typeOfCost | opensElection | organizedState
  | ledgerDefinition | deductionAddition | overrideCosts | clubs | subchapterT
  | withdrawable | netPatrons | producerAllocation | associationIncome | retailPatron
  | gasPatron | convertible | convertibleState | rideExpense | owned
  | fairProfits | reporting | board | alternatives | uniform
  | act | stateBooks | outsideTax | taxStates | nonbusiness
  | rents | interest | ownedOrLeased | property | dates
  | employed | payroll | sales | sourced | taxBase
  | verification | evidentiary | limited | mustRegister | includesLLC
  | fixtures | employers | acquisitions | twoClauses
  deriving DecidableEq

def checkedItems : List GroupFocus :=
  [.carryingUS,.carryingCA,.demolitionUS,.demolitionCA,.ownShares,
   .stockExcise,.drugExcise,.interestAmendment,.benefitAmendment,.bondMeaning,
   .premiumElection,.restoredAsset,.typeOfCost,.opensElection,.organizedState,
   .ledgerDefinition,.deductionAddition,.overrideCosts,.clubs,.subchapterT,
   .withdrawable,.netPatrons,.producerAllocation,.associationIncome,.retailPatron,
   .gasPatron,.convertible,.convertibleState,.rideExpense,.owned,
   .fairProfits,.reporting,.board,.alternatives,.uniform,
   .act,.stateBooks,.outsideTax,.taxStates,.nonbusiness,
   .rents,.interest,.ownedOrLeased,.property,.dates,
   .employed,.payroll,.sales,.sourced,.taxBase,
   .verification,.evidentiary,.limited,.mustRegister,.includesLLC,
   .fixtures,.employers,.acquisitions,.twoClauses]

def sectionPlan : GroupFocus → LocalRule library
  | .carryingUS =>
     ⟨"US:266",.carryingUS,_,_,Question.carrying,Reply.carrying,
       branchesCarrying,fun x => congrArg (Option.map Reply.carrying) (decideCarrying x)⟩
  | .carryingCA =>
     ⟨"CA:24426@RTC24426.1955938",.carryingCA,_,_,Question.carrying,Reply.carrying,
       branchesCarrying,fun x => congrArg (Option.map Reply.carrying) (decideCarrying x)⟩
  | .demolitionUS =>
     ⟨"US:280B",.demolitionUS,_,_,Question.land,Reply.land,
       branchesLand,fun x => congrArg (Option.map Reply.land) (decideLand x)⟩
  | .demolitionCA =>
     ⟨"CA:24442@RTC24442.19851461114",.demolitionCA,_,_,Question.land,Reply.land,
       branchesLand,fun x => congrArg (Option.map Reply.land) (decideLand x)⟩
  | .ownShares =>
     ⟨"US:317",.ownShares,_,_,Question.exchange317,Reply.exchange317,
       branchesExchange317,fun x => congrArg (Option.map Reply.exchange317) (decideExchange317 x)⟩
  | .stockExcise =>
     ⟨"CA:24345.6@RTC24345.6.202523190",.stockExcise,_,_,Question.modification,Reply.modification,
       branchesModification .buyback,fun x => congrArg (Option.map Reply.modification) (decideModification .buyback x)⟩
  | .drugExcise =>
     ⟨"CA:24345.7@RTC24345.7.202523191",.drugExcise,_,_,Question.modification,Reply.modification,
       branchesModification .drugAssessment,fun x => congrArg (Option.map Reply.modification) (decideModification .drugAssessment x)⟩
  | .interestAmendment =>
     ⟨"CA:24344.7@RTC24344.7.2000862127",.interestAmendment,_,_,Question.modification,Reply.modification,
       branchesModification .interest1993,fun x => congrArg (Option.map Reply.modification) (decideModification .interest1993 x)⟩
  | .benefitAmendment =>
     ⟨"CA:24430@RTC24430.2025231101",.benefitAmendment,_,_,Question.modification,Reply.modification,
       branchesModification .employeeBenefits2017,fun x => congrArg (Option.map Reply.modification) (decideModification .employeeBenefits2017 x)⟩
  | .bondMeaning =>
     ⟨"CA:24363@RTC24363.2000862150",.bondMeaning,_,_,Question.instrument,Reply.instrument,
       branchesInstrument,fun x => congrArg (Option.map Reply.instrument) (decideInstrument x)⟩
  | .premiumElection =>
     ⟨"CA:24362@RTC24362.2000862149",.premiumElection,_,_,Question.portfolio,Reply.portfolio,
       branchesPortfolio,fun x => congrArg (Option.map Reply.portfolio) (decidePortfolio x)⟩
  | .restoredAsset =>
     ⟨"CA:24422@RTC24422.2011296285",.restoredAsset,_,_,Question.outlay,Reply.outlay,
       branchesOutlay,fun x => congrArg (Option.map Reply.outlay) (decideOutlay x)⟩
  | .typeOfCost =>
     ⟨"CA:24408@RTC24408.199760592",.typeOfCost,_,_,Question.formation,Reply.formation,
       branchesFormation,fun x => congrArg (Option.map Reply.formation) (decideFormation x)⟩
  | .opensElection =>
     ⟨"CA:24409@RTC24409.2000862156",.opensElection,_,_,Question.orgElection,Reply.orgElection,
       branchesOrgElection,fun x => congrArg (Option.map Reply.orgElection) (decideOrgElection x)⟩
  | .organizedState =>
     ⟨"CA:24407@RTC24407.200569166",.organizedState,_,_,Question.yearExpense,Reply.yearExpense,
       branchesYearExpense,fun x => congrArg (Option.map Reply.yearExpense) (decideYearExpense x)⟩
  | .ledgerDefinition =>
     ⟨"CA:24341@RTC24341.1984193127",.ledgerDefinition,_,_,Question.ledger,Reply.ledger,
       branchesLedger,fun x => congrArg (Option.map Reply.ledger) (decideLedger x)⟩
  | .deductionAddition =>
     ⟨"CA:24401@RTC24401.1984193130",.deductionAddition,_,_,Question.ledger,Reply.ledger,
       branchesLedger,fun x => congrArg (Option.map Reply.ledger) (decideLedger x)⟩
  | .overrideCosts =>
     ⟨"CA:24421@RTC24421.1955938",.overrideCosts,_,_,Question.ledger,Reply.ledger,
       branchesLedger,fun x => congrArg (Option.map Reply.ledger) (decideLedger x)⟩
  | .clubs =>
     ⟨"US:277",.clubs,_,_,Question.club,Reply.club,
       branchesClub,fun x => congrArg (Option.map Reply.club) (decideClub x)⟩
  | .subchapterT =>
     ⟨"US:1381",.subchapterT,_,_,Question.association,Reply.association,
       branchesAssociation,fun x => congrArg (Option.map Reply.association) (decideAssociation x)⟩
  | .withdrawable =>
     ⟨"CA:24403@RTC24403.1955938",.withdrawable,_,_,Question.buildingLoan,Reply.buildingLoan,
       branchesBuildingLoan,fun x => congrArg (Option.map Reply.buildingLoan) (decideBuildingLoan x)⟩
  | .netPatrons =>
     ⟨"CA:24406.6@RTC24406.6.200569165",.netPatrons,_,_,Question.coopNet,Reply.coopNet,
       branchesCoopNet,fun x => congrArg (Option.map Reply.coopNet) (decideCoopNet x)⟩
  | .producerAllocation =>
     ⟨"CA:24404@RTC24404.2000862155",.producerAllocation,_,_,Question.farm,Reply.farm,
       branchesFarm,fun x => congrArg (Option.map Reply.farm) (decideFarm x)⟩
  | .associationIncome =>
     ⟨"CA:24405@RTC24405.199311212",.associationIncome,_,_,Question.memberIncome,Reply.memberIncome,
       branchesMemberIncome,fun x => congrArg (Option.map Reply.memberIncome) (decideMemberIncome x)⟩
  | .retailPatron =>
     ⟨"CA:24406@RTC24406.19611934",.retailPatron,_,_,Question.documented,Reply.documented,
       branchesDocumented false,fun x => congrArg (Option.map Reply.documented) (decideDocumented false x)⟩
  | .gasPatron =>
     ⟨"CA:24406.5@RTC24406.5.19893493",.gasPatron,_,_,Question.documented,Reply.documented,
       branchesDocumented true,fun x => congrArg (Option.map Reply.documented) (decideDocumented true x)⟩
  | .convertible =>
     ⟨"US:249",.convertible,_,_,Question.conversion,Reply.conversion,
       branchesConversion false,fun x => congrArg (Option.map Reply.conversion) (decideConversion false x)⟩
  | .convertibleState =>
     ⟨"CA:24439@RTC24439.201535933",.convertibleState,_,_,Question.conversion,Reply.conversion,
       branchesConversion true,fun x => congrArg (Option.map Reply.conversion) (decideConversion true x)⟩
  | .rideExpense =>
     ⟨"CA:24343.5@RTC24343.5.2000862123",.rideExpense,_,_,Question.rides,Reply.rides,
       branchesRides,fun x => congrArg (Option.map Reply.rides) (decideRides x)⟩
  | .owned =>
     ⟨"CA:25102@RTC25102.1959273",.owned,_,_,Question.boardPower,Reply.boardPower,
       branchesBoardPower .sameInterests,fun x => congrArg (Option.map Reply.boardPower) (decideBoardPower .sameInterests x)⟩
  | .fairProfits =>
     ⟨"CA:25103@RTC25103.1955938",.fairProfits,_,_,Question.boardPower,Reply.boardPower,
       branchesBoardPower .unfairPrice,fun x => congrArg (Option.map Reply.boardPower) (decideBoardPower .unfairPrice x)⟩
  | .reporting =>
     ⟨"CA:25104@RTC25104.1955938",.reporting,_,_,Question.boardPower,Reply.boardPower,
       branchesBoardPower .controlledCorporations,fun x => congrArg (Option.map Reply.boardPower) (decideBoardPower .controlledCorporations x)⟩
  | .board =>
     ⟨"CA:25106.5@RTC25106.5.19882587",.board,_,_,Question.boardPower,Reply.boardPower,
       branchesBoardPower .rules,fun x => congrArg (Option.map Reply.boardPower) (decideBoardPower .rules x)⟩
  | .alternatives =>
     ⟨"CA:25137@RTC25137.19662",.alternatives,_,_,Question.equitable,Reply.equitable,
       branchesEquitable,fun x => congrArg (Option.map Reply.equitable) (decideEquitable x)⟩
  | .uniform =>
     ⟨"CA:25138@RTC25138.19741381",.uniform,_,_,Question.compact,Reply.compact,
       branchesCompact .uniformity,fun x => congrArg (Option.map Reply.compact) (decideCompact .uniformity x)⟩
  | .act =>
     ⟨"CA:25139@RTC25139.19662",.act,_,_,Question.compact,Reply.compact,
       branchesCompact .name,fun x => congrArg (Option.map Reply.compact) (decideCompact .name x)⟩
  | .stateBooks =>
     ⟨"CA:25140@RTC25140.1966167",.stateBooks,_,_,Question.compact,Reply.compact,
       branchesCompact .dividendBooks,fun x => congrArg (Option.map Reply.compact) (decideCompact .dividendBooks x)⟩
  | .outsideTax =>
     ⟨"CA:25122@RTC25122.19662",.outsideTax,_,_,Question.jurisdiction,Reply.jurisdiction,
       branchesJurisdiction,fun x => congrArg (Option.map Reply.jurisdiction) (decideJurisdiction x)⟩
  | .taxStates =>
     ⟨"CA:25121@RTC25121.19662",.taxStates,_,_,Question.divide,Reply.divide,
       branchesDivide,fun x => congrArg (Option.map Reply.divide) (decideDivide x)⟩
  | .nonbusiness =>
     ⟨"CA:25123@RTC25123.19662",.nonbusiness,_,_,Question.path,Reply.path,
       branchesPath,fun x => congrArg (Option.map Reply.path) (decidePath x)⟩
  | .rents =>
     ⟨"CA:25124@RTC25124.2000862221",.rents,_,_,Question.piece,Reply.piece,
       branchesPiece 25124,fun x => congrArg (Option.map Reply.piece) (decidePiece 25124 x)⟩
  | .interest =>
     ⟨"CA:25126@RTC25126.19662",.interest,_,_,Question.piece,Reply.piece,
       branchesPiece 25126,fun x => congrArg (Option.map Reply.piece) (decidePiece 25126 x)⟩
  | .ownedOrLeased =>
     ⟨"CA:25130@RTC25130.19662",.ownedOrLeased,_,_,Question.rent,Reply.rent,
       branchesRent,fun x => congrArg (Option.map Reply.rent) (decideRent x)⟩
  | .property =>
     ⟨"CA:25129@RTC25129.2000862222",.property,_,_,Question.average,Reply.average,
       branchesAverage,fun x => congrArg (Option.map Reply.average) (decideAverage x)⟩
  | .dates =>
     ⟨"CA:25131@RTC25131.2000862223",.dates,_,_,Question.average,Reply.average,
       branchesAverage,fun x => congrArg (Option.map Reply.average) (decideAverage x)⟩
  | .employed =>
     ⟨"CA:25133@RTC25133.19662",.employed,_,_,Question.pay,Reply.pay,
       branchesPay,fun x => congrArg (Option.map Reply.pay) (decidePay x)⟩
  | .payroll =>
     ⟨"CA:25132@RTC25132.2000862224",.payroll,_,_,Question.employees,Reply.employees,
       branchesEmployees,fun x => congrArg (Option.map Reply.employees) (decideEmployees x)⟩
  | .sales =>
     ⟨"CA:25134@RTC25134.2000862225",.sales,_,_,Question.sales,Reply.sales,
       branchesSales,fun x => congrArg (Option.map Reply.sales) (decideSales x)⟩
  | .sourced =>
     ⟨"CA:25135@RTC25135.20091712",.sourced,_,_,Question.goods,Reply.goods,
       branchesGoods,fun x => congrArg (Option.map Reply.goods) (decideGoods x)⟩
  | .taxBase =>
     ⟨"CA:25128.9@RTC25128.9.20243441",.taxBase,_,_,Question.strip,Reply.strip,
       branchesStrip,fun x => congrArg (Option.map Reply.strip) (decideStrip x)⟩
  | .verification =>
     ⟨"CA:23305e@RTC23305e.202320911",.verification,_,_,Question.standing,Reply.standing,
       branchesStanding,fun x => congrArg (Option.map Reply.standing) (decideStanding x)⟩
  | .evidentiary =>
     ⟨"CA:23305d@RTC23305d.199092616",.evidentiary,_,_,Question.evidence,Reply.evidence,
       branchesEvidence,fun x => congrArg (Option.map Reply.evidence) (decideEvidence x)⟩
  | .limited =>
     ⟨"CA:23305b@RTC23305b.20232099",.limited,_,_,Question.prospects,Reply.prospects,
       branchesProspects,fun x => congrArg (Option.map Reply.prospects) (decideProspects x)⟩
  | .mustRegister =>
     ⟨"CA:23301.6@RTC23301.6.20232094",.mustRegister,_,_,Question.entity,Reply.entity,
       branchesEntity,fun x => congrArg (Option.map Reply.entity) (decideEntity x)⟩
  | .includesLLC =>
     ⟨"CA:23305.5@RTC23305.5.20143254",.includesLLC,_,_,Question.entity,Reply.entity,
       branchesEntity,fun x => congrArg (Option.map Reply.entity) (decideEntity x)⟩
  | .fixtures =>
     ⟨"CA:24323@RTC24323.19908092",.fixtures,_,_,Question.refund,Reply.refund,
       branchesRefund,fun x => congrArg (Option.map Reply.refund) (decideRefund x)⟩
  | .employers =>
     ⟨"CA:24601@RTC24601.2025231109",.employers,_,_,Question.compensation,Reply.compensation,
       branchesCompensation,fun x => congrArg (Option.map Reply.compensation) (decideCompensation x)⟩
  | .acquisitions =>
     ⟨"CA:24611@RTC24611.2000862173",.acquisitions,_,_,Question.esop,Reply.esop,
       branchesEsop,fun x => congrArg (Option.map Reply.esop) (decideEsop x)⟩
  | .twoClauses =>
     ⟨"CA:24612@RTC24612.199269822",.twoClauses,_,_,Question.fund,Reply.fund,
       branchesFund,fun x => congrArg (Option.map Reply.fund) (decideFund x)⟩

variable (sources : GroupFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)
end TaxLaw.CompanyGroupLaw
