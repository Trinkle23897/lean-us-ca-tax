import TaxLaw.API
namespace TaxLaw.Replay
open TaxLaw
set_option maxHeartbeats 2000000
deriving instance DecidableEq for California.Early, California.Allocation, California.CreditUse, California.Itemized, California.StateLine
deriving instance DecidableEq for TaxCode.Individual.Line
deriving instance DecidableEq for ISO.Effects, QSBS.Split, Mortgage.Debts, Mortgage.Interest, Early.Tax, Capital.SalesTotal
deriving instance DecidableEq for HSA.Effects, Giving.Allowed, Giving.Both, Alimony.Effect, Alimony.Both
deriving instance DecidableEq for Personal.Events, Personal.Health, Personal.Audit, Personal.Federal, Personal.Output
deriving instance DecidableEq for ResidencyFlow.Result, ResidencyFlow.Comparison
deriving instance DecidableEq for Home.Taxed, Home.Amounts, PassThrough.Inclusion, Payments.Settlement, Payments.Both, Receipt
deriving instance DecidableEq for Corp.Deducted, Corp.FederalTax, California.Enterprise.CorporateLine, Corp.Both, CompanyHistory.Result
deriving instance DecidableEq for PassThrough.BasisChange, Community.Result, Retail.Duty, California.Property.Bill
deriving instance DecidableEq for Secured.Summary, Realty.Valuation, Realty.Replacement, Realty.SupplementalBill
deriving instance DecidableEq for Wealth.GiftTax, Wealth.EstateTax, Wealth.BasisComparison, Disaster.ReturnResult, Definitions.WithIncome, Taxable.DividendResult,
  Sourced.AllocationTrace, Franchise.Report, Disposition.Outcome, Disposition.SurvivingSale,
  Disposition.HousingReturn, Disposition.Replaced, Returns.DutyReturn, Returns.WithUse, PersonalCredit.Application,
  PersonalCredit.ParentReturn, PersonalCredit.TenantReturn, PersonalCredit.CareReturn, PersonalCredit.CollegeReturn,
  PersonalCredit.EnergyReturn, PersonalCredit.CarReturn, Interest.AutoAllowed, Charity.CompanyReceipt, Loss.Taxed, Loss.CompanyResult,
  Passive.Answer, Dwelling.Taxed, Alt.PersonalMinimum, Alt.TestedBond, Alt.AnnualAccount, Multistate.Income, Remuneration.Result, Listed.Owner, Listed.Effect, Uniform.Report, Cancellation.Total, Education.Benefit, Mutual.Result, Fringe.Effect, Aid.Result, Lender.Result, HealthPay.Award, Savings.Result,
  ExtraPay.Effect, Adjustment.Effect, Medical.SharedReturn, Medical.ArcherReturn, Medical.Costs, Relocate.Both, Machine.FirmResult, Machine.BusinessResult, Research.Result,
  DRD.Result, Severance.Consequences, Overhead.Both, Issue.Effects, Issue.Consequence,
  Reciprocal.Answer, Payout.Pair, Payout.RedemptionResult, Reorg.Two, Reorg.Split, Reorg.Outcome, Reorg.LossOutcome,
  SmallFirm.Combined, FirmPartner.Both, FirmPartner.Paired, TrustIncome.Result, TrustIncome.RemainderResult, TrustIncome.Added,
  Accounts.PaymentReturn, Accounts.Saved, Extraction.Both,
  Incentives.Applied, Incentives.Disability, Incentives.Joint, Incentives.EmploymentResult, Incentives.SingleProject, Marketplace.Covered,
  Funds.Investor, HeldCompany.Assessment, Financial.Paired, Financial.PersonalShare,
  EmployeeStock.Split, EmployeeStock.Executed, Retirement.Posted, Retirement.Notice, Retirement.FinalTransfer, Retirement.RothTax, EmployeePlan.OwnerLoss, EmployeePlan.Statement, InsuranceCases.Answer, RetirementCases.Answer,
  Markets.Trades, Markets.Held, Markets.ConvertTax, Markets.LotYear, Markets.EquityLoss, Markets.SaleTaxes, Markets.DebtTaxes, Markets.QReport, Markets.TradeTax, Markets.ChargeReport, Elections.Averaged, Elections.PlaceReport, Elections.ExitReport, Elections.OceanTax, Elections.EmploymentTax, Withheld.BonusTax, Withheld.Attachments, CapitalCases.Answer, FiscalCases.Answer, WithholdingCases.Answer,
  International.Visits, International.EarnedAndTaxes, International.AllocatedVI, Overseas.ForeignReturn, Payroll.Tracks, Payroll.HomeTax, Payroll.PensionHeld, Payroll.TipAccount, Payroll.Arrears, Payroll.CashFlow, ForeignCases.Answer, OverseasCases.Answer, DeathCases.Answer, PastEstateCases.Answer, EmploymentTaxes.Answer,
  Shops.ReturnTravel, ShopCases.Answer, MerchantCases.Answer, RightsCases.Answer,
  Parcel.PaidHome, DistrictCases.Answer, ExtraCases.Answer, LandCases.Answer, ShareCases.Answer,
  RemedyCases.Answer, CostCases.Answer, AccurateCases.Answer,
  ActorsCases.Answer, TaxReportsCases.Answer, MandateCases.Answer,
  LiabilityCases.Answer, SeizedCases.Answer,
  InformalCases.Answer, RefundableFuelCases.Answer,
  Examination.ImputedReturn, CourtCases.Answer, ExaminationCases.Answer, ProcedureYearCases.Answer,
  DataSharingCases.Answer, CheckoffCases.Answer, AgencyFundsCases.Answer, HealthPlansCases.Answer, ConstructionCases.Answer,
  SpecialTransferCases.Answer, DrinkTaxCases.Answer, AlcoholLawCases.Answer, TobaccoCases.Answer, QuarterCases.Answer,
  ParcelClaimsCases.Answer, CivicPropertyCases.Answer, WelfareLandCases.Answer, EscapeRollCases.Answer,
  RestrictedLandCases.Answer, CountyMarketCases.Answer, AssetSitusCases.Answer, BoardRollCases.Answer, CountyEqualizationCases.Answer,
  BillPaymentCases.Answer, UnsecuredBooksCases.Answer, OwnerRedemptionCases.Answer, DefaultSaleCases.Answer, SaleProceedsCases.Answer,
  SpecialAssets.Paired, ParcelRefundCases.Answer, RollRepairCases.Answer, LevyAuthorityCases.Answer, SpecialAssetsCases.Answer,
  SharedRemediesCases.Answer, ElectronicExciseCases.Answer, ExciseSecurityCases.Answer, ExciseReimbursementCases.Answer,
  LicenseFees.Taxes, ExciseAssessmentCases.Answer, FuelSaleCases.Answer, LicenseFeesCases.Answer, RailcarsCases.Answer, LocalLeviesCases.Answer, CountyDeferralCases.Answer,
  RetailExciseCases.Answer, StampedCases.Answer, StateTradeCases.Answer, UtilitiesCases.Answer, TelephoneCases.Answer, ResourceFeeCases.Answer, EnvironmentalCases.Answer,
  MoveLoss.Result, MoveLossCases.Answer, PriceIndexCases.Answer, ChildRatesCases.Answer,
  PersonalLaw.SurvivorTax, PersonalLaw.DirectTax, PersonalLaw.TransferTax, CountyCharge.Result, CorpContact.Result, PurchaseTax.Filed, PurchaseTax.Merchant, PersonalLawCases.Answer, CountyChargeCases.Answer, CorpContactCases.Answer, PurchaseTaxCases.Answer,
  FilingCreditCases.Answer,
  AccountingYearCases.Answer, QuotedCases.Answer, EnforcementFeeCases.Answer,
  ListsCases.Answer, DineCases.Answer,
  OptionalSales.Return, OptionalSales.Basis, OptionalSales.Account, Tribal.Yield, Coupon.Tax,
  OptionalSalesCases.Answer, TribalCases.Answer, CouponCases.Answer,
  OwnerBill.Result, OwnerBillCases.Answer,
  PteLedger.Assessment, PteLedger.Lot, PteLedger.Movement, PteLedger.Statement, PteLedger.Joint, PteLedger.Combined, PteLedger.Nominal, PteLedger.Action, PteLedgerCases.Answer,
  PriorityCases.Answer,
  SoleTips.Joint, Growers.Joint, SoleTipsCases.Answer, GrowersCases.Answer, TradePartsCases.Answer,
  Conditional.Result, Markets.Fraction, Conditional.TenantResult, Conditional.Exposure, Conditional.Original, Conditional.TransferResult, ConditionalCases.Answer,
  Rebuilding.Filed, Rebuilding.HouseReturn, Rebuilding.LandTax, Rebuilding.DairyResult, RebuildingCases.Answer,
  California.Care, JointCondition.CareOutcome, JointCondition.Claimed3568, JointConditionCases.Answer,
  OrdinaryBase.CalculatedClaims, OrdinaryBase.SchoolYear, OrdinaryBase.LedgerTax,
  OrdinaryBase.DecreeResult, OrdinaryBase.AmendedPair, OrdinaryBaseCases.Answer,
  Norms.Assisted, Norms.InheritedResult, Norms.RoundResult, Norms.CohortReturn, NormsCases.Answer,
  Sections.StockResult, Sections.GiftReturn, Sections.PartialLand, Sections.Fields, Sections.Statement8899, Sections.Filing8282, Sections.Account, SectionsCases.Answer,
  Subclauses.Review, Subclauses.ScopeUse, Subclauses.ReturnR, Subclauses.HomeResult, Subclauses.VeteranReturn, SubclausesCases.Answer,
  LiteralLaw.JudgmentAccount, LiteralLawCases.Answer,
  Taxable.StateReply, Assess.Reply, Assess.CreditReturn, Assess.EmploymentResult, Assess.FiledTitle, AssessCases.Answer,
  EnterpriseLaw.CompanyResult, EnterpriseLawCases.Answer,
  GoodsLaw.Posting, GoodsLaw.Combined, GoodsLawCases.Answer,
  RealLawCases.Answer,
  ParentLawCases.Answer,
  ReceiptsLawCases.Answer,
  ExclusionLaw.ReportedPlacement, ExclusionLawCases.Answer,
  ProtectedLaw.InsurerPaid, ProtectedLaw.ClergyReturn, ProtectedLaw.Retiree, ProtectedLaw.PortfolioTax, ProtectedLawCases.Answer,
  FinancingLaw.Applied25, FinancingLaw.OccupiedIssue, FinancingLaw.Sponsor, FinancingLawCases.Answer,
  BondLaw.HolderReturn, BondLaw.BankTaxes, BondLaw.ReviewedHolder, BondLawCases.Answer,
  DamageLaw.OwnerStock, DamageLaw.JustDebts, DamageLaw.RecoveryReturn, DamageLawCases.Answer,
  CarryLaw.StockBooks, CarryLaw.ShareResult, CarryLaw.BothLosses, CarryLawCases.Answer,
  BarrierLaw.LandlordYear,BarrierLaw.PartnerResult,BarrierLaw.CompanyRentalYear, BarrierLawCases.Answer,
  SubSLaw.TwoFilers, SubSLawCases.Answer,
  MembersLaw.EntityBook, MembersLaw.SeparateReturn, MembersLaw.FamilyOfReturns, MembersLawCases.Answer,
  PropertyPartnerLaw.TwoSales, PropertyPartnerLawCases.Answer,
  AssetCharacterLaw.Return, AssetCharacterLawCases.Answer,
  StockExclusionLaw.SaleReturn, StockExclusionLaw.Rolled, StockExclusionLaw.Shifted, StockExclusionLawCases.Answer,
  ExchangeGainLaw.Outcome, ExchangeGainLaw.StockTransfer, ExchangeGainLawCases.Answer,
  ReplacementLaw.AccountTax, ReplacementLaw.CorporateTax, ReplacementLawCases.Answer,
  ConstructionLaw.WagesCarry, ConstructionLaw.LandReturn, ConstructionLaw.PaidOnShare, ConstructionLawCases.Answer,
  DefinitionLaw.Returns8853, DefinitionLaw.TaxedHolder, DefinitionLawCases.Answer,
  MinimumLaw.CompanyAfter, MinimumLawCases.Answer,
  RetirementLaw.RecipientTax, RetirementLaw.QCDReturn, RetirementLaw.SponsorResult, RetirementLawCases.Answer,
  FiduciaryLaw.BothReturns, FiduciaryLaw.OwnerBills, FiduciaryLawCases.Answer,
  ExpenseLaw.BusinessCredit, ExpenseLaw.AnnualBusiness, ExpenseLaw.BusinessReport, ExpenseLaw.ResearchOwner, ExpenseLawCases.Answer,
  AnnualTaxLaw.CitedYear, AnnualTaxLawCases.Answer,
  StateCreditLaw.RentedReturns, StateCreditLaw.RestoredForms, StateCreditLaw.ProductionForms, StateCreditLawCases.Answer,
  CompanyGroupLawCases.Answer,
  EntityIncomeLaw.TwoReturns, EntityIncomeLawCases.Answer,
  RetailTransactionsLaw.CheckoutResult, RetailTransactionsLawCases.Answer, API.TopicResult, API.Answer

/-- The checked equality entails a successful result, never a hidden error. -/
theorem success {x : API.Request} {r : API.Answer}
    (proof : (API.evaluate x).toOption = some r) : API.evaluate x = .ok r := by
  cases h : API.evaluate x <;> simp_all [Except.toOption]

end TaxLaw.Replay
