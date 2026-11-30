import TaxLaw.StatuteResult
import California.Income
import TaxLaw.AircraftRoll
import TaxLaw.AllowanceLimits
import TaxLaw.AnnualGeneration
import TaxLaw.AnnualPeriod
import TaxLaw.AssessmentJudgment
import TaxLaw.AssessmentPriorities
import TaxLaw.AssetRules
import TaxLaw.AtRisk
import TaxLaw.BaseYear
import TaxLaw.BeverageSales
import TaxLaw.BeverageSurtax
import TaxLaw.BoardEscape
import TaxLaw.BoardPetition
import TaxLaw.BoardProperty
import TaxLaw.BondObligations
import TaxLaw.BusinessExpenses
import TaxLaw.CarrierLate
import TaxLaw.CarrierScope
import TaxLaw.CellarTax
import TaxLaw.Collection
import TaxLaw.CommunityExclusions
import TaxLaw.CompulsoryTransfers
import TaxLaw.Conversion
import TaxLaw.ConversionRules
import TaxLaw.CorporateRiskActivity
import TaxLaw.CourtProceeding
import TaxLaw.CoveredCalls
import TaxLaw.DeductionOrder
import TaxLaw.Dependents
import TaxLaw.DescriptionOrder
import TaxLaw.DisallowedRental
import TaxLaw.DispositionBasis
import TaxLaw.DistrictAction
import TaxLaw.DomicileElection
import TaxLaw.DomicilePanel
import TaxLaw.EducationFunds
import TaxLaw.ElectricUse
import TaxLaw.EmployeeOwnership
import TaxLaw.EmployerRecords
import TaxLaw.Entertainment
import TaxLaw.EquipmentRecovery
import TaxLaw.EscapeValue
import TaxLaw.EstateAdministration
import TaxLaw.ExciseWaivers
import TaxLaw.ExemptKinds
import TaxLaw.ExemptionAudits
import TaxLaw.FailureToPay
import TaxLaw.FamilyBenefits
import TaxLaw.FlightAndStorage
import TaxLaw.FoundationSpending
import TaxLaw.FuelClassification
import TaxLaw.FuelNetwork
import TaxLaw.FuelPermit
import TaxLaw.FuelRecords
import TaxLaw.HearingOfficer
import TaxLaw.IncomeDisbursements
import TaxLaw.IncomeSitus
import TaxLaw.IndividualRules
import TaxLaw.InterstateBoard
import TaxLaw.Kin
import TaxLaw.LastEqualized
import TaxLaw.Leases
import TaxLaw.LegacyAssess
import TaxLaw.LegacyCourt
import TaxLaw.LegacyFiling
import TaxLaw.LegacyRefund
import TaxLaw.LevyProceeds
import TaxLaw.LienDateValues
import TaxLaw.MarineYears
import TaxLaw.MobileHomes
import TaxLaw.NatureOfConversion
import TaxLaw.OffsettingPositions
import TaxLaw.OilAccounts
import TaxLaw.OpeningBusiness
import TaxLaw.OperationControls
import TaxLaw.PartBasis
import TaxLaw.PartContinuity
import TaxLaw.PartEntities
import TaxLaw.PassiveRules
import TaxLaw.PastOwner
import TaxLaw.PensionWithholding
import TaxLaw.PlaneTax
import TaxLaw.PortAssessment
import TaxLaw.ProfessionalConsumer
import TaxLaw.ProgramPurchase
import TaxLaw.ProhibitedPlan
import TaxLaw.PropertyRefundSuit
import TaxLaw.QuarterReceipts
import TaxLaw.RackLiability
import TaxLaw.RailRoll
import TaxLaw.RefinersAndNewOwners
import TaxLaw.Refunds
import TaxLaw.Registration
import TaxLaw.RegulatoryFunds
import TaxLaw.ReplicatedTax
import TaxLaw.ReportingCharges
import TaxLaw.RetailObjects
import TaxLaw.RetailSupply
import TaxLaw.RetirementIncome
import TaxLaw.ReturnConfidentiality
import TaxLaw.RevisedStateCredit
import TaxLaw.RiskCompany
import TaxLaw.SaleAgreement
import TaxLaw.SaleOrLaterTransfer
import TaxLaw.SelectedStateBasis
import TaxLaw.SourceDeductions
import TaxLaw.StateBequests
import TaxLaw.StateCompromise
import TaxLaw.StateGains
import TaxLaw.StatementYear
import TaxLaw.Straddles
import TaxLaw.TaxDelivery
import TaxLaw.TieOfClaims
import TaxLaw.TiesToEarlierLaw
import TaxLaw.TimberYield
import TaxLaw.TransferRights
import TaxLaw.Transport
import TaxLaw.TravelAndAwards
import TaxLaw.TrustDeposits
import TaxLaw.UnpaidCollateral
import TaxLaw.UntaxedTransfers
import TaxLaw.UsePermit
import TaxLaw.VehicleUse
import TaxLaw.VolumeReports
import TaxLaw.Wealth
import TaxLaw.WhichBasisCarries
import TaxLaw.Wildfire
import TaxLaw.WineStatus

/-! Encodings for the original statutory fact and result types. -/

namespace TaxLaw.Replay
deriving instance DecidableEq for Markets.Fraction, Payroll.PensionHeld, Payroll.Arrears
end TaxLaw.Replay

deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Accounts.Change
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.AlcoholLaw.Appraisal
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.AlcoholLaw.Duty
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.AlcoholLaw.Transfer
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.AlcoholLaw.Vinegar
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.AlcoholLaw.WineBond
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Alt.Accrual
deriving instance Lean.ToJson, Repr for TaxLaw.Assets.HoldingEffect
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Assets.Paired
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Assets.Provisions
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Assets.Wash
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.BaseYear.Change
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.BoardRoll.RollKind
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.CharityDuty.Hospital
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Conform.BasisFacts
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Conform.Investment
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Conform.CompanySource
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Conform.MortgagePool
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Conform.Motor
deriving instance DecidableEq for TaxLaw.Conform.PriorItem
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Conform.Savings
deriving instance Lean.FromJson for TaxLaw.Disaster.Authority
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.Disposition.AdjustmentBasis
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.Disposition.RiskResult
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.Disposition.CompanyTrade
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.Disposition.ConversionAnswer
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.NoticeInterval
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.Inside
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.ReplacementBasis
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.ConversionInquiry
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.Disposition.PlanAnswer
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.PlanQuestion
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.Price
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.RiskQuestion
deriving instance Lean.FromJson for TaxLaw.Wealth.Basis
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.Sale
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Disposition.WashOrStraddle
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.DrinkTaxes.Bonds
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.DrinkTaxes.Report
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.DrinkTaxes.Sale
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.DueProcess.Attachment
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.DueProcess.Costs
deriving instance Lean.ToJson for TaxLaw.Environmental.Account
deriving instance Lean.ToJson, Repr for TaxLaw.EscapeRoll.Recipient
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Charge
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Commute
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Fee
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Gambling
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Recipient
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Obligation
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Regulated
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Expense.Services
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Access
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Backup
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.BusUse
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Collection
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Importer
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.JetUser
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Refusal
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Roles
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.FuelSale.Station
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.HealthPay.Payment
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Improvement.Circulation
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Improvement.Intangible
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Improvement.Lease
deriving instance Lean.FromJson for TaxLaw.Insurers.Office
deriving instance DecidableEq for TaxLaw.Insurers.Port
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.Leases.Character
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.CivilMatter
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Compel
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Correction
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.NewTax
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Parties
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Passage
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Place
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Secret
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Legacy.Standing
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Levy.Item
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Overhead.Invoice
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.ParcelClaims.County
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.ParcelClaims.AuditFacts
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Passive.Owner
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Passive.RiskSubject
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Payroll.Lapse
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Pension.Extra
deriving instance DecidableEq, Lean.ToJson, Repr for TaxLaw.PersonalCredit.DependencyAnswer
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.PersonalCredit.DependencyQuery
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Preparers.Failure
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Preparers.Promoted
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Procedure.AnnualStatement
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Procedure.Enforcement
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Procedure.Judgment
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Procedure.JudgmentInterest
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Procedure.Partial
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Procedure.Recourse
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Proceedings.CourtFee
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Proceedings.GovernmentSuit
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Proceedings.Unlawful
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Proceedings.Withholder
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Reciprocal.Recovery
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Redress.Automobile
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Registration.Use
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Activity
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Provider
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Supply
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Encounter
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Person
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Streamlined
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Shops.Utility
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Sourced.Columns
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.SpecialExcise.Tire
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.TaxExempt.FundDisclosure
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.TaxExempt.Levy
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.TaxExempt.Mutual
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.TaxableYear.PaymentSource
deriving instance Lean.ToJson, Repr for TaxLaw.TaxableYear.Routed
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.TraderRights.Uncollected
deriving instance Lean.FromJson, Lean.ToJson, Repr for TaxLaw.Weather.Supplemental
