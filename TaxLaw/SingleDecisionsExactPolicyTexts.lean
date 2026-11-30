import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsExactPolicyLaw
open Lean

inductive Code where
  | scope6051
  | scope6201
  | scope6091
  | scope6241
  | scope60
  | scope6092
  | scope6093
  | scope6242
  | scope6243
  | scope6401
  | scope17062_3
  | scope17062_5
  | scope17083
  | scope17131_5
  | scope17139_6
  | scope17149_2
  | scope17201_6
  | scope17215_1
  | scope17250_2
  | scope17275_2
  | scope17553
  | scope17732
  | scope17734_6
  | scope17760
  | scope17856
  | scope17857
  | scope18038
  | scope18045
  | scope23456_5
  | scope24343_7
  | scope24661_6
  | scope24873
  | scope24954_1
  | scope17020_13
  | scope17020_7
  | scope17020_8
  | scope17021_5
  | scope17062_1
  | scope17071
  | scope17074
  | scope17075
  | scope17081
  | scope17131
  | scope17671
  | scope17851
  | scope18031
  | scope18151
  | scope23046
  | scope23047
  | scope23049
  | scope23800
  | scope24329
  | scope24355
  | scope24369
  | scope24379
  | scope24424
  | scope24427
  | scope24429
  | scope24437
  | scope24443
  | scope24661
  | scope24681
  | scope24682
  | scope24689
  | scope24726
  | scope24941
  | scope24950
  | scope24951
  | scope24966_1
  | scope24966_2
  | scope24990
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .scope6051 => "6051"
  | .scope6201 => "6201"
  | .scope6091 => "6091"
  | .scope6241 => "6241"
  | .scope60 => "60"
  | .scope6092 => "6092"
  | .scope6093 => "6093"
  | .scope6242 => "6242"
  | .scope6243 => "6243"
  | .scope6401 => "6401"
  | .scope17062_3 => "17062.3"
  | .scope17062_5 => "17062.5"
  | .scope17083 => "17083"
  | .scope17131_5 => "17131.5"
  | .scope17139_6 => "17139.6"
  | .scope17149_2 => "17149.2"
  | .scope17201_6 => "17201.6"
  | .scope17215_1 => "17215.1"
  | .scope17250_2 => "17250.2"
  | .scope17275_2 => "17275.2"
  | .scope17553 => "17553"
  | .scope17732 => "17732"
  | .scope17734_6 => "17734.6"
  | .scope17760 => "17760"
  | .scope17856 => "17856"
  | .scope17857 => "17857"
  | .scope18038 => "18038"
  | .scope18045 => "18045"
  | .scope23456_5 => "23456.5"
  | .scope24343_7 => "24343.7"
  | .scope24661_6 => "24661.6"
  | .scope24873 => "24873"
  | .scope24954_1 => "24954.1"
  | .scope17020_13 => "17020.13"
  | .scope17020_7 => "17020.7"
  | .scope17020_8 => "17020.8"
  | .scope17021_5 => "17021.5"
  | .scope17062_1 => "17062.1"
  | .scope17071 => "17071"
  | .scope17074 => "17074"
  | .scope17075 => "17075"
  | .scope17081 => "17081"
  | .scope17131 => "17131"
  | .scope17671 => "17671"
  | .scope17851 => "17851"
  | .scope18031 => "18031"
  | .scope18151 => "18151"
  | .scope23046 => "23046"
  | .scope23047 => "23047"
  | .scope23049 => "23049"
  | .scope23800 => "23800"
  | .scope24329 => "24329"
  | .scope24355 => "24355"
  | .scope24369 => "24369"
  | .scope24379 => "24379"
  | .scope24424 => "24424"
  | .scope24427 => "24427"
  | .scope24429 => "24429"
  | .scope24437 => "24437"
  | .scope24443 => "24443"
  | .scope24661 => "24661"
  | .scope24681 => "24681"
  | .scope24682 => "24682"
  | .scope24689 => "24689"
  | .scope24726 => "24726"
  | .scope24941 => "24941"
  | .scope24950 => "24950"
  | .scope24951 => "24951"
  | .scope24966_1 => "24966.1"
  | .scope24966_2 => "24966.2"
  | .scope24990 => "24990"

def Code.words : Code → List String
  -- CA:6051@RTC6051.19911172
  | .scope6051 =>
    ["For the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 21/2 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on or after August 1, 1933, and to and including June 30, 1935, and at the rate of 3 percent thereafter, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter."]
  -- CA:6201@RTC6201.19911175
  | .scope6201 =>
    ["An excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on or after July 1, 1935, for storage, use, or other consumption in this state at the rate of 3 percent of the sales price of the property, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter."]
  -- CA:6091@RTC6091.194136
  | .scope6091 =>
    ["For the purpose of the proper administration of this part and to prevent evasion of the sales tax it shall be presumed that all gross receipts are subject to the tax until the contrary is established. The burden of proving that a sale of tangible personal property is not a sale at retail is upon the person who makes the sale unless he takes from the purchaser a certificate to the effect that the property is purchased for resale."]
  -- CA:6241@RTC6241.194136
  | .scope6241 =>
    ["For the purpose of the proper administration of this part and to prevent evasion of the use tax and the duty to collect the use tax, it shall be presumed that tangible personal property sold by any person for delivery in this State is sold for storage, use, or other consumption in this State until the contrary is established. The burden of proving the contrary is upon the person who makes the sale unless he takes from the purchaser a certificate to the effect that the property is purchased for resale."]
  -- CA:60@RTC60.1979242
  | .scope60 =>
    ["A “change in ownership” means a transfer of a present interest in real property, including the beneficial use thereof, the value of which is substantially equal to the value of the fee interest."]
  -- CA:6092@RTC6092.19662
  | .scope6092 =>
    ["The certificate relieves the seller from liability for sales tax only if taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for in Article 2 (commencing with Section 6066) of this chapter."]
  -- CA:6093@RTC6093.194136
  | .scope6093 =>
    ["The certificate shall be signed by and bear the name and address of the purchaser, shall indicate the number of the permit issued to the purchaser, and shall indicate the general character of the tangible personal property sold by the purchaser in the regular course of business. The certificate shall be substantially in such form as the board may prescribe."]
  -- CA:6242@RTC6242.19662
  | .scope6242 =>
    ["The certificate relieves the person selling the property from the duty of collecting the use tax only if taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for by Article 2 (commencing with Section 6066) of Chapter 2 of this part."]
  -- CA:6243@RTC6243.194136
  | .scope6243 =>
    ["The certificate shall be signed by and bear the name and address of the purchaser, shall indicate the number of the permit issued to the purchaser, and shall indicate the general character of the tangible personal property sold by the purchaser in the regular course of business. The certificate shall be substantially in such form as the board may prescribe."]
  -- CA:6401@RTC6401.19781211
  | .scope6401 =>
    ["The storage, use, or other consumption in this state of property, the gross receipts from the sale of which the purchaser establishes to the satisfaction of the board were included in the measure of the sales tax, is exempted from the use tax; provided, however, that this exemption does not extend to the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease."]
  -- CA:17062.3@RTC17062.3.20252319
  | .scope17062_3 =>
    ["Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply."]
  -- CA:17062.5@RTC17062.5.199832215
  | .scope17062_5 =>
    ["Section 55(b)(3) of the Internal Revenue Code, relating to maximum rate of tax on net capital gain of noncorporate taxpayers, shall not apply."]
  -- CA:17083@RTC17083.199998714
  | .scope17083 =>
    ["Section 85 of the Internal Revenue Code, relating to unemployment compensation, shall not apply."]
  -- CA:17131.5@RTC17131.5.20056917.6
  | .scope17131_5 =>
    ["Section 125(d)(2)(D) of the Internal Revenue Code, relating to the exception for health savings accounts, shall not apply."]
  -- CA:17139.6@RTC17139.6.200569112
  | .scope17139_6 =>
    ["Section 139A of the Internal Revenue Code, relating to federal subsidies for prescription drug plans, shall not apply."]
  -- CA:17149.2@RTC17149.2.202523123
  | .scope17149_2 =>
    ["Section 132(g)(2) of the Internal Revenue Code, relating to qualified moving expense reimbursement suspension for taxable years 2018 to 2025, shall not apply."]
  -- CA:17201.6@RTC17201.6.202523129
  | .scope17201_6 =>
    ["Section 199A of the Internal Revenue Code, relating to qualified business income, shall not apply."]
  -- CA:17215.1@RTC17215.1.200569126.5
  | .scope17215_1 =>
    ["Section 220(f)(5) of the Internal Revenue Code, relating to rollover contributions, shall not apply."]
  -- CA:17250.2@RTC17250.2.202523138
  | .scope17250_2 =>
    ["Section 170(p) of the Internal Revenue Code, relating to special rule for taxpayers who do not elect to itemize deductions, shall not apply."]
  -- CA:17275.2@RTC17275.2.20101425
  | .scope17275_2 =>
    ["Section 170(e)(3)(C) of the Internal Revenue Code, relating to special rule for contributions of food inventory, shall not apply."]
  -- CA:17553@RTC17553.199998740
  | .scope17553 =>
    ["Section 454(c) of the Internal Revenue Code, relating to matured United States Savings Bonds, shall not apply."]
  -- CA:17732@RTC17732.199998746
  | .scope17732 =>
    ["Section 642(b) of the Internal Revenue Code, relating to deduction for personal exemption, shall not apply."]
  -- CA:17734.6@RTC17734.6.200569137.6
  | .scope17734_6 =>
    ["Section 646 of the Internal Revenue Code, relating to tax treatment of electing Alaska Native Settlement Trusts, shall not apply."]
  -- CA:17760@RTC17760.200569138
  | .scope17760 =>
    ["Section 684 of the Internal Revenue Code, relating to recognition of gain on certain transfers to certain foreign trusts and estates, shall not apply."]
  -- CA:17856@RTC17856.200318514
  | .scope17856 =>
    ["Section 751(d)(3) of the Internal Revenue Code, relating to appreciated inventory items subject to tax as a gain on foreign investment company stock, does not apply."]
  -- CA:17857@RTC17857.199998750
  | .scope17857 =>
    ["Section 751(e) of the Internal Revenue Code, relating to the limitation on tax attributable to deemed sales of Section 1248 stock, shall not apply."]
  -- CA:18038@RTC18038.200318520
  | .scope18038 =>
    ["Section 1040 of the Internal Revenue Code, relating to transfer of certain real property, does not apply."]
  -- CA:18045@RTC18045.202523161
  | .scope18045 =>
    ["Section 1061 of the Internal Revenue Code, relating to partnership interests held in connection with performance of services, shall not apply."]
  -- CA:23456.5@RTC23456.5.202523182
  | .scope23456_5 =>
    ["Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply."]
  -- CA:24343.7@RTC24343.7.20023548
  | .scope24343_7 =>
    ["Section 162(k)(2)(A)(ii) of the Internal Revenue Code shall not apply."]
  -- CA:24661.6@RTC24661.6.2025231112
  | .scope24661_6 =>
    ["Section 451(k) of the Internal Revenue Code, relating to special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy, shall not apply."]
  -- CA:24873@RTC24873.199269826
  | .scope24873 =>
    ["Section 860F(a) of the Internal Revenue Code, relating to the 100 percent tax on prohibited transactions, shall not apply."]
  -- CA:24954.1@RTC24954.1.1998322101
  | .scope24954_1 =>
    ["Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply."]
  -- CA:17020.13@RTC17020.13.19938776
  | .scope17020_13 =>
    ["Section 7701(k) of the Internal Revenue Code, relating to treatment of certain amounts paid to charity, shall apply, except as otherwise provided."]
  -- CA:17020.7@RTC17020.7.19938772
  | .scope17020_7 =>
    ["Section 7701(a)(46) of the Internal Revenue Code, relating to determination of whether there is a collective bargaining agreement, shall apply, except as otherwise provided."]
  -- CA:17020.8@RTC17020.8.19938773
  | .scope17020_8 =>
    ["Section 7701(e) of the Internal Revenue Code, relating to treatment of certain contracts for providing services, etc., shall apply, except as otherwise provided."]
  -- CA:17021.5@RTC17021.5.19938777
  | .scope17021_5 =>
    ["Section 7703 of the Internal Revenue Code, relating to determination of marital status, shall apply, except as otherwise provided."]
  -- CA:17062.1@RTC17062.1.20252316
  | .scope17062_1 =>
    ["For the purposes of this chapter, Part VI of Subchapter A of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to alternative minimum tax, as it read on January 1, 2015, shall apply, except as otherwise provided."]
  -- CA:17071@RTC17071.19999877
  | .scope17071 =>
    ["Section 61 of the Internal Revenue Code, relating to gross income defined, shall apply, except as otherwise provided."]
  -- CA:17074@RTC17074.19999879
  | .scope17074 =>
    ["Section 64 of the Internal Revenue Code, relating to ordinary income defined, shall apply, except as otherwise provided."]
  -- CA:17075@RTC17075.199998710
  | .scope17075 =>
    ["Section 65 of the Internal Revenue Code, relating to ordinary loss defined, shall apply, except as otherwise provided."]
  -- CA:17081@RTC17081.19938735
  | .scope17081 =>
    ["Part II of Subchapter B of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to items that are specifically included in gross income, shall apply, except as otherwise provided."]
  -- CA:17131@RTC17131.20056917
  | .scope17131 =>
    ["Part III of Subchapter B of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to items that are specifically excluded from gross income, shall apply, except as otherwise provided."]
  -- CA:17671@RTC17671.199998745
  | .scope17671 =>
    ["Section 584 of the Internal Revenue Code, relating to common trust funds, shall apply, except as otherwise provided."]
  -- CA:17851@RTC17851.199998747
  | .scope17851 =>
    ["Subchapter K of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to partners and partnerships, shall apply, except as otherwise provided."]
  -- CA:18031@RTC18031.199387327
  | .scope18031 =>
    ["Subchapter O of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to gain or loss on disposition of property, shall apply, except as otherwise provided."]
  -- CA:18151@RTC18151.199387329
  | .scope18151 =>
    ["Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to capital gains and losses, shall apply, except as otherwise provided."]
  -- CA:23046@RTC23046.199387734
  | .scope23046 =>
    ["Section 7701(a)(46) of the Internal Revenue Code, relating to determination of whether there is a collective bargaining agreement, shall apply, except as otherwise provided."]
  -- CA:23047@RTC23047.199387735
  | .scope23047 =>
    ["Section 7701(e) of the Internal Revenue Code, relating to treatment of certain contracts for providing services, etc., shall apply, except as otherwise provided."]
  -- CA:23049@RTC23049.199387736
  | .scope23049 =>
    ["Section 7701(h) of the Internal Revenue Code, relating to motor vehicle operating leases, shall apply, except as otherwise provided."]
  -- CA:23800@RTC23800.20032684
  | .scope23800 =>
    ["Subchapter S of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to the tax treatment of “S corporations” and their shareholders, shall apply, except as otherwise provided."]
  -- CA:24329@RTC24329.20101466
  | .scope24329 =>
    ["Section 139 of the Internal Revenue Code, relating to disaster relief payments, shall apply, except as otherwise provided."]
  -- CA:24355@RTC24355.199761183
  | .scope24355 =>
    ["Section 167(f) of the Internal Revenue Code, relating to treatment of property excluded from Section 197, shall apply, except as otherwise provided."]
  -- CA:24369@RTC24369.199387749
  | .scope24369 =>
    ["Section 175 of the Internal Revenue Code, relating to soil and water conservation expenditures, shall apply, except as otherwise provided."]
  -- CA:24379@RTC24379.199387752
  | .scope24379 =>
    ["Section 83 of the Internal Revenue Code, relating to property transferred in connection with performance of services, shall apply, except as otherwise provided."]
  -- CA:24424@RTC24424.20023552
  | .scope24424 =>
    ["Section 264 of the Internal Revenue Code, relating to certain amounts paid in connection with insurance contracts, shall apply, except as otherwise provided."]
  -- CA:24427@RTC24427.201535932
  | .scope24427 =>
    ["Section 267 of the Internal Revenue Code, relating to losses, expenses, and interest with respect to transactions between related taxpayers, shall apply, except as otherwise provided."]
  -- CA:24429@RTC24429.199761189
  | .scope24429 =>
    ["Section 276 of the Internal Revenue Code, relating to certain indirect contributions to political parties, shall apply, except as otherwise provided."]
  -- CA:24437@RTC24437.199387758
  | .scope24437 =>
    ["Section 277 of the Internal Revenue Code, relating to deductions incurred by certain membership organizations in transactions with members, shall apply, except as otherwise provided."]
  -- CA:24443@RTC24443.20023553
  | .scope24443 =>
    ["Section 274 of the Internal Revenue Code, relating to the disallowance of certain entertainment, gift, travel, etc., expenses, shall apply, except as otherwise provided."]
  -- CA:24661@RTC24661.1994124366
  | .scope24661 =>
    ["Section 451 of the Internal Revenue Code, relating to the general rule for taxable year of inclusion, shall apply, except as otherwise provided."]
  -- CA:24681@RTC24681.199387768
  | .scope24681 =>
    ["Section 461 of the Internal Revenue Code, relating to the general rule for taxable year of deduction, shall apply, except as otherwise provided."]
  -- CA:24682@RTC24682.199387769
  | .scope24682 =>
    ["Section 464 of the Internal Revenue Code, relating to limitations on deductions for certain farming expenses, shall apply, except as otherwise provided."]
  -- CA:24689@RTC24689.199387771
  | .scope24689 =>
    ["Section 468 of the Internal Revenue Code, relating to special rules for mining and solid waste reclamation and closing costs, shall apply, except as otherwise provided."]
  -- CA:24726@RTC24726.199387777
  | .scope24726 =>
    ["Section 483 of the Internal Revenue Code, relating to interest on certain deferred payments, shall apply, except as otherwise provided."]
  -- CA:24941@RTC24941.199387781
  | .scope24941 =>
    ["Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, shall apply, except as otherwise provided."]
  -- CA:24950@RTC24950.199387782
  | .scope24950 =>
    ["Section 1035 of the Internal Revenue Code, relating to certain exchanges of insurance policies, shall apply, except as otherwise provided."]
  -- CA:24951@RTC24951.199387783
  | .scope24951 =>
    ["Section 1036 of the Internal Revenue Code, relating to stock for stock of same corporation, shall apply, except as otherwise provided."]
  -- CA:24966.1@RTC24966.1.199387785
  | .scope24966_1 =>
    ["Section 1059A of the Internal Revenue Code, relating to limitation on taxpayer’s basis or inventory cost in property imported from related persons, shall apply, except as otherwise provided."]
  -- CA:24966.2@RTC24966.2.199387786
  | .scope24966_2 =>
    ["Section 1060 of the Internal Revenue Code, relating to special allocation rules for certain asset acquisitions, shall apply, except as otherwise provided."]
  -- CA:24990@RTC24990.199387347
  | .scope24990 =>
    ["Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to capital gains and losses, shall apply, except as otherwise provided."]
end TaxLaw.SingleDecisionsExactPolicyLaw
