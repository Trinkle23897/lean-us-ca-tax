import TaxLaw.Exclusion
open TaxLaw.Exclusion
namespace Negatives
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
def e0 : Quoted :=
  ⟨⟨"US:1/j/3/B/iii", "791665bca0e1ca77927bfbac892de9931d5f3fe4963600301439f311d6d56fb5"⟩,
   ⟨"US:1/f/8", "a3b996ce67df1514513d5e63db68765231bfc0f0c90fda8e175d6d25f5fcf1c4"⟩,
   "subsection (f)(8) shall not apply.",
   ⟨.inl ⟨"1", [⟨"subsection", "j"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"1", [⟨"subsection", "f"⟩, ⟨"paragraph", "8"⟩]⟩, .relative "subsection" false false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e1 : Quoted :=
  ⟨⟨"US:1/j/6", "372259ebee901806cf61f0cbc8075a69e8bfdb6a299ff39921616e641a3ba1f9"⟩,
   ⟨"US:15", "7d5520e87c623bc0127f9ca07f03eba36643478417aea492b302612e14c28e23"⟩,
   "Section 15 shall not apply to any change in a rate of tax by reason of this subsection.",
   ⟨.inl ⟨"1", [⟨"subsection", "j"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"15", []⟩, .named true "", "to any change in a rate of tax by reason of this subsection", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e2 : Quoted :=
  ⟨⟨"US:24/d/3", "d7d70e533be83a6129dcf9562252fc2603ea87223c38cbff3272f0f4b5327df1"⟩,
   ⟨"US:24/d/1", "bbc47c52104f149a658863e82bc45812b240209dd17449c34769e6fd7b05c6fc"⟩,
   "Paragraph (1) shall not apply to any taxpayer for any taxable year if such taxpayer elects to exclude any amount from gross income under section 911 for such taxable year.",
   ⟨.inl ⟨"24", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"24", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any taxpayer for any taxable year if such taxpayer elects to exclude any amount from gross income under section 911 for such taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e3 : Quoted :=
  ⟨⟨"US:24/h/4/B", "554e5f4569ead57a859e5f4280893e897b531ef16b7b5856dfd603b07970cb51"⟩,
   ⟨"US:24/h/4/A", "e7e0853e8d515178712653928e81ffbeb78372fdbc3114646169d43f5a88e89e"⟩,
   "Subparagraph (A) shall not apply with respect to any individual who would not be a dependent if subparagraph (A) of section 152(b)(3) were applied without regard to all that follows “resident of the United States”.",
   ⟨.inl ⟨"24", [⟨"subsection", "h"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"24", [⟨"subsection", "h"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any individual who would not be a dependent if subparagraph (A) of section 152(b)(3) were applied without regard to all that follows “resident of the United States”", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e4 : Quoted :=
  ⟨⟨"US:24/k/3/B", "2f483cd31584a4b86c257527e703e7c16708fe890876a39b9e98e8eb8b62600c"⟩,
   ⟨"US:24/k/3/A", "35a8522aa656daf5417760280a8f73f66b64b0d7841f06ea1acd7e4df3fadf12"⟩,
   "Subparagraph (A) shall not apply unless American Samoa has a plan, which has been approved by the Secretary, under which American Samoa will promptly distribute such payments to its residents.",
   ⟨.inl ⟨"24", [⟨"subsection", "k"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"24", [⟨"subsection", "k"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "", "American Samoa has a plan, which has been approved by the Secretary, under which American Samoa will promptly distribute such payments to its residents"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e5 : Quoted :=
  ⟨⟨"US:32/n/4/B", "45f5541e8db593aafd647a00fb0d48c4192e3285c30b1a175c2148e25cfd9d6a"⟩,
   ⟨"US:32/j", "9e4601f0c5dfea059184f5a856149c5368ad918cd8b809fccb4479af48f8f99c"⟩,
   "Subsection (j) shall not apply to any dollar amount specified in this paragraph.",
   ⟨.inl ⟨"32", [⟨"subsection", "n"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"32", [⟨"subsection", "j"⟩]⟩, .relative "subsection" true false, "to any dollar amount specified in this paragraph", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e6 : Quoted :=
  ⟨⟨"US:36/f/2/B", "8bac0724d8dc9a489254985abde12f877149045ee11c94df2e46ad432149a1be"⟩,
   ⟨"US:36/f/1", "862629082674b2efd2230ce39fbffd8bfde6e75d2f0cfb8124b8f8d49a5a3b59"⟩,
   "paragraph (1) shall not apply with respect to such credit for such taxable year or any subsequent taxable year.",
   ⟨.inl ⟨"36", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"36", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" false false, "with respect to such credit for such taxable year or any subsequent taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e7 : Quoted :=
  ⟨⟨"US:40/e/3", "5c326bf32f6c69bcfb232921c82a222282f33de1c09e297b6624dd5c7e3a677f"⟩,
   ⟨"US:40/e/1", "e2a0332d5aebe5466b308ec43e5f856b8dac138c72ac7ca6bda130657e7f598c"⟩,
   "Paragraph (1) shall not apply to the portion of the credit allowed under this section by reason of subsection (a)(4).",
   ⟨.inl ⟨"40", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"40", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the portion of the credit allowed under this section by reason of subsection (a)(4)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e8 : Quoted :=
  ⟨⟨"US:40A/f/2", "04e3732bc996dbdd1eb8983f97fa8943c4778296a3125d374b799aab66d40f2b"⟩,
   ⟨"US:40A/b/4", "c05b113dc23b60bae8133ed0bf77737a3aa0f082c87b0f28313dc83dcc392cf6"⟩,
   "Subsection (b)(4) shall not apply with respect to renewable diesel.",
   ⟨.inl ⟨"40A", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"40A", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "subsection" true false, "with respect to renewable diesel", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e9 : Quoted :=
  ⟨⟨"US:42/d/6/A", "51ac964c345486647fac980999e6d4e5ced93db6f7c8f138106be03c3e3d062a"⟩,
   ⟨"US:42/d/2/B/ii", "f9cecd5a25d0bafaa111276f0dc995c007121707acca73fad66e836560b29736"⟩,
   "Paragraph (2)(B)(ii) shall not apply to any federally- or State-assisted building.",
   ⟨.inl ⟨"42", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"42", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, .relative "paragraph" true false, "to any federally- or State-assisted building", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e10 : Quoted :=
  ⟨⟨"US:42/i/3/E/i", "f64caea8ea7516eb4cad72ea69b9902ea783b022ddf5d7019146a16ef45e87c8"⟩,
   ⟨"US:42/i/3/C", "f068c730615472bbdce63505321e54ebbcbda4750d5791ac02ffd29477c64f07"⟩,
   "Subparagraph (C) shall not apply to the acquisition or rehabilitation of a building pursuant to a development plan of action sponsored by a State or local government or a qualified nonprofit organization (as defined in subsection (h)(5)(C)).",
   ⟨.inl ⟨"42", [⟨"subsection", "i"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, ⟨"42", [⟨"subsection", "i"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, .relative "subparagraph" true false, "to the acquisition or rehabilitation of a building pursuant to a development plan of action sponsored by a State or local government or a qualified nonprofit organization (as defined in subsection (h)(5)(C))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e11 : Quoted :=
  ⟨⟨"US:42/m/1/D", "f8b102a3aad320d19c491793f962e6d1ea77c87d57de7d16b07a83d3e9d3c459"⟩,
   ⟨"US:42/h/4", "cfeb68d438851cadce37a83745a655d2b02907df4660c4f84b3103314d420172"⟩,
   "Subsection (h)(4) shall not apply to any project unless the project satisfies the requirements for allocation of a housing credit dollar amount under the qualified allocation plan applicable to the area in which the project is located.",
   ⟨.inl ⟨"42", [⟨"subsection", "m"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"42", [⟨"subsection", "h"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "subsection" true false, "to any project", "the project satisfies the requirements for allocation of a housing credit dollar amount under the qualified allocation plan applicable to the area in which the project is located"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e12 : Quoted :=
  ⟨⟨"US:42/m/2/D", "4557a7ed9a1d3153c39fd8b156969999a30d1793f1aad8d1b0a0db82b00cc420"⟩,
   ⟨"US:42/h/4", "cfeb68d438851cadce37a83745a655d2b02907df4660c4f84b3103314d420172"⟩,
   "Subsection (h)(4) shall not apply to any project unless the governmental unit which issued the bonds (or on behalf of which the bonds were issued) makes a determination under rules similar to the rules of subparagraphs (A) and (B).",
   ⟨.inl ⟨"42", [⟨"subsection", "m"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"42", [⟨"subsection", "h"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "subsection" true false, "to any project", "the governmental unit which issued the bonds (or on behalf of which the bonds were issued) makes a determination under rules similar to the rules of subparagraphs (A) and (B)"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e13 : Quoted :=
  ⟨⟨"US:45/b/4/B/iii", "aaf179101aa2478a16a9e8a5b55828d39d07494dd7cde2541305d3ed82c912d6"⟩,
   ⟨"US:45/b/4/B/i", "c79167779a89d9a96a458bb6568d6bce4e0e1e0213ba203221dc6a4a044a333b"⟩,
   "Clause (i) shall not apply to any facility placed in service after the date of the enactment of this clause.",
   ⟨.inl ⟨"45", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"45", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any facility placed in service after the date of the enactment of this clause", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e14 : Quoted :=
  ⟨⟨"US:45/e/8/D/ii/III", "f11bf8ab8c7ebbc3fe91e0c0bf1ae6158a3f198cd32d0cbe57a63cbd47298ce0"⟩,
   ⟨"US:45/e/8/B", "8269209ba2f8690732039024ba30549965acd2037738578ad443a8e147ad5aa5"⟩,
   "Subparagraph (B) shall not apply.",
   ⟨.inl ⟨"45", [⟨"subsection", "e"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "III"⟩]⟩, ⟨"45", [⟨"subsection", "e"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "subparagraph" true false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e15 : Quoted :=
  ⟨⟨"US:45J/b/5/C/ii", "efb9ac2d99b266100a5439660e059a4bde677724db244589a7f6d96fa48abdc5"⟩,
   ⟨"US:45J/d/1/B", "fc11cf0ffaf4bbf57310f38aed87cb8c307171ec6656a73263ba1d899a620e9c"⟩,
   "subsection (d)(1)(B) shall not apply to any facility which receives such allocation.",
   ⟨.inl ⟨"45J", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"45J", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "subsection" false false, "to any facility which receives such allocation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e16 : Quoted :=
  ⟨⟨"US:45K/f/2", "0791100ba68fd2cbea6f9b7e92c91df8a1077f4613a10b0be31848cc5db3f66e"⟩,
   ⟨"US:45K/f/1", "2c2b9051bc8b11edab5241735d830e29c7cc72113d1dc57d1dd78761d6f2831d"⟩,
   "Paragraph (1) shall not apply to any facility which produces coke or coke gas unless the original use of the facility commences with the taxpayer.",
   ⟨.inl ⟨"45K", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"45K", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any facility which produces coke or coke gas", "the original use of the facility commences with the taxpayer"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e17 : Quoted :=
  ⟨⟨"US:45K/g/2/D", "8fc4ffc69ffd8b6b5b317f0b930c7ecc01cb02efe5920345900c44409da32c75"⟩,
   ⟨"US:45K/b/1", "c3728d29d3f04bc87cbc5e881540d74004ad0361d39c01eab8f5ef1911892fdd"⟩,
   "Subsection (b)(1) shall not apply.",
   ⟨.inl ⟨"45K", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"45K", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "subsection" true false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e18 : Quoted :=
  ⟨⟨"US:45S/c/3/B/i", "6e2c011eaf656ed46099c947b68a7b9882e8449fb9ed99079b05dc3d193dd83e"⟩,
   ⟨"US:45S/c/3/A", "bf33cb1f5bf385d02070c046b1c4155c259abc0ed5cce00f119e374295b907dd"⟩,
   "Subparagraph (A) shall not apply to any person who establishes to the satisfaction of the Secretary that such person has a substantial and legitimate business reason for failing to provide a written policy described in paragraph (1) or (2).",
   ⟨.inl ⟨"45S", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"45S", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any person who establishes to the satisfaction of the Secretary that such person has a substantial and legitimate business reason for failing to provide a written policy described in paragraph (1) or (2)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e19 : Quoted :=
  ⟨⟨"US:45W/d/2", "12cca0acb9ca60e097ba0f6f49cc3c67d8afcf66f31314ec07b51b7d29713edd"⟩,
   ⟨"US:45W/c/4", "94f92fa09fa0928dc7ae8db9f5bd5fe8db73d46397a5838e60468f2a04e2dcba"⟩,
   "Subsection (c)(4) shall not apply to any vehicle which is not subject to a lease and which is placed in service by a tax-exempt entity described in clause (i), (ii), or (iv) of section 168(h)(2)(A).",
   ⟨.inl ⟨"45W", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"45W", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "subsection" true false, "to any vehicle which is not subject to a lease and which is placed in service by a tax-exempt entity described in clause (i), (ii), or (iv) of section 168(h)(2)(A)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e20 : Quoted :=
  ⟨⟨"US:48/e/4/E/i", "2f98792ff93bd905831b2fdd0d82776dca90e5ce727b5dab710b184de584b7d5"⟩,
   ⟨"US:48/e/1", "6f0ab16309a34e96a272152a1dfd08c97be6db3f95207de6b6ab1e8683168612"⟩,
   "Paragraph (1) shall not apply with respect to any property which is placed in service after the date that is 4 years after the date of the allocation with respect to the facility of which such property is a part.",
   ⟨.inl ⟨"48", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, ⟨"48", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any property which is placed in service after the date that is 4 years after the date of the allocation with respect to the facility of which such property is a part", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e21 : Quoted :=
  ⟨⟨"US:48D/b/2/B/ii", "3317d62429721bc70687e30afb1f9980b896379e2f934b78f5b80b0e6d99a272"⟩,
   ⟨"US:48D/b/2/B/i", "d3e747fb530a5b0fd0147c198db52c53ff34719455fecb0000859ed5628e164e"⟩,
   "Clause (i) shall not apply with respect to a building or portion of a building used for offices, administrative services, or other functions unrelated to manufacturing.",
   ⟨.inl ⟨"48D", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"48D", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "with respect to a building or portion of a building used for offices, administrative services, or other functions unrelated to manufacturing", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e22 : Quoted :=
  ⟨⟨"US:48D/d/2/F/ii", "e42ea7feac29df8587973eb63d08b4fb876cb4d9a6888c079c353284e74aa3f7"⟩,
   ⟨"US:48D/d/2/F/i/II", "cb108d2b92e9b889f85712011a7f17ea705c0ea55337d91a7b2cd2ce7452f88b"⟩,
   "Clause (i)(II) shall not apply if the taxpayer demonstrates to the satisfaction of the Secretary that the excessive payment resulted from reasonable cause.",
   ⟨.inl ⟨"48D", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"48D", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "II"⟩]⟩, .relative "clause" true false, "if the taxpayer demonstrates to the satisfaction of the Secretary that the excessive payment resulted from reasonable cause", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e23 : Quoted :=
  ⟨⟨"US:48E/h/4/E/i", "39a239db156034fb8e59306ee559a92f2013fdfc3f031012d4972a206ca77534"⟩,
   ⟨"US:48E/h/1", "d8dce344bc07ddac5c54dffbfbd51e91812873e2b458885c53de2335a6da505d"⟩,
   "Paragraph (1) shall not apply with respect to any property which is placed in service after the date that is 4 years after the date of the allocation with respect to the facility of which such property is a part.",
   ⟨.inl ⟨"48E", [⟨"subsection", "h"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, ⟨"48E", [⟨"subsection", "h"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any property which is placed in service after the date that is 4 years after the date of the allocation with respect to the facility of which such property is a part", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e24 : Quoted :=
  ⟨⟨"US:48E/j/3", "09d22fdc38f07425200cc04b51af4f93e4d9d3e648b4ba125e3170efe4f22392"⟩,
   ⟨"US:48E/g", "a5ae8e548a54c00e2d193eb240453c1c95841bd5cf707a20cb2aaafbc4f9de10"⟩,
   "subsection (g) shall not apply.",
   ⟨.inl ⟨"48E", [⟨"subsection", "j"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"48E", [⟨"subsection", "g"⟩]⟩, .relative "subsection" false false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e25 : Quoted :=
  ⟨⟨"US:50/a/3/B", "ffa6d21542ebd0fdbacd41efedae51283dddea5b3f84eaf0ca0298b03c2a1dbf"⟩,
   ⟨"US:50/a/3/A", "c40a2d8895d878f7970b0015ae30a91312a5a224e44e639b6540a1937dba6934"⟩,
   "Subparagraph (A) shall not apply if the applicable taxpayer demonstrates to the satisfaction of the Secretary that the applicable transaction has been ceased or abandoned within 45 days of a determination and notice by the Secretary.",
   ⟨.inl ⟨"50", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"50", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if the applicable taxpayer demonstrates to the satisfaction of the Secretary that the applicable transaction has been ceased or abandoned within 45 days of a determination and notice by the Secretary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e26 : Quoted :=
  ⟨⟨"US:50/b/1/B", "06cd2179b04c6f72c4cd1476fed17a3efb61fcb76095f872ff123e68e3f1948e"⟩,
   ⟨"US:50/b/1/A", "3b16e2abad6972824dd5a1b243e72da548703f60805d9a30bda3a87cd94350a1"⟩,
   "Subparagraph (A) shall not apply to any property described in section 168(g)(4).",
   ⟨.inl ⟨"50", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"50", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any property described in section 168(g)(4)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e27 : Quoted :=
  ⟨⟨"US:50/c/3/C", "b7af0461c4aa8f312f1e75cfbab11dd60e2fd45f429f2e8f1aa949ee61706894"⟩,
   ⟨"US:50/c/1", "71a798e4a678697f65d3916443dfd1475e64fcff9ce961d31056375cf33815d6"⟩,
   "paragraph (1) shall not apply for purposes of determining eligible basis under section 42.",
   ⟨.inl ⟨"50", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"50", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" false false, "for purposes of determining eligible basis under section 42", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e28 : Quoted :=
  ⟨⟨"US:55/d/4/A/iii", "040a16ff33baa85238aa568604a199f58c0757880c40f26be99cc469b7957bc6"⟩,
   ⟨"US:59/j", "405012237f3372d71faff3e0c1b6192f19399426d3b1a2b9f30eed639fbd5d66"⟩,
   "subsection (j) of section 59 shall not apply.",
   ⟨.inl ⟨"55", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"59", [⟨"subsection", "j"⟩]⟩, .relative "subsection" false true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e29 : Quoted :=
  ⟨⟨"US:56/a/7", "d5a7b8d64084c96da32a34c128b156036219a39e2c080678b32db04a0809afa4"⟩,
   ⟨"US:87", "fb2e0dc8395bf5ed92d6e64995ae79e010fd0a9f547d44304e7f983f9d0df575"⟩,
   "Section 87 (relating to alcohol fuel credit) shall not apply.",
   ⟨.inl ⟨"56", [⟨"subsection", "a"⟩, ⟨"paragraph", "7"⟩]⟩, ⟨"87", []⟩, .named true "alcohol fuel credit", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e30 : Quoted :=
  ⟨⟨"US:56/b/1/E", "3276be60ef6277fbe409ac66cb64bfcec79215fa202dabb9e45e01b6be0569eb"⟩,
   ⟨"US:68", "98aeb3025a7f3000ddd7c1c945fd3525990f7996009fdce6074ff3e23e292e18"⟩,
   "Section 68 shall not apply.",
   ⟨.inl ⟨"56", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "E"⟩]⟩, ⟨"68", []⟩, .named true "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e31 : Quoted :=
  ⟨⟨"US:57/a/5/C/vi/III", "3a1146b7f240dbf8894c50313db7d85f1832724acccc40306d5b14cddbc09826"⟩,
   ⟨"US:57/a/5/C/vi/II", "6b5dbdce1e9c06e37777340e5ed2b61b1ca4d238a4149ba6ae50f3b075859f73"⟩,
   "Subclause (II) shall not apply to any refunding bond which is issued to refund any bond which was issued after December 31, 2003 , and before January 1, 2009 .",
   ⟨.inl ⟨"57", [⟨"subsection", "a"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "vi"⟩, ⟨"subclause", "III"⟩]⟩, ⟨"57", [⟨"subsection", "a"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "vi"⟩, ⟨"subclause", "II"⟩]⟩, .relative "subclause" true false, "to any refunding bond which is issued to refund any bond which was issued after December 31, 2003 , and before January 1, 2009 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e32 : Quoted :=
  ⟨⟨"US:62/a/21/B", "6f1239c7873eba11d54be83aaefab9eebe16de796c6e7b84e2ef4bae0bb81f20"⟩,
   ⟨"US:62/a/21/A", "23d45b6fc9037293a78e11f5407a264570c31cbfc7720d127460de60510ee827"⟩,
   "Subparagraph (A) shall not apply to any deduction in excess of the amount includible in the taxpayer’s gross income for the taxable year on account of such award.",
   ⟨.inl ⟨"62", [⟨"subsection", "a"⟩, ⟨"paragraph", "21"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"62", [⟨"subsection", "a"⟩, ⟨"paragraph", "21"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any deduction in excess of the amount includible in the taxpayer’s gross income for the taxable year on account of such award", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e33 : Quoted :=
  ⟨⟨"US:63/c/7/B/i", "83722414c15bebe07b8f7a031cf9b3b4cc9b18273e0de11028dddd49e515e0d6"⟩,
   ⟨"US:63/c/4", "7592e02bb73b2ad8615e98d8adee6412743d77e1f4125021f3ad102e06bbcb93"⟩,
   "Paragraph (4) shall not apply to the dollar amounts contained in paragraphs (2)(B) and (2)(C).",
   ⟨.inl ⟨"63", [⟨"subsection", "c"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"63", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "paragraph" true false, "to the dollar amounts contained in paragraphs (2)(B) and (2)(C)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e34 : Quoted :=
  ⟨⟨"US:67/c/2/A", "850d2b0488c61d1219c644c378994008195504e522acfb8c616fdc4b95e49776"⟩,
   ⟨"US:67/c/1", "721b47d71b483e962c3b325d432dfc62d82cd4937456457240c3a60ba9240068"⟩,
   "Paragraph (1) shall not apply with respect to any publicly offered regulated investment company.",
   ⟨.inl ⟨"67", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"67", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any publicly offered regulated investment company", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e35 : Quoted :=
  ⟨⟨"US:72/e/4/C/ii", "069fdcd85e2832a573727231e4c126177d6a7aa218e3c64ebfd9977a7222d7e2"⟩,
   ⟨"US:72/e/4/C/i", "808932a38aa38646a1fd4a82c9780610be3e282c640ce329fc754b2a8f0db7e1"⟩,
   "Clause (i) shall not apply to any transfer to which section 1041(a) (relating to transfers of property between spouses or incident to divorce) applies.",
   ⟨.inl ⟨"72", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"72", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any transfer to which section 1041(a) (relating to transfers of property between spouses or incident to divorce) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e36 : Quoted :=
  ⟨⟨"US:72/p/2/B/i", "2e4d1daafcf337082145baede40b4698aa6d527a491ca21547f0f76baa1f3e80"⟩,
   ⟨"US:72/p/2/A", "dd4a216042c14c8851bb00fbbdc6c39cca00b52d6166df0689bae40ff39563c6"⟩,
   "Subparagraph (A) shall not apply to any loan unless such loan, by its terms, is required to be repaid within 5 years.",
   ⟨.inl ⟨"72", [⟨"subsection", "p"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"72", [⟨"subsection", "p"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any loan", "such loan, by its terms, is required to be repaid within 5 years"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e37 : Quoted :=
  ⟨⟨"US:72/p/2/B/ii", "14eab654634b4d49dbc2a5f6bfffb6c3454566a6e484fee485acbac9f4f815f8"⟩,
   ⟨"US:72/p/2/B/i", "2e4d1daafcf337082145baede40b4698aa6d527a491ca21547f0f76baa1f3e80"⟩,
   "Clause (i) shall not apply to any loan used to acquire any dwelling unit which within a reasonable time is to be used (determined at the time the loan is made) as the principal residence of the participant.",
   ⟨.inl ⟨"72", [⟨"subsection", "p"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"72", [⟨"subsection", "p"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any loan used to acquire any dwelling unit which within a reasonable time is to be used (determined at the time the loan is made) as the principal residence of the participant", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e38 : Quoted :=
  ⟨⟨"US:72/p/2/D", "c2fd81da2696dcdbf84d93459bf9a527199acc4f1074418dde37732946e238f7"⟩,
   ⟨"US:72/p/2/A", "dd4a216042c14c8851bb00fbbdc6c39cca00b52d6166df0689bae40ff39563c6"⟩,
   "Subparagraph (A) shall not apply to any loan which is made through the use of any credit card or any other similar arrangement.",
   ⟨.inl ⟨"72", [⟨"subsection", "p"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"72", [⟨"subsection", "p"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any loan which is made through the use of any credit card or any other similar arrangement", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e39 : Quoted :=
  ⟨⟨"US:72/t/2/D/ii", "a7fc02a9e148a23b7b02e83016160188164a232efdee72ce80359be04c797a9b"⟩,
   ⟨"US:72/t/2/D/i", "26b3840e1e0266eb4fb51d77c9a951cc63a818adb138f77d861cdc2b170591d2"⟩,
   "Clause (i) shall not apply to any distribution made after the individual has been employed for at least 60 days after the separation from employment to which clause (i) applies.",
   ⟨.inl ⟨"72", [⟨"subsection", "t"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"72", [⟨"subsection", "t"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any distribution made after the individual has been employed for at least 60 days after the separation from employment to which clause (i) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e40 : Quoted :=
  ⟨⟨"US:72/t/3/B", "b7a72db3471b8b099f4d92a1f99f4d024e6e3b22f8213e834eb0bed0ae79827b"⟩,
   ⟨"US:72/t/2/A/iv", "70dbca7cea5fb6374b936afddd01e0b8cb679b6ff5432b1184190d8a2259b298"⟩,
   "Paragraph (2)(A)(iv) shall not apply to any amount paid from a trust described in section 401(a) which is exempt from tax under section 501(a) or from a contract described in section 72(e)(5)(D)(ii) unless the series of payments begins after the employee separates from service.",
   ⟨.inl ⟨"72", [⟨"subsection", "t"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"72", [⟨"subsection", "t"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "iv"⟩]⟩, .relative "paragraph" true false, "to any amount paid from a trust described in section 401(a) which is exempt from tax under section 501(a) or from a contract described in section 72(e)(5)(D)(ii)", "the series of payments begins after the employee separates from service"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e41 : Quoted :=
  ⟨⟨"US:74/d/2/A", "4382b74921937f2500701e5a788fe5d3c49075ed4b773af24b7577ef79f76bc5"⟩,
   ⟨"US:74/d/1", "eb36930f7245dc6ccd5466a497b546c5640ac2cea0917eff562fd0c009cdd30c"⟩,
   "Paragraph (1) shall not apply to any taxpayer for any taxable year if the adjusted gross income (determined without regard to this subsection) of such taxpayer for such taxable year exceeds $1,000,000 (half of such amount in the case of a married individual filing a separate return).",
   ⟨.inl ⟨"74", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"74", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any taxpayer for any taxable year if the adjusted gross income (determined without regard to this subsection) of such taxpayer for such taxable year exceeds $1,000,000 (half of such amount in the case of a married individual filing a separate return)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e42 : Quoted :=
  ⟨⟨"US:101/i/2/B", "3d4e48b4c44dda60e2c7f73afab6813032d56a4758e0f71d4839bb23a16c49cc"⟩,
   ⟨"US:101/i/2/A", "967ab301479564cc8da22b6e5b14de4761a7dede7a0a55b484503fb90517459e"⟩,
   "Subparagraph (A) shall not apply to incidental death benefits paid from a plan described in section 401(a) and exempt from tax under section 501(a).",
   ⟨.inl ⟨"101", [⟨"subsection", "i"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"101", [⟨"subsection", "i"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to incidental death benefits paid from a plan described in section 401(a) and exempt from tax under section 501(a)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e43 : Quoted :=
  ⟨⟨"US:104/b/1", "3ad7fac005cd1727bd9f3a0c33a866c0443bb94f811ef2db56f974fea81c8910"⟩,
   ⟨"US:104/a/4", "af59ad1ddd581123831fb79be062ea1ea8badf96ce6e7ee66e0fd131d769a49d"⟩,
   "Subsection (a)(4) shall not apply in the case of any individual who is not described in paragraph (2).",
   ⟨.inl ⟨"104", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"104", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "subsection" true false, "in the case of any individual who is not described in paragraph (2)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e44 : Quoted :=
  ⟨⟨"US:106/b/5", "e095a43a4484f4a29a4334bd61b59587de8f1a9378e6f553c240980ea11e10ee"⟩,
   ⟨"US:106/b/1", "76c45b3e2dcd04bb89f9a7c6da5977078587b2ab9e7844031c4451abbea818d1"⟩,
   "Paragraph (1) shall not apply for purposes of section 4980B.",
   ⟨.inl ⟨"106", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"106", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "for purposes of section 4980B", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e45 : Quoted :=
  ⟨⟨"US:108/a/2/C", "639b0f03e789eb6aa8b9a6b5526f5c0da64bfd4bc0930999234ad92d6034fd0a"⟩,
   ⟨"US:108/a/1/B", "ab513dcac419fdd69eef31aa392eac8b94519892d3dc04fc1169599a608c1696"⟩,
   "Paragraph (1)(B) shall not apply to a discharge to which paragraph (1)(E) applies unless the taxpayer elects to apply paragraph (1)(B) in lieu of paragraph (1)(E).",
   ⟨.inl ⟨"108", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"108", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "to a discharge to which paragraph (1)(E) applies", "the taxpayer elects to apply paragraph (1)(B) in lieu of paragraph (1)(E)"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e46 : Quoted :=
  ⟨⟨"US:108/b/5/C", "24d3b0b7d3b2d6b1182a75444ae71e651d643bdd9cb2b73324a680b9de16579f"⟩,
   ⟨"US:108/b/2", "d6c2d0d4c4abed152bd8b872fe432293b35f5c3d8bb449a3dbff37e4ac9fc45f"⟩,
   "Paragraph (2) shall not apply to any amount to which an election under this paragraph applies.",
   ⟨.inl ⟨"108", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"108", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "to any amount to which an election under this paragraph applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e47 : Quoted :=
  ⟨⟨"US:108/f/3", "88f8d298069453e0e981766ceadb25bb56b2bcff0c61317d99735e08308e65cd"⟩,
   ⟨"US:108/f/1", "40e5c3c113c5648df4922e91717344d28a6a43384ce5735cf12ae3bd4a08f328"⟩,
   "Paragraph (1) shall not apply to the discharge of a loan made by an organization described in paragraph (2)(D) if the discharge is on account of services performed for either such organization.",
   ⟨.inl ⟨"108", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"108", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the discharge of a loan made by an organization described in paragraph (2)(D) if the discharge is on account of services performed for either such organization", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e48 : Quoted :=
  ⟨⟨"US:108/f/5/C/i", "faf01c71b98a53deec6ad134e962661c8cf04e7fe5afbb1d8e236ce67afcda4a"⟩,
   ⟨"US:108/f/5/A", "3bfda3543ae1ed2561633c0ccd6923ce0cb6dcb700e4e46448f031e150f2ac4a"⟩,
   "Subparagraph (A) shall not apply with respect to any discharge during any taxable year unless the taxpayer includes the taxpayer’s social security number on the return of tax for such taxable year.",
   ⟨.inl ⟨"108", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, ⟨"108", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any discharge during any taxable year", "the taxpayer includes the taxpayer’s social security number on the return of tax for such taxable year"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e49 : Quoted :=
  ⟨⟨"US:108/h/3", "14afd8db0e881eafd749f50a1df3d645faffb896e6c158bf7b159a42c9148d08"⟩,
   ⟨"US:108/a/1/E", "8aa11922e6353c4562175ed13a736653b05cca945b4f69abfb102aa3e4e7dd81"⟩,
   "Subsection (a)(1)(E) shall not apply to the discharge of a loan if the discharge is on account of services performed for the lender or any other factor not directly related to a decline in the value of the residence or to the financial condition of the taxpayer.",
   ⟨.inl ⟨"108", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"108", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "E"⟩]⟩, .relative "subsection" true false, "to the discharge of a loan if the discharge is on account of services performed for the lender or any other factor not directly related to a decline in the value of the residence or to the financial condition of the taxpayer", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e50 : Quoted :=
  ⟨⟨"US:111/b/2", "69a2212ec975245e2da767257fbe772b4721e32c8732b2bd7274221fee2159d7"⟩,
   ⟨"US:111/b/1", "f590c0a1a41cc42b72902491dc611a861880463a120a2d3f12a01767ddc0d7ab"⟩,
   "Paragraph (1) shall not apply to the extent that the credit allowable for the recovered amount did not reduce the amount of tax imposed by this chapter.",
   ⟨.inl ⟨"111", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"111", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the extent that the credit allowable for the recovered amount did not reduce the amount of tax imposed by this chapter", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e51 : Quoted :=
  ⟨⟨"US:121/b/3", "0a84140aadb81dfea506cf8176349a6f3dbb1d19696123b289181723ba471fe9"⟩,
   ⟨"US:121/a", "eefa07b8b509b9ba1c0f4e6dbe3c424f2106bb1fa23b199d4bf86d49c3286788"⟩,
   "Subsection (a) shall not apply to any sale or exchange by the taxpayer if, during the 2-year period ending on the date of such sale or exchange, there was any other sale or exchange by the taxpayer to which subsection (a) applied.",
   ⟨.inl ⟨"121", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"121", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any sale or exchange by the taxpayer if, during the 2-year period ending on the date of such sale or exchange, there was any other sale or exchange by the taxpayer to which subsection (a) applied", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e52 : Quoted :=
  ⟨⟨"US:121/b/5/A", "3496d621e06554199785c54ecb374e7e94cb59855f87db46b044f73d19c987d4"⟩,
   ⟨"US:121/a", "eefa07b8b509b9ba1c0f4e6dbe3c424f2106bb1fa23b199d4bf86d49c3286788"⟩,
   "Subsection (a) shall not apply to so much of the gain from the sale or exchange of property as is allocated to periods of nonqualified use.",
   ⟨.inl ⟨"121", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"121", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to so much of the gain from the sale or exchange of property as is allocated to periods of nonqualified use", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e53 : Quoted :=
  ⟨⟨"US:121/d/6", "9cbd3ec17d3d98239232f63be50f77302cd93fd0df6932d2f799298ccb8f6f99"⟩,
   ⟨"US:121/a", "eefa07b8b509b9ba1c0f4e6dbe3c424f2106bb1fa23b199d4bf86d49c3286788"⟩,
   "Subsection (a) shall not apply to so much of the gain from the sale of any property as does not exceed the portion of the depreciation adjustments (as defined in section 1250(b)(3)) attributable to periods after May 6, 1997 , in respect of such property.",
   ⟨.inl ⟨"121", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"121", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to so much of the gain from the sale of any property as does not exceed the portion of the depreciation adjustments (as defined in section 1250(b)(3)) attributable to periods after May 6, 1997 , in respect of such property", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e54 : Quoted :=
  ⟨⟨"US:121/d/8/B", "c768d233f408e292b03e0f42b8823f9b923ebe039819b103e6f942ef4bc9e44f"⟩,
   ⟨"US:121/d/8/A", "97b5d7d2642476edfc675dc6ba7894df2594217a41f533d5fb9eaa9ac7ff1d7f"⟩,
   "Subparagraph (A) shall not apply to any sale to, or exchange with, any person who bears a relationship to the taxpayer which is described in section 267(b) or 707(b).",
   ⟨.inl ⟨"121", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"121", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any sale to, or exchange with, any person who bears a relationship to the taxpayer which is described in section 267(b) or 707(b)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e55 : Quoted :=
  ⟨⟨"US:125/d/2/B", "b213182439827c63faca775151dfefecebd466cb074e2f0fd75047d6299ca5f5"⟩,
   ⟨"US:125/d/2/A", "e5f47e1a29ce38c41cbab6c5b540155452d598f4bd512bd6910b99b2a99ea30e"⟩,
   "Subparagraph (A) shall not apply to a profit-sharing or stock bonus plan or rural cooperative plan (within the meaning of section 401(k)(7)) which includes a qualified cash or deferred arrangement (as defined in section 401(k)(2)) to the extent of amounts which a covered employee may elect to have the employer pay as contributions to a trust under such plan on behalf of the employee.",
   ⟨.inl ⟨"125", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"125", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to a profit-sharing or stock bonus plan or rural cooperative plan (within the meaning of section 401(k)(7)) which includes a qualified cash or deferred arrangement (as defined in section 401(k)(2)) to the extent of amounts which a covered employee may elect to have the employer pay as contributions to a trust under such plan on behalf of the employee", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e56 : Quoted :=
  ⟨⟨"US:125/d/2/D", "c88422cbc7e25b6930eee0d16732258f4937452cfd3b535f66fb35ac3bc9b6e1"⟩,
   ⟨"US:125/d/2/A", "e5f47e1a29ce38c41cbab6c5b540155452d598f4bd512bd6910b99b2a99ea30e"⟩,
   "Subparagraph (A) shall not apply to a plan to the extent of amounts which a covered employee may elect to have the employer pay as contributions to a health savings account established on behalf of the employee.",
   ⟨.inl ⟨"125", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"125", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to a plan to the extent of amounts which a covered employee may elect to have the employer pay as contributions to a health savings account established on behalf of the employee", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e57 : Quoted :=
  ⟨⟨"US:125/f/3/B", "fc184a1319ca2eedc979ccd72c6443ae246e92cb1b96223ffaa6649cc4ac9a64"⟩,
   ⟨"US:125/f/3/A", "1bd54fcdd92ec43eacf03e5cfab8146a9dc8ec700801a32484650ab641b18e0b"⟩,
   "Subparagraph (A) shall not apply with respect to any employee if such employee’s employer is a qualified employer (as defined in section 1312(f)(2) of the Patient Protection and Affordable Care Act) offering the employee the opportunity to enroll through such an Exchange in a qualified health plan in a group market.",
   ⟨.inl ⟨"125", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"125", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any employee if such employee’s employer is a qualified employer (as defined in section 1312(f)(2) of the Patient Protection and Affordable Care Act) offering the employee the opportunity to enroll through such an Exchange in a qualified health plan in a group market", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e58 : Quoted :=
  ⟨⟨"US:134/b/3/C", "16aed5643b8715c0820eec708f0a2bd6a8733e5455198679641db1937533f4f4"⟩,
   ⟨"US:134/b/3/A", "08e262035e8948a545d0cd37250576e44a4fb1baeb16b73ad7a0bc8a53a8ddd0"⟩,
   "Subparagraph (A) shall not apply to any adjustment to the amount of death gratuity payable under chapter 75 of title 10, United States Code, which is pursuant to a provision of law enacted after September 9, 1986 .",
   ⟨.inl ⟨"134", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"134", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any adjustment to the amount of death gratuity payable under chapter 75 of title 10, United States Code, which is pursuant to a provision of law enacted after September 9, 1986 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e59 : Quoted :=
  ⟨⟨"US:138/c/1/B", "6448131d41be5758c9f54772ca62ecf4b09a821efa2e8b745a77c72fb230cd0b"⟩,
   ⟨"US:220/d/2/C", "794ec06be5bc18df58fc7547fa04fd9458866d9f01c787b76a8c2c04521e8aa6"⟩,
   "section 220(d)(2)(C) shall not apply.",
   ⟨.inl ⟨"138", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"220", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, .named false "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e60 : Quoted :=
  ⟨⟨"US:138/f", "88b96b289e9dba8120876efb9b2b4d608491c0234b87408b72363c8c2cc9f7b2"⟩,
   ⟨"US:220/i", "26aaef645c014b20178717af570d9d7cd44c3bb5830e3c78d0e3da60144ce7c3"⟩,
   "Subsection (i) of section 220 shall not apply to an individual with respect to a Medicare Advantage MSA, and Medicare Advantage MSAs shall not be taken into account in determining whether the numerical limitations under section 220(j) are exceeded.",
   ⟨.inl ⟨"138", [⟨"subsection", "f"⟩]⟩, ⟨"220", [⟨"subsection", "i"⟩]⟩, .relative "subsection" true true, "to an individual with respect to a Medicare Advantage MSA, and Medicare Advantage MSAs shall not be taken into account in determining whether the numerical limitations under section 220(j) are exceeded", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e61 : Quoted :=
  ⟨⟨"US:139D/d", "0f3ca32a652874ad92adad3420c14535a0256e03f7dcc7c709788c059d6863cd"⟩,
   ⟨"US:139D/a", "625f09a12bd3d95ae3ad5be39d7fa0397f36876637e10e122142bf512e7a981e"⟩,
   "Subsection (a) shall not apply to the amount of any qualified Indian health care benefit which is not includible in gross income of the beneficiary of such benefit under any other provision of this chapter, or to the amount of any such benefit for which a deduction is allowed to such beneficiary under any other provision of this chapter.",
   ⟨.inl ⟨"139D", [⟨"subsection", "d"⟩]⟩, ⟨"139D", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to the amount of any qualified Indian health care benefit which is not includible in gross income of the beneficiary of such benefit under any other provision of this chapter, or to the amount of any such benefit for which a deduction is allowed to such beneficiary under any other provision of this chapter", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e62 : Quoted :=
  ⟨⟨"US:141/d/4/B", "1a7b2473e6395d3ca8017e8cb021082510b90645b4be458743ba84e1f5227450"⟩,
   ⟨"US:141/d/4/A", "7cc320de2d8f39b2d55a2b2faacb08b7f7904619315cec488c55de8fb6eb595b"⟩,
   "Subparagraph (A) shall not apply to any property which is part of the output function of a nuclear power facility.",
   ⟨.inl ⟨"141", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"141", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any property which is part of the output function of a nuclear power facility", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e63 : Quoted :=
  ⟨⟨"US:142/l/8", "07b6c9d4307e64f8e2e30ffb875b8972697146f1629f456bb7018372b9f19370"⟩,
   ⟨"US:142/a/14", "036091ed14f76ada0cec470bd28a929920f62e882f6e2cedd31296e749401e61"⟩,
   "Subsection (a)(14) shall not apply with respect to any bond issued after September 30, 2012 .",
   ⟨.inl ⟨"142", [⟨"subsection", "l"⟩, ⟨"paragraph", "8"⟩]⟩, ⟨"142", [⟨"subsection", "a"⟩, ⟨"paragraph", "14"⟩]⟩, .relative "subsection" true false, "with respect to any bond issued after September 30, 2012 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e64 : Quoted :=
  ⟨⟨"US:143/e/6", "2479f2db38c951abb17a2d4fa1781db16aaee7febc243ba2ffea19b351f0fce9"⟩,
   ⟨"US:143/e/1", "95b2386c49e9c7e241900c74bd632e9ec2f584eb72c6a2b5dd3815ee8d936981"⟩,
   "Paragraph (1) shall not apply with respect to any qualified home improvement loan.",
   ⟨.inl ⟨"143", [⟨"subsection", "e"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"143", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any qualified home improvement loan", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e65 : Quoted :=
  ⟨⟨"US:143/k/9/B", "7160b8f63384ac48eb5afcc559143d61f3a32e7035ae9f151a42c10f1af761aa"⟩,
   ⟨"US:143/k/9/A", "c829c1f5ed8d20f6e3403cf0b12641ad7935d1618df964c7681d8b936baa69ab"⟩,
   "Subparagraph (A) shall not apply to any bond issued after the date specified in subsection (a)(1)(B).",
   ⟨.inl ⟨"143", [⟨"subsection", "k"⟩, ⟨"paragraph", "9"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"143", [⟨"subsection", "k"⟩, ⟨"paragraph", "9"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any bond issued after the date specified in subsection (a)(1)(B)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e66 : Quoted :=
  ⟨⟨"US:143/k/9/F", "d6b5bddaa31b9120cf54d105b2401cf0ba679b42f501b1369a9bbe22abe9ccf3"⟩,
   ⟨"US:143/k/9/A/i", "a99e79a000470630c6f7c5b89e8ecb076e3fe0d1c3958e5403ed6edf44ff5c7c"⟩,
   "Subparagraph (A)(i) shall not apply to limited equity cooperative housing unless the cooperative housing corporation continues to be a qualified cooperative housing corporation at all times during the qualified project period (as defined in section 142(d)(2)).",
   ⟨.inl ⟨"143", [⟨"subsection", "k"⟩, ⟨"paragraph", "9"⟩, ⟨"subparagraph", "F"⟩]⟩, ⟨"143", [⟨"subsection", "k"⟩, ⟨"paragraph", "9"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "subparagraph" true false, "to limited equity cooperative housing", "the cooperative housing corporation continues to be a qualified cooperative housing corporation at all times during the qualified project period (as defined in section 142(d)(2))"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e67 : Quoted :=
  ⟨⟨"US:143/l/3/C/ii", "5126c29b0568e29bc6e7855375052a8317b6ada527a3308548a10b937675a637"⟩,
   ⟨"US:143/l/3/C/i", "d593fbf1c846990a7bb76481b36d07b4751b45e7dc4cee7104c15d7c4fe905fc"⟩,
   "Clause (i) shall not apply to any bond issued to advance refund another bond.",
   ⟨.inl ⟨"143", [⟨"subsection", "l"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"143", [⟨"subsection", "l"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any bond issued to advance refund another bond", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e68 : Quoted :=
  ⟨⟨"US:146/k/2", "66c71cc0b9178d89486cc7a8c2b5fd7573b6b854eb65517a2c5e4e06008322fc"⟩,
   ⟨"US:146/k/1", "34fcc6e136df0b9b880a5d1e5f5cbe70601b0cd9472fde29186230d7005e6d93"⟩,
   "Paragraph (1) shall not apply to any exempt facility bond described in paragraph (4), (5), (6), or (10) of section 142(a) if the issuer establishes that the State’s share of the use of the facility (or its output) will equal or exceed the State’s share of the private activity bonds issued to finance the facility.",
   ⟨.inl ⟨"146", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"146", [⟨"subsection", "k"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any exempt facility bond described in paragraph (4), (5), (6), or (10) of section 142(a) if the issuer establishes that the State’s share of the use of the facility (or its output) will equal or exceed the State’s share of the private activity bonds issued to finance the facility", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e69 : Quoted :=
  ⟨⟨"US:147/b/5", "845262bdb68fe1cdc80d33aa875d50d528a4bc1b02022822d04e94c200cb6544"⟩,
   ⟨"US:147/b/1", "7c4f1ff262805961daece2b1aa9cf613ccb346af4da2aa80afc8908e0a2fa2da"⟩,
   "Paragraph (1) shall not apply to any bond issued as part of an issue 95 percent or more of the net proceeds of which are to be used to finance mortgage loans insured under FHA 242 or under a similar Federal Housing Administration program (as in effect on the date of the enactment of the Tax Reform Act of 1986) where the loan term approved by such Administration plus the maximum maturity of debentures which could be issued by such Administration in satisfaction of its obligations exceeds the term permitted under paragraph (1).",
   ⟨.inl ⟨"147", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"147", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any bond issued as part of an issue 95 percent or more of the net proceeds of which are to be used to finance mortgage loans insured under FHA 242 or under a similar Federal Housing Administration program (as in effect on the date of the enactment of the Tax Reform Act of 1986) where the loan term approved by such Administration plus the maximum maturity of debentures which could be issued by such Administration in satisfaction of its obligations exceeds the term permitted under paragraph (1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e70 : Quoted :=
  ⟨⟨"US:147/h/3", "c19a347f6480ecfb2a0be7285c1016569119a9e7e64455d2148792ff5dada808"⟩,
   ⟨"US:147/c", "9299ab24f2f2fb2f67d8083b82c6d403e92550f7359b4559f222ac0186451921"⟩,
   "Subsection (c) shall not apply to any exempt facility bond issued as part of an issue described in section 142(a)(13) (relating to qualified public educational facilities).",
   ⟨.inl ⟨"147", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"147", [⟨"subsection", "c"⟩]⟩, .relative "subsection" true false, "to any exempt facility bond issued as part of an issue described in section 142(a)(13) (relating to qualified public educational facilities)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e71 : Quoted :=
  ⟨⟨"US:149/b/1", "0bd3751efe29dfcb9103006eba4acb5050096d9a33e64063dd0438129f5e7306"⟩,
   ⟨"US:103/a", "30f1f892a4978c59f4d541e8e4239c79443f54f0cfe01c1df4c084224a877131"⟩,
   "Section 103(a) shall not apply to any State or local bond if such bond is federally guaranteed.",
   ⟨.inl ⟨"149", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"103", [⟨"subsection", "a"⟩]⟩, .named true "", "to any State or local bond if such bond is federally guaranteed", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e72 : Quoted :=
  ⟨⟨"US:149/b/3/C/ii", "31226f537d94fedb50d2a8358ff9e95b55865aa69c993daa726b821cc6c789fa"⟩,
   ⟨"US:149/b/3/C/i", "29c3f3d75de7ffce69d1c35c3ed6c8f30b8f26587100d7af418dae8e5aaeb00d"⟩,
   "Clause (i) shall not apply to any bond which is federally guaranteed within the meaning of paragraph (2)(B)(ii).",
   ⟨.inl ⟨"149", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"149", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any bond which is federally guaranteed within the meaning of paragraph (2)(B)(ii)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e73 : Quoted :=
  ⟨⟨"US:149/c/2/B", "444b82ba6e92159a45061d81e1491517b6be4971672f84e03cfeb16eceedf0e2"⟩,
   ⟨"US:149/c/2/A", "77807b285b0091e518316c8cadcffd364bd144315ffdb1568dcea0103185afe0"⟩,
   "Subparagraph (A) shall not apply to a bond (not described in subparagraph (C)) issued after 1983 if the appropriate requirements of this part (or the corresponding provisions of prior law) are not met with respect to such bond.",
   ⟨.inl ⟨"149", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"149", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to a bond (not described in subparagraph (C)) issued after 1983 if the appropriate requirements of this part (or the corresponding provisions of prior law) are not met with respect to such bond", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e74 : Quoted :=
  ⟨⟨"US:149/f/1", "2aac3f0f50bb177ea9b710e4276b9de5473648a4deebab2829c9a5768caa82e0"⟩,
   ⟨"US:103/a", "30f1f892a4978c59f4d541e8e4239c79443f54f0cfe01c1df4c084224a877131"⟩,
   "Section 103(a) shall not apply to any pooled financing bond unless, with respect to the issue of which such bond is a part, the requirements of paragraphs (2), (3), (4), and (5) are met.",
   ⟨.inl ⟨"149", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"103", [⟨"subsection", "a"⟩]⟩, .named true "", "to any pooled financing bond unless, with respect to the issue of which such bond is a part, the requirements of paragraphs (2), (3), (4), and (5) are met", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e75 : Quoted :=
  ⟨⟨"US:150/b/1/B", "b8447cee4ea9beeaff0a2790b56433b8d1f69aa6856b271368aed63ff3ff3ff5"⟩,
   ⟨"US:150/b/1/A", "a215c110caa0ad51e6c53243b7012a710d25381eb2f321c725f544bae1d926f7"⟩,
   "Subparagraph (A) shall not apply to the extent the Secretary determines that its application would result in undue hardship and that the failure to meet the requirements of subparagraph (A) resulted from circumstances beyond the mortgagor’s control.",
   ⟨.inl ⟨"150", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"150", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to the extent the Secretary determines that its application would result in undue hardship and that the failure to meet the requirements of subparagraph (A) resulted from circumstances beyond the mortgagor’s control", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e76 : Quoted :=
  ⟨⟨"US:151/d/5/C/iv/I", "bc738ac113ac98c720747a76a662e0bcf063db4965f03e5a7feb810f84479a67"⟩,
   ⟨"US:151/d/5/C/i", "6b52687bba010f11d8d14a3a00dae81120b7a35ebf5125c365fcd09fb840ebd7"⟩,
   "Clause (i) shall not apply with respect to a qualified individual unless the taxpayer includes such qualified individual’s social security number on the return of tax for the taxable year.",
   ⟨.inl ⟨"151", [⟨"subsection", "d"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "iv"⟩, ⟨"subclause", "I"⟩]⟩, ⟨"151", [⟨"subsection", "d"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "with respect to a qualified individual", "the taxpayer includes such qualified individual’s social security number on the return of tax for the taxable year"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e77 : Quoted :=
  ⟨⟨"US:162/f/2/B", "ba80c27bb13967e45e85b81891aecab7facd4d1a5ebaa789735a6c8896d2e5ae"⟩,
   ⟨"US:162/f/2/A", "07b5253133c0d376aa730f1124d955a6ced92be4224cf592e6b9aa13196619f7"⟩,
   "Subparagraph (A) shall not apply to any amount paid or incurred as reimbursement to the government or entity for the costs of any investigation or litigation.",
   ⟨.inl ⟨"162", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"162", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any amount paid or incurred as reimbursement to the government or entity for the costs of any investigation or litigation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e78 : Quoted :=
  ⟨⟨"US:162/f/3", "b1464ef09706b05d91c5801c8b9c8e4333241277553950f6c89828f6c5cb24db"⟩,
   ⟨"US:162/f/1", "229401e210f56604ed272969d64d820bb6a3a68704828d7c9094676619a91857"⟩,
   "Paragraph (1) shall not apply to any amount paid or incurred by reason of any order of a court in a suit in which no government or governmental entity is a party.",
   ⟨.inl ⟨"162", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"162", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any amount paid or incurred by reason of any order of a court in a suit in which no government or governmental entity is a party", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e79 : Quoted :=
  ⟨⟨"US:162/f/4", "5acde8e5bc66f07d89907004e57c132064c141dbe72fda829c7ecd97635a8d7c"⟩,
   ⟨"US:162/f/1", "229401e210f56604ed272969d64d820bb6a3a68704828d7c9094676619a91857"⟩,
   "Paragraph (1) shall not apply to any amount paid or incurred as taxes due.",
   ⟨.inl ⟨"162", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"162", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any amount paid or incurred as taxes due", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e80 : Quoted :=
  ⟨⟨"US:162/n/2", "cbbed9b881a0e0558300559a5b94785ea60d4addc66282dd7c481f168df96d61"⟩,
   ⟨"US:162/n/1", "c3e1b26e7ffa46d06d917097abbf8a5a0d38dd9eb8a4c4af0ea71b4d5a990dee"⟩,
   "Paragraph (1) shall not apply to any group health plan which is not required under the laws of the State of New York (determined without regard to this subsection or other provisions of Federal law) to reimburse at the rates provided in paragraph (1).",
   ⟨.inl ⟨"162", [⟨"subsection", "n"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"162", [⟨"subsection", "n"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any group health plan which is not required under the laws of the State of New York (determined without regard to this subsection or other provisions of Federal law) to reimburse at the rates provided in paragraph (1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e81 : Quoted :=
  ⟨⟨"US:162/r/2", "f2684e1eac563b0ba385601769c81c5883adf2573085c822bb7e63dde86b5676"⟩,
   ⟨"US:162/r/1", "580524cf63c2b9739d3a58233bddf5164fcb86a5e67b45a586ea7ab4c4505fee"⟩,
   "Paragraph (1) shall not apply to any taxpayer for any taxable year if the total consolidated assets of such taxpayer (determined as of the close of such taxable year) do not exceed $10,000,000,000.",
   ⟨.inl ⟨"162", [⟨"subsection", "r"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"162", [⟨"subsection", "r"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any taxpayer for any taxable year if the total consolidated assets of such taxpayer (determined as of the close of such taxable year) do not exceed $10,000,000,000", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e82 : Quoted :=
  ⟨⟨"US:163/h/3/E/iii", "71364b110df384def132fb529839e9ef124c455ed22edbdd589d75604cb6450c"⟩,
   ⟨"US:163/h/3/E/i", "241bff92d8909d6a06b5b5b1206747028615a60ead91547e5293b8daa9a74880"⟩,
   "Clause (i) shall not apply with respect to any mortgage insurance contracts issued before January 1, 2007 .",
   ⟨.inl ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "with respect to any mortgage insurance contracts issued before January 1, 2007 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e83 : Quoted :=
  ⟨⟨"US:163/h/3/F/i/I", "ec275fae154333b829a062474a4368c7631cb30ab0795437f8006033e3de50aa"⟩,
   ⟨"US:163/h/3/A/ii", "4e4313c7cbfd2b0d67d3eb66ef1dc5bd69ec680b0dc7bcf057e3cade398c282c"⟩,
   "Subparagraph (A)(ii) shall not apply.",
   ⟨.inl ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "I"⟩]⟩, ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .relative "subparagraph" true false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e84 : Quoted :=
  ⟨⟨"US:163/h/3/F/ii/II", "fa6bb2b0cedb204142d7fcea75e3313f5c173fa1a400ab4d39f3d59da59c8161"⟩,
   ⟨"US:163/h/3/F/ii/I", "f69c79efad3d26c7cfec0f3ad0e998e93f8a1f5a3f357d5d527768af2eaaef4a"⟩,
   "Subclause (I) shall not apply to any indebtedness after the expiration of the term of the original indebtedness or, if the principal of such original indebtedness is not amortized over its term, the expiration of the term of the 1st refinancing of such indebtedness (or if earlier, the date which is 30 years after the date of such 1st refinancing).",
   ⟨.inl ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "II"⟩]⟩, ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "I"⟩]⟩, .relative "subclause" true false, "to any indebtedness after the expiration of the term of the original indebtedness or, if the principal of such original indebtedness is not amortized over its term, the expiration of the term of the 1st refinancing of such indebtedness (or if earlier, the date which is 30 years after the date of such 1st refinancing)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e85 : Quoted :=
  ⟨⟨"US:165/l/7", "4480038b15144e737ac78bc61b638c17d8ba5884d8595fa3455f7655dee9b78c"⟩,
   ⟨"US:166", "a65e4c0f33fd7fdf273de4a06bd7b05318de65681494a9c655bb0274a187bb14"⟩,
   "Section 166 shall not apply to any loss to which an election under this subsection applies.",
   ⟨.inl ⟨"165", [⟨"subsection", "l"⟩, ⟨"paragraph", "7"⟩]⟩, ⟨"166", []⟩, .named true "", "to any loss to which an election under this subsection applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e86 : Quoted :=
  ⟨⟨"US:167/g/3", "b628c2a4a7ad9eac014b850c5010d42c444b54e9d726b2fae2e0cdce1823692c"⟩,
   ⟨"US:167/g/1/D", "249ca6f20ba7ba3be1c74aafe3bca5e777a3af4a671477556b9ddb5d73dff32b"⟩,
   "Paragraph (1)(D) shall not apply with respect to any property which had a cost basis of $100,000 or less.",
   ⟨.inl ⟨"167", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"167", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "D"⟩]⟩, .relative "paragraph" true false, "with respect to any property which had a cost basis of $100,000 or less", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e87 : Quoted :=
  ⟨⟨"US:168/j/4/C/i", "1271e40b197baac322f30b8576374d59b7c454ffd09ac210a636277dcb6e8cb5"⟩,
   ⟨"US:168/j/4/A/ii", "1c68fcefe2d68add299ffe53627497d266c9d47a4d6c33616608400da303a990"⟩,
   "Subparagraph (A)(ii) shall not apply to qualified infrastructure property located outside of the Indian reservation if the purpose of such property is to connect with qualified infrastructure property located within the Indian reservation.",
   ⟨.inl ⟨"168", [⟨"subsection", "j"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, ⟨"168", [⟨"subsection", "j"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .relative "subparagraph" true false, "to qualified infrastructure property located outside of the Indian reservation if the purpose of such property is to connect with qualified infrastructure property located within the Indian reservation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e88 : Quoted :=
  ⟨⟨"US:168/l/7", "27efb509906f430a100d8583e33d2d54063f4a8b7d550ca33294af98fb1cf63d"⟩,
   ⟨"US:168/l/1", "0dc6b9d65054ebf6c7d092a5efefd99c0d19c5ab97feee6440f7f6080904ebe3"⟩,
   "Paragraph (1) shall not apply to any qualified second generation biofuel plant property with respect to which an election has been made under section 179C (relating to election to expense certain refineries).",
   ⟨.inl ⟨"168", [⟨"subsection", "l"⟩, ⟨"paragraph", "7"⟩]⟩, ⟨"168", [⟨"subsection", "l"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any qualified second generation biofuel plant property with respect to which an election has been made under section 179C (relating to election to expense certain refineries)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e89 : Quoted :=
  ⟨⟨"US:170/f/11/A/ii/II", "e817807174824ab721da95a6a31c4e62bc8aa69dd772362eca3b11f9303e5c5d"⟩,
   ⟨"US:170/f/11/A/i", "0cb1fb741e66cea961a6a5cb88060bacec4e5340b3524ed44d18d17408babd27"⟩,
   "Clause (i) shall not apply if it is shown that the failure to meet such requirements is due to reasonable cause and not to willful neglect.",
   ⟨.inl ⟨"170", [⟨"subsection", "f"⟩, ⟨"paragraph", "11"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "II"⟩]⟩, ⟨"170", [⟨"subsection", "f"⟩, ⟨"paragraph", "11"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "if it is shown that the failure to meet such requirements is due to reasonable cause and not to willful neglect", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e90 : Quoted :=
  ⟨⟨"US:170/g/2/B", "bb637f2987b7de38f02d580902d0fb791528ff8d7b5d48602692d85d8042a085"⟩,
   ⟨"US:170/g/1", "378d66e3eb57c6ba5c95583f61b29d4d9183905ba045ecd2afde0d4ad445ecf1"⟩,
   "Paragraph (1) shall not apply to any amount paid by the taxpayer within the taxable year if the taxpayer receives any money or other property as compensation or reimbursement for maintaining the individual in his household during the period described in paragraph (1).",
   ⟨.inl ⟨"170", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"170", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any amount paid by the taxpayer within the taxable year if the taxpayer receives any money or other property as compensation or reimbursement for maintaining the individual in his household during the period described in paragraph (1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e91 : Quoted :=
  ⟨⟨"US:170/h/7/D/i", "14385105b7b7f78fa8a6dbe86a5827ad8ac35d71d409291d1406580e8bd485a4"⟩,
   ⟨"US:170/h/7/A", "ccada88d99a55a32b3b2375354a56b837280d001506b931389686e89b6f77b12"⟩,
   "Subparagraph (A) shall not apply with respect to any contribution made by any partnership if substantially all of the partnership interests in such partnership are held, directly or indirectly, by an individual and members of the family of such individual.",
   ⟨.inl ⟨"170", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "i"⟩]⟩, ⟨"170", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any contribution made by any partnership if substantially all of the partnership interests in such partnership are held, directly or indirectly, by an individual and members of the family of such individual", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e92 : Quoted :=
  ⟨⟨"US:170/h/7/E", "073beecc4e8683309ef9a3bacc604989fbf7c61725df88a8669d7d1b93152663"⟩,
   ⟨"US:170/h/7/A", "ccada88d99a55a32b3b2375354a56b837280d001506b931389686e89b6f77b12"⟩,
   "Subparagraph (A) shall not apply to any qualified conservation contribution the conservation purpose of which is the preservation of any building which is a certified historic structure (as defined in paragraph (4)(C)).",
   ⟨.inl ⟨"170", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "E"⟩]⟩, ⟨"170", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any qualified conservation contribution the conservation purpose of which is the preservation of any building which is a certified historic structure (as defined in paragraph (4)(C))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e93 : Quoted :=
  ⟨⟨"US:175/c/3/B", "4b65f90267ad87f1133a68a148a55577635a688445c62fecc6941345e8fe8616"⟩,
   ⟨"US:175/a", "65f9e6dabd3389a1b38d6da10098d2e6804f6e4b6acfba9b6fb8ed6954bf7867"⟩,
   "Subsection (a) shall not apply to any expenditures in connection with the draining or filling of wetlands or land preparation for center pivot irrigation systems.",
   ⟨.inl ⟨"175", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"175", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any expenditures in connection with the draining or filling of wetlands or land preparation for center pivot irrigation systems", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e94 : Quoted :=
  ⟨⟨"US:179B/d", "43a50d8d5ad86a24c208149299acd349085e61388e54d9ebb77d26fe31c3fe9b"⟩,
   ⟨"US:280B", "58d1e70306a2b5f7d1d281eea86278e471b71a8ec6f75fbd186b985a45d86f20"⟩,
   "Section 280B shall not apply to amounts which are treated as expenses under this section.",
   ⟨.inl ⟨"179B", [⟨"subsection", "d"⟩]⟩, ⟨"280B", []⟩, .named true "", "to amounts which are treated as expenses under this section", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e95 : Quoted :=
  ⟨⟨"US:181/a/2/A", "52f07634f4c9b22287f88269eded7f09ae28ea1743eff599c192d91d4166cb05"⟩,
   ⟨"US:181/a/1", "a9fec69d377f4a7a7d6585a6c3ed49852496d1a96338636ac505bb59e0f95ae3"⟩,
   "Paragraph (1) shall not apply to so much of the aggregate cost of any qualified film or television production or any qualified live theatrical production as exceeds $15,000,000.",
   ⟨.inl ⟨"181", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"181", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to so much of the aggregate cost of any qualified film or television production or any qualified live theatrical production as exceeds $15,000,000", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e96 : Quoted :=
  ⟨⟨"US:181/a/2/C", "82d2d83f21950b965fecedc2bb817f06d91d48caf00e0ef041a3c146dbbff3da"⟩,
   ⟨"US:181/a/1", "a9fec69d377f4a7a7d6585a6c3ed49852496d1a96338636ac505bb59e0f95ae3"⟩,
   "Paragraph (1) shall not apply to so much of the aggregate cost of any qualified sound recording production, or to so much of the aggregate, cumulative cost of all such qualified sound recording productions in the taxable year, as exceeds $150,000.",
   ⟨.inl ⟨"181", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"181", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to so much of the aggregate cost of any qualified sound recording production, or to so much of the aggregate, cumulative cost of all such qualified sound recording productions in the taxable year, as exceeds $150,000", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e97 : Quoted :=
  ⟨⟨"US:197/f/9/D", "783e0a1236639edb6e99ac7af1dff9b5cf1cc1b3728593ef990b3cbd7d48ba57"⟩,
   ⟨"US:197/f/9/A", "dbe2d01e13d9ca6e91da79e94b81678abafe36ce8dab9908dde0aaf2a05fef0f"⟩,
   "Subparagraph (A) shall not apply to the acquisition of any property by the taxpayer if the basis of the property in the hands of the taxpayer is determined under section 1014(a).",
   ⟨.inl ⟨"197", [⟨"subsection", "f"⟩, ⟨"paragraph", "9"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"197", [⟨"subsection", "f"⟩, ⟨"paragraph", "9"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to the acquisition of any property by the taxpayer if the basis of the property in the hands of the taxpayer is determined under section 1014(a)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e98 : Quoted :=
  ⟨⟨"US:220/d/2/B/i", "3d3e1b41ec3181f6e93122dd45e31a6635e29ff0a290c590dfb0cd715c57f517"⟩,
   ⟨"US:220/d/2/A", "fa2af3f77bbc785a1f315decbbcb4e4ca526b87741866f06a73056f913f78f81"⟩,
   "Subparagraph (A) shall not apply to any payment for insurance.",
   ⟨.inl ⟨"220", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"220", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any payment for insurance", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e99 : Quoted :=
  ⟨⟨"US:220/f/4/B", "d0f23d2a79d8ee24989bd1a3937181b26d069b4b80d61fb9d8641d5ee1e85b67"⟩,
   ⟨"US:220/f/4/A", "a931624e57401dc194c74891095a226da7fbe76550f3673f6eaa41fcbd3bad67"⟩,
   "Subparagraph (A) shall not apply if the payment or distribution is made after the account holder becomes disabled within the meaning of section 72(m)(7) or dies.",
   ⟨.inl ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if the payment or distribution is made after the account holder becomes disabled within the meaning of section 72(m)(7) or dies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e100 : Quoted :=
  ⟨⟨"US:220/f/4/C", "62d45faafbd7908a8d551e9492f6be8956f35ff862444cdaf8476ab1e0df9b01"⟩,
   ⟨"US:220/f/4/A", "a931624e57401dc194c74891095a226da7fbe76550f3673f6eaa41fcbd3bad67"⟩,
   "Subparagraph (A) shall not apply to any payment or distribution after the date on which the account holder attains the age specified in section 1811 of the Social Security Act.",
   ⟨.inl ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any payment or distribution after the date on which the account holder attains the age specified in section 1811 of the Social Security Act", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e101 : Quoted :=
  ⟨⟨"US:220/f/5/A", "fa1325acb0bdbe93b1e9724e99d2b616d37a26754fa26b155a9794686817f5c4"⟩,
   ⟨"US:220/f/2", "4d8e8b4b8cd60ec4f41da7e5764903173ea642385064941f9d7deab31275703f"⟩,
   "Paragraph (2) shall not apply to any amount paid or distributed from an Archer MSA to the account holder to the extent the amount received is paid into an Archer MSA or a health savings account (as defined in section 223(d)) for the benefit of such holder not later than the 60th day after the day on which the holder receives the payment or distribution.",
   ⟨.inl ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "to any amount paid or distributed from an Archer MSA to the account holder to the extent the amount received is paid into an Archer MSA or a health savings account (as defined in section 223(d)) for the benefit of such holder not later than the 60th day after the day on which the holder receives the payment or distribution", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e102 : Quoted :=
  ⟨⟨"US:223/d/2/B", "e8ea0626f5c86e1f734b6475c5922ecec064794d1846fb494e63649bfcd79745"⟩,
   ⟨"US:223/d/2/A", "a8886bb738f5693ad6050b8540a2731d72416fa4aed030a53ef7fa458162ad62"⟩,
   "Subparagraph (A) shall not apply to any payment for insurance.",
   ⟨.inl ⟨"223", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"223", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any payment for insurance", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e103 : Quoted :=
  ⟨⟨"US:223/f/4/B", "15dc4299b09cc97f526dfb59946aaaccdfa6de1e277633bef17107b0bbae1cd3"⟩,
   ⟨"US:223/f/4/A", "aad2f15f19a296d8721f4204c4546b45ee53e0c63c48a2ee1db9e4e78bbd50c6"⟩,
   "Subparagraph (A) shall not apply if the payment or distribution is made after the account beneficiary becomes disabled within the meaning of section 72(m)(7) or dies.",
   ⟨.inl ⟨"223", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"223", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if the payment or distribution is made after the account beneficiary becomes disabled within the meaning of section 72(m)(7) or dies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e104 : Quoted :=
  ⟨⟨"US:223/f/4/C", "a292335253e09afa802b5af813222c77a353757e83c0454f0caac5d421db8f2d"⟩,
   ⟨"US:223/f/4/A", "aad2f15f19a296d8721f4204c4546b45ee53e0c63c48a2ee1db9e4e78bbd50c6"⟩,
   "Subparagraph (A) shall not apply to any payment or distribution after the date on which the account beneficiary attains the age specified in section 1811 of the Social Security Act.",
   ⟨.inl ⟨"223", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"223", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any payment or distribution after the date on which the account beneficiary attains the age specified in section 1811 of the Social Security Act", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e105 : Quoted :=
  ⟨⟨"US:223/f/5/A", "f6547a65ecc7e189267794e3c257db6391df5f02c7e446c385a03d8a646506b8"⟩,
   ⟨"US:223/f/2", "164320b0859d6663db1aebde2b297a2fd3fe9ee4b2ea71894c62ed0f79d24319"⟩,
   "Paragraph (2) shall not apply to any amount paid or distributed from a health savings account to the account beneficiary to the extent the amount received is paid into a health savings account for the benefit of such beneficiary not later than the 60th day after the day on which the beneficiary receives the payment or distribution.",
   ⟨.inl ⟨"223", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"223", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "to any amount paid or distributed from a health savings account to the account beneficiary to the extent the amount received is paid into a health savings account for the benefit of such beneficiary not later than the 60th day after the day on which the beneficiary receives the payment or distribution", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e106 : Quoted :=
  ⟨⟨"US:245A/e/1", "6afc8fccf3303aaddcc4945f37986db61df39280e3adb3122429cfc173320486"⟩,
   ⟨"US:245A/a", "3f2bc258284bdfe21bb856391cb976219903787f939fd552b2f8026ccb58e423"⟩,
   "Subsection (a) shall not apply to any dividend received by a United States shareholder from a controlled foreign corporation if the dividend is a hybrid dividend.",
   ⟨.inl ⟨"245A", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"245A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any dividend received by a United States shareholder from a controlled foreign corporation if the dividend is a hybrid dividend", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e107 : Quoted :=
  ⟨⟨"US:246/b/2", "1d11a33a508da0cbf1a4b5f77e26947c51e0a4d8f3ac4b679814859a223325e3"⟩,
   ⟨"US:246/b/1", "df42d786bd19f824c43caacd3e9d47c430d46670676802ad325716a6364395ed"⟩,
   "Paragraph (1) shall not apply for any taxable year for which there is a net operating loss (as determined under section 172).",
   ⟨.inl ⟨"246", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"246", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "for any taxable year for which there is a net operating loss (as determined under section 172)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e108 : Quoted :=
  ⟨⟨"US:246/c/3/B", "3606299def43eed96b7247b9a2792a370e03b3c9dec86ec3389e999c68d3c69f"⟩,
   ⟨"US:1223/3", "519fedcdfc968545e68ed0ff0cedf9f33a5d7e9d5a5e22d4e7bc271ed37cf94a"⟩,
   "paragraph (3) of section 1223 shall not apply.",
   ⟨.inl ⟨"246", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1223", [⟨"paragraph", "3"⟩]⟩, .relative "paragraph" false true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e109 : Quoted :=
  ⟨⟨"US:246/c/5/A/ii", "88b6e8afda62c5342c03547b5d030285e9ea662299c04cc6917fade5ec8ad324"⟩,
   ⟨"US:246/c/2", "c361991e9b2c0fc9f70ba56defe08215b776870d026c84b52a215af62243fbeb"⟩,
   "paragraph (2) shall not apply.",
   ⟨.inl ⟨"246", [⟨"subsection", "c"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"246", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" false false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e110 : Quoted :=
  ⟨⟨"US:263/h/5/B", "2a363337765c7de98196080411ae4e9234c927946e531fb03c1861f8e9b51b99"⟩,
   ⟨"US:263/h/5/A", "775cf6a3298948d5fb14da1140203de51e7a430eda575213aa3ab32bfd05918b"⟩,
   "Subparagraph (A) shall not apply if one or more payments or distributions is in respect of an extraordinary dividend.",
   ⟨.inl ⟨"263", [⟨"subsection", "h"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"263", [⟨"subsection", "h"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if one or more payments or distributions is in respect of an extraordinary dividend", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e111 : Quoted :=
  ⟨⟨"US:263A/d/1/B", "eef234078c4361f027651f012767a70d1fa279cb7d38ef2d67fc4475dfe0515e"⟩,
   ⟨"US:263A/d/1/A", "c9cc4421317799604038e2e3b6361fe29e810b49a15d63375e9611757c215e09"⟩,
   "Subparagraph (A) shall not apply to any corporation, partnership, or tax shelter required to use an accrual method of accounting under section 447 or 448(a)(3).",
   ⟨.inl ⟨"263A", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"263A", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any corporation, partnership, or tax shelter required to use an accrual method of accounting under section 447 or 448(a)(3)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e112 : Quoted :=
  ⟨⟨"US:263A/d/2/C/ii", "381580cb522caa83b95012a48fee423e72ba987d46c6af16adbe0c54f48eaf91"⟩,
   ⟨"US:263A/d/2/C/i", "ccc17469e8e7e1ed9a19c480ed60c6c8706fe23797ee85a7beefe6277580160a"⟩,
   "Clause (i) shall not apply to any cost paid or incurred after the date which is 10 years after the date of the enactment of the Tax Cuts and Jobs Act.",
   ⟨.inl ⟨"263A", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"263A", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any cost paid or incurred after the date which is 10 years after the date of the enactment of the Tax Cuts and Jobs Act", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e113 : Quoted :=
  ⟨⟨"US:263A/f/2/B", "2beb1b2f62428407b09e293857583b9b34a666a758338d1c6dbd41ee2c7382f2"⟩,
   ⟨"US:263A/f/2/A", "5ed9da2abd49c3948be4f441bd6ff2f5828642f6a79e4a7ee6263a4746e02051"⟩,
   "Subparagraph (A) shall not apply to any qualified residence interest (within the meaning of section 163(h)).",
   ⟨.inl ⟨"263A", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"263A", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any qualified residence interest (within the meaning of section 163(h))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e114 : Quoted :=
  ⟨⟨"US:264/e/1", "81a93c2e387c003e802f88c42a745803b9c4500eba61f57dea10e8b90cd1d64e"⟩,
   ⟨"US:264/a/4", "71efb33cc13777c871c5bd773b4ebc7aac68860874a1f827c7d65f1fe429c1e5"⟩,
   "Subsection (a)(4) shall not apply to any interest paid or accrued on any indebtedness with respect to policies or contracts covering an individual who is a key person to the extent that the aggregate amount of such indebtedness with respect to policies and contracts covering such individual does not exceed $50,000.",
   ⟨.inl ⟨"264", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"264", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩]⟩, .relative "subsection" true false, "to any interest paid or accrued on any indebtedness with respect to policies or contracts covering an individual who is a key person to the extent that the aggregate amount of such indebtedness with respect to policies and contracts covering such individual does not exceed $50,000", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e115 : Quoted :=
  ⟨⟨"US:264/f/4/B", "62e4d404e347d31245e9d1cfb1f43949ce122f7bcd49fe7439e7cec38266ee34"⟩,
   ⟨"US:264/f/1", "cda332ff6d4bb8cad3ddd8af6a4dc15dc5986b3c6a09cfec435260e141364ad3"⟩,
   "Paragraph (1) shall not apply to any annuity contract to which section 72(u) applies.",
   ⟨.inl ⟨"264", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"264", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any annuity contract to which section 72(u) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e116 : Quoted :=
  ⟨⟨"US:264/f/5/A/iii/I", "125c10b6004c61e3be9963df9cd86e91aaf8b8fe010fc8e6d54ac4bdda427505"⟩,
   ⟨"US:264/f/5/A/ii", "3d0782e28555dea749f28a76d65c057a2333a65c62e20fe9dcb0e7b221a595df"⟩,
   "Clause (ii) shall not apply to any trade or business carried on as a sole proprietorship and to any trade or business performing services as an employee.",
   ⟨.inl ⟨"264", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "iii"⟩, ⟨"subclause", "I"⟩]⟩, ⟨"264", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .relative "clause" true false, "to any trade or business carried on as a sole proprietorship and to any trade or business performing services as an employee", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e117 : Quoted :=
  ⟨⟨"US:267/d/2", "896782befe7fe1aeb750d38b599e5d0359a438af07eb37d36b5eaa58ae46de1d"⟩,
   ⟨"US:267/d/1", "452bd9651eabe7abed07c470b7046c046d0867e8b9a7ff05b245063969ebe975"⟩,
   "Paragraph (1) shall not apply if the loss sustained by the transferor is not allowable to the transferor as a deduction by reason of section 1091 (relating to wash sales).",
   ⟨.inl ⟨"267", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"267", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "if the loss sustained by the transferor is not allowable to the transferor as a deduction by reason of section 1091 (relating to wash sales)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e118 : Quoted :=
  ⟨⟨"US:267/d/3", "9d908e360f37c568bb77b2e7fc654f1c0152d180f24c3c319205c96e0b47b6c6"⟩,
   ⟨"US:267/d/1", "452bd9651eabe7abed07c470b7046c046d0867e8b9a7ff05b245063969ebe975"⟩,
   "Paragraph (1) shall not apply to the extent any loss sustained by the transferor (if allowed) would not be taken into account in determining a tax imposed under section 1 or 11 or a tax computed as provided by either of such sections.",
   ⟨.inl ⟨"267", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"267", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the extent any loss sustained by the transferor (if allowed) would not be taken into account in determining a tax imposed under section 1 or 11 or a tax computed as provided by either of such sections", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e119 : Quoted :=
  ⟨⟨"US:267/g", "e67e863d31807979019f0d3c657dd30ba00a9fea1ab3fac4684e1d5d35078932"⟩,
   ⟨"US:267/a/1", "c9de3504fadeff682caeaac881e45ce62ec49a4f5f3fafce05e14076ca7e3994"⟩,
   "Subsection (a)(1) shall not apply to any transfer described in section 1041(a) (relating to transfers of property between spouses or incident to divorce).",
   ⟨.inl ⟨"267", [⟨"subsection", "g"⟩]⟩, ⟨"267", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "subsection" true false, "to any transfer described in section 1041(a) (relating to transfers of property between spouses or incident to divorce)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e120 : Quoted :=
  ⟨⟨"US:269B/e/1", "e6765a7578c1d1fe807c1b08b6c7c0c238d3a8c137272a15f921c8528e405a10"⟩,
   ⟨"US:269B/a/1", "4853dbe4795ea421ecf41e4cd916b182fe4ddc682cd7319f0aecff279a4289a6"⟩,
   "Subsection (a)(1) shall not apply if it is established to the satisfaction of the Secretary that the domestic corporation and the foreign corporation referred to in such subsection are foreign owned.",
   ⟨.inl ⟨"269B", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"269B", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "subsection" true false, "if it is established to the satisfaction of the Secretary that the domestic corporation and the foreign corporation referred to in such subsection are foreign owned", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e121 : Quoted :=
  ⟨⟨"US:280A/b", "828666c716d6cc908976c4928eb2acd30723f10e7df04414258d46de4841cd82"⟩,
   ⟨"US:280A/a", "50458713f0f9ee918c897178ddd511006ff561ae2bcdb3c74456f24c9b45d218"⟩,
   "Subsection (a) shall not apply to any deduction allowable to the taxpayer without regard to its connection with his trade or business (or with his income-producing activity).",
   ⟨.inl ⟨"280A", [⟨"subsection", "b"⟩]⟩, ⟨"280A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any deduction allowable to the taxpayer without regard to its connection with his trade or business (or with his income-producing activity)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e122 : Quoted :=
  ⟨⟨"US:280A/c/3", "2e455ee70d502afd4f7678d24e03732acef83c83a71b5e3e6644c7226fa7d559"⟩,
   ⟨"US:280A/a", "50458713f0f9ee918c897178ddd511006ff561ae2bcdb3c74456f24c9b45d218"⟩,
   "Subsection (a) shall not apply to any item which is attributable to the rental of the dwelling unit or portion thereof (determined after the application of subsection (e)).",
   ⟨.inl ⟨"280A", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"280A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any item which is attributable to the rental of the dwelling unit or portion thereof (determined after the application of subsection (e))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e123 : Quoted :=
  ⟨⟨"US:280A/c/4/A", "d96abbdfc2dd4d04f73b05c503ddaeca72eb2c3a72c546c572c335755d381c71"⟩,
   ⟨"US:280A/a", "50458713f0f9ee918c897178ddd511006ff561ae2bcdb3c74456f24c9b45d218"⟩,
   "Subsection (a) shall not apply to any item to the extent that such item is allocable to the use of any portion of the dwelling unit on a regular basis in the taxpayer’s trade or business of providing day care for children, for individuals who have attained age 65, or for individuals who are physically or mentally incapable of caring for themselves.",
   ⟨.inl ⟨"280A", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"280A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any item to the extent that such item is allocable to the use of any portion of the dwelling unit on a regular basis in the taxpayer’s trade or business of providing day care for children, for individuals who have attained age 65, or for individuals who are physically or mentally incapable of caring for themselves", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e124 : Quoted :=
  ⟨⟨"US:280F/d/6/C/ii", "5f6dd155e263c27da8d7acf73641c87324ff3019912b4af95655908e77786dcc"⟩,
   ⟨"US:280F/d/6/C/i", "e22d3d729e27fefc5efa242ca6d158820bce7b6cf3bd0ff008d38f7e19edc26a"⟩,
   "Clause (i) shall not apply with respect to any aircraft if at least 25 percent of the total use of the aircraft during the taxable year consists of qualified business use not described in clause (i).",
   ⟨.inl ⟨"280F", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"280F", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "with respect to any aircraft if at least 25 percent of the total use of the aircraft during the taxable year consists of qualified business use not described in clause (i)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e125 : Quoted :=
  ⟨⟨"US:291/c/2", "850dead396070078c839d2c2aa1d94e94971f9be5f8a79db2b400d6519c1996e"⟩,
   ⟨"US:291/a/1", "80f6ef48f55cdecdf16470a1f4ab82cc096a71952b109a4c8f3b0589d2c78564"⟩,
   "Subsection (a)(1) shall not apply to any section 1250 property which is part of a certified pollution control facility (within the meaning of section 169(d)(1)) with respect to which an election under section 169 was made.",
   ⟨.inl ⟨"291", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"291", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "subsection" true false, "to any section 1250 property which is part of a certified pollution control facility (within the meaning of section 169(d)(1)) with respect to which an election under section 169 was made", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e126 : Quoted :=
  ⟨⟨"US:306/g/3", "2a885e583d41ab71975bb97781762e8985c45c8eaa090e962bf897255473a23f"⟩,
   ⟨"US:306/c/2", "6b8c290f54f290c3e317c57f12d351b3d2947f051bf204e4b15f228641325554"⟩,
   "subsection (c)(2) shall not apply unless the stock meets the requirements of such subsection both at the time of such distribution and at the time of such change.",
   ⟨.inl ⟨"306", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"306", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "subsection" false false, "", "the stock meets the requirements of such subsection both at the time of such distribution and at the time of such change"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e127 : Quoted :=
  ⟨⟨"US:331/b", "51f73a99fe19b664f44837c2721b201311c0aa0ccea55452451872cf5dbc0ec7"⟩,
   ⟨"US:301", "287686850396eda5421b9ad978c9c11aef783b8ac5f46df50db2b6fe5ef8aec7"⟩,
   "Section 301 (relating to effects on shareholder of distributions of property) shall not apply to any distribution of property (other than a distribution referred to in paragraph (2)(B) of section 316(b)) in complete liquidation.",
   ⟨.inl ⟨"331", [⟨"subsection", "b"⟩]⟩, ⟨"301", []⟩, .named true "effects on shareholder of distributions of property", "to any distribution of property (other than a distribution referred to in paragraph (2)(B) of section 316(b)) in complete liquidation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e128 : Quoted :=
  ⟨⟨"US:337/b/2/B/i", "411b36ba97c605ecf6f5dc287113d97f53feefcde77d19bace9960a57e4c771e"⟩,
   ⟨"US:337/b/2/A", "f85eb6ea091b8c9aabf77c3c348369748ec9ca98ae8d2e435cafecd4b68d6eae"⟩,
   "Subparagraph (A) shall not apply to any distribution of property to an organization described in section 511(a)(2) if, immediately after such distribution, such organization uses such property in an activity the income from which is subject to tax under section 511(a).",
   ⟨.inl ⟨"337", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"337", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any distribution of property to an organization described in section 511(a)(2) if, immediately after such distribution, such organization uses such property in an activity the income from which is subject to tax under section 511(a)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e129 : Quoted :=
  ⟨⟨"US:354/a/2/C/ii/I", "3ccd5911b3b3d48d1019b94185d333029dcd59ae5677a2e628beb9f78ebfb008"⟩,
   ⟨"US:354/a/2/C/i", "293c606c0aec984c3d2d4815e51f0999985fea9ee59f2f6d705dbea5808dd08a"⟩,
   "Clause (i) shall not apply in the case of a recapitalization under section 368(a)(1)(E) of a family-owned corporation.",
   ⟨.inl ⟨"354", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "I"⟩]⟩, ⟨"354", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "in the case of a recapitalization under section 368(a)(1)(E) of a family-owned corporation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e130 : Quoted :=
  ⟨⟨"US:355/e/4/B", "0cd2f6897a7ebe9ed4921bacf25085c396897eb4dc48cd87e47648a45a48ee1d"⟩,
   ⟨"US:355/e/1", "593bcbb89fc97c2c4de487fa6b5f3f30d018cfd81395d536a7b14b78df471bf7"⟩,
   "Paragraph (1) shall not apply to any distribution made in a title 11 or similar case (as defined in section 368(a)(3)).",
   ⟨.inl ⟨"355", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"355", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any distribution made in a title 11 or similar case (as defined in section 368(a)(3))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e131 : Quoted :=
  ⟨⟨"US:355/h/2/A", "b26bdc96498d8f02ae9ebe123689ee053bb722564d7fa5747a53d4e402abb0bf"⟩,
   ⟨"US:355/h/1", "1b4fc448bcfbd9e0a35ec1bc327750036c2b9f590b69f00a6b6197bc4a2653b6"⟩,
   "Paragraph (1) shall not apply to any distribution if, immediately after the distribution, the distributing corporation and the controlled corporation are both real estate investment trusts.",
   ⟨.inl ⟨"355", [⟨"subsection", "h"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"355", [⟨"subsection", "h"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any distribution if, immediately after the distribution, the distributing corporation and the controlled corporation are both real estate investment trusts", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e132 : Quoted :=
  ⟨⟨"US:357/c/3/B", "6994c1a7ea925804e3ebeaa91dcdf61da9250d477018eac7d0da848e9deae793"⟩,
   ⟨"US:357/c/3/A", "5b0026a43c9754460b1535b9a747c5f99fedc3c7227448182f7f00b9b19afa6c"⟩,
   "Subparagraph (A) shall not apply to any liability to the extent that the incurrence of the liability resulted in the creation of, or an increase in, the basis of any property.",
   ⟨.inl ⟨"357", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"357", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any liability to the extent that the incurrence of the liability resulted in the creation of, or an increase in, the basis of any property", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e133 : Quoted :=
  ⟨⟨"US:358/d/2", "f02c993311c30a67b709f83c9a886cc47aae7ce7c17e40128dcf79e4f3934749"⟩,
   ⟨"US:358/d/1", "0fa73a873b7082e183f889de4b34969daa98c9d252e25389d4302ad14245742e"⟩,
   "Paragraph (1) shall not apply to the amount of any liability excluded under section 357(c)(3).",
   ⟨.inl ⟨"358", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"358", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the amount of any liability excluded under section 357(c)(3)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e134 : Quoted :=
  ⟨⟨"US:367/a/5", "e826e4eaa5c0bd3c3d951ec399b1b6cb63fdeea2ce4fdfde508d52d75a57a8ec"⟩,
   ⟨"US:367/a/1", "359d1ed8dd7cec94a414363b41b527cd1e8683acacde57e922b3c9f25dc7995c"⟩,
   "Paragraph (1) shall not apply to the transfer of any property which the Secretary, in order to carry out the purposes of this subsection, designates by regulation.",
   ⟨.inl ⟨"367", [⟨"subsection", "a"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"367", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the transfer of any property which the Secretary, in order to carry out the purposes of this subsection, designates by regulation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e135 : Quoted :=
  ⟨⟨"US:382/n/2", "ac1ebf7393b4211be2cc8405baf301efdc4a8dfe4d0318dd0fe8677c641426da"⟩,
   ⟨"US:382/n/1", "1bc3f6cc3ead52b581c1a1e8ffe87deb2890a420cd40242509a9a6b042cbe7fe"⟩,
   "Paragraph (1) shall not apply in the case of any subsequent ownership change unless such ownership change is described in such paragraph.",
   ⟨.inl ⟨"382", [⟨"subsection", "n"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"382", [⟨"subsection", "n"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "in the case of any subsequent ownership change", "such ownership change is described in such paragraph"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e136 : Quoted :=
  ⟨⟨"US:382/n/3/A", "d600e39e822c74fb7bd85e9e9a9bc4c5f528001eeeef6dad0907a58bc186751c"⟩,
   ⟨"US:382/n/1", "1bc3f6cc3ead52b581c1a1e8ffe87deb2890a420cd40242509a9a6b042cbe7fe"⟩,
   "Paragraph (1) shall not apply in the case of any ownership change if, immediately after such ownership change, any person (other than a voluntary employees’ beneficiary association under section 501(c)(9)) owns stock of the new loss corporation possessing 50 percent or more of the total combined voting power of all classes of stock entitled to vote, or of the total value of the stock of such corporation.",
   ⟨.inl ⟨"382", [⟨"subsection", "n"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"382", [⟨"subsection", "n"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "in the case of any ownership change if, immediately after such ownership change, any person (other than a voluntary employees’ beneficiary association under section 501(c)(9)) owns stock of the new loss corporation possessing 50 percent or more of the total combined voting power of all classes of stock entitled to vote, or of the total value of the stock of such corporation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e137 : Quoted :=
  ⟨⟨"US:384/b/1", "f749b086adc9f492c1d48cb57e3ecfd9163b596a93663ebf16bb0b8026bb5564"⟩,
   ⟨"US:384/a", "8f228831e9220bcc924178a5782712abc5ddca477f32b7b91691ae18a6bf8316"⟩,
   "Subsection (a) shall not apply to the preacquisition loss of any corporation if such corporation and the gain corporation were members of the same controlled group at all times during the 5-year period ending on the acquisition date.",
   ⟨.inl ⟨"384", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"384", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to the preacquisition loss of any corporation if such corporation and the gain corporation were members of the same controlled group at all times during the 5-year period ending on the acquisition date", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e138 : Quoted :=
  ⟨⟨"US:401/a/35/H/i/II", "2abf1392741087de9eea89f97ec2e844373184be8d5286a6c3a5afaea8f3c36a"⟩,
   ⟨"US:401/a/35/H/i/I", "4e67c3d6665f1bb3989d2f2c131acffa826d108c460267962bc2d14b703c883a"⟩,
   "Subclause (I) shall not apply to an applicable individual who is a participant who has attained age 55 and completed at least 3 years of service before the first plan year beginning after December 31, 2005 .",
   ⟨.inl ⟨"401", [⟨"subsection", "a"⟩, ⟨"paragraph", "35"⟩, ⟨"subparagraph", "H"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "II"⟩]⟩, ⟨"401", [⟨"subsection", "a"⟩, ⟨"paragraph", "35"⟩, ⟨"subparagraph", "H"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "I"⟩]⟩, .relative "subclause" true false, "to an applicable individual who is a participant who has attained age 55 and completed at least 3 years of service before the first plan year beginning after December 31, 2005 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e139 : Quoted :=
  ⟨⟨"US:401/k/12/F/ii", "2f76c07baa37a6e3bcc9c45c5885eaefc47ff833b57e05b42cc4edc81dfee2f4"⟩,
   ⟨"US:401/k/12/F/i", "cb06b9f508c06108fe63f25825442776f4d35746c47b4d091ab4fae4031b1956"⟩,
   "Clause (i) shall not apply to any plan year if the plan provided at any time during the plan year that the requirements of subparagraph (B) or paragraph (13)(D)(i)(I) applied to the plan year.",
   ⟨.inl ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "12"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "12"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any plan year if the plan provided at any time during the plan year that the requirements of subparagraph (B) or paragraph (13)(D)(i)(I) applied to the plan year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e140 : Quoted :=
  ⟨⟨"US:401/k/12/F/iii", "301534e944fc0dc8f94d2d5523104622ae05d0e6244f09bf88457d7e17bc3113"⟩,
   ⟨"US:401/k/12/F/i/II", "05e0f60db6348410102c944334a8530f07877e2c0bccbcf5cb7d8a10a35a3941"⟩,
   "Clause (i)(II) shall not apply to an arrangement unless the amount of the contributions described in subparagraph (C) which the employer is required to make under the arrangement for the plan year with respect to any employee is an amount equal to at least 4 percent of the employee’s compensation.",
   ⟨.inl ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "12"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "12"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "II"⟩]⟩, .relative "clause" true false, "to an arrangement", "the amount of the contributions described in subparagraph (C) which the employer is required to make under the arrangement for the plan year with respect to any employee is an amount equal to at least 4 percent of the employee’s compensation"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e141 : Quoted :=
  ⟨⟨"US:401/k/13/F/ii", "262789be743b18137aabc486d87f3182033c6ac85fe6b43b7952ab9aa0eb7c11"⟩,
   ⟨"US:401/k/13/F/i", "1d30b9a5fff16ac92c7d459559d4c9113794820fb6933c2f8e198710a21be5f6"⟩,
   "Clause (i) shall not apply to any plan year if the plan provided at any time during the plan year that the requirements of subparagraph (D)(i)(I) or paragraph (12)(B) applied to the plan year.",
   ⟨.inl ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "13"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "13"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any plan year if the plan provided at any time during the plan year that the requirements of subparagraph (D)(i)(I) or paragraph (12)(B) applied to the plan year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e142 : Quoted :=
  ⟨⟨"US:401/k/13/F/iii", "805ab700aa9e549e6c3e3564e4f6be90b668eb8509fe901578e9e560269f34d0"⟩,
   ⟨"US:401/k/13/F/i/II", "8f1b26a561e10a199c80c75a04c41b8880da27b57c764bbd7b97c803be2b0e08"⟩,
   "Clause (i)(II) shall not apply to an arrangement unless the amount of the contributions described in subparagraph (D)(i)(II) which the employer is required to make under the arrangement for the plan year with respect to any employee is an amount equal to at least 4 percent of the employee’s compensation.",
   ⟨.inl ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "13"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "13"⟩, ⟨"subparagraph", "F"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "II"⟩]⟩, .relative "clause" true false, "to an arrangement", "the amount of the contributions described in subparagraph (D)(i)(II) which the employer is required to make under the arrangement for the plan year with respect to any employee is an amount equal to at least 4 percent of the employee’s compensation"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e143 : Quoted :=
  ⟨⟨"US:401/k/15/A", "3fc5a7e51b80e8faaab1b9db415c2c6d09d57c4b23bffba297295683283d37df"⟩,
   ⟨"US:401/k/2/D/ii", "f65643a9bb299722b214d6bda31c365dbd7510548cbbb7a00dd596241cee63ab"⟩,
   "Paragraph (2)(D)(ii) shall not apply to an employee unless the employee has met the requirement of section 410(a)(1)(A)(i) by the close of the last of the 12-month periods described in such paragraph.",
   ⟨.inl ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "15"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩]⟩, .relative "paragraph" true false, "to an employee", "the employee has met the requirement of section 410(a)(1)(A)(i) by the close of the last of the 12-month periods described in such paragraph"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e144 : Quoted :=
  ⟨⟨"US:401/k/15/C", "f96b83db16acd036b258d2a3e38583cb8b5dd29f27250423324888fbdc060b50"⟩,
   ⟨"US:401/k/2/D/ii", "f65643a9bb299722b214d6bda31c365dbd7510548cbbb7a00dd596241cee63ab"⟩,
   "Paragraph (2)(D)(ii) shall not apply to employees described in section 410(b)(3).",
   ⟨.inl ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "15"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"401", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩]⟩, .relative "paragraph" true false, "to employees described in section 410(b)(3)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e145 : Quoted :=
  ⟨⟨"US:404/b/2/B", "1fcf2d46fac0168efa3821df951f7005f8d16d0f3f6368148914e20e6b99a2d6"⟩,
   ⟨"US:404/b/2/A", "c9c0cb9cfad7843ad51bbe745a0c3cb8e57a3e01f44f7208c53497e1153147a2"⟩,
   "Subparagraph (A) shall not apply to any benefit provided through a welfare benefit fund (as defined in section 419(e)).",
   ⟨.inl ⟨"404", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"404", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any benefit provided through a welfare benefit fund (as defined in section 419(e))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e146 : Quoted :=
  ⟨⟨"US:404/g/3/C", "d4a64d5419b0a9ce14f9089aea7004dd1b7e135c87e3473e8078bea4173799d8"⟩,
   ⟨"US:404/g/3/A", "7e90d2c4d47de93ff0774a9cde6356e2cf53e536fd1c387d8831f64ca4b209c2"⟩,
   "Subparagraph (A) shall not apply to any payment described in paragraph (1) which is made under section 4062(c) of such Act and such payment shall be deductible at such time as may be prescribed in regulations which are based on principles similar to the principles of subsection (a)(1)(A).",
   ⟨.inl ⟨"404", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"404", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any payment described in paragraph (1) which is made under section 4062(c) of such Act and such payment shall be deductible at such time as may be prescribed in regulations which are based on principles similar to the principles of subsection (a)(1)(A)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e147 : Quoted :=
  ⟨⟨"US:408/k/6/A/ii", "464cd1dbf8fff388d0adc9483fc6f6df7dfc00687b638da31a31310e2cf9c0d4"⟩,
   ⟨"US:408/k/6/A/i", "ab4de944c1bb620dfefe758b0c09b80a36edba814e61adb7b795988fbf8dd037"⟩,
   "Clause (i) shall not apply to a simplified employee pension unless an election described in clause (i)(I) is made or is in effect with respect to not less than 50 percent of the employees of the employer eligible to participate.",
   ⟨.inl ⟨"408", [⟨"subsection", "k"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"408", [⟨"subsection", "k"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to a simplified employee pension", "an election described in clause (i)(I) is made or is in effect with respect to not less than 50 percent of the employees of the employer eligible to participate"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e148 : Quoted :=
  ⟨⟨"US:408/k/6/A/iv", "7e7a79b56cf795340e1a8968fc42752da2ff5ac2564e8fa49c6c72f6bf95b54b"⟩,
   ⟨"US:408/k/6/A/i", "ab4de944c1bb620dfefe758b0c09b80a36edba814e61adb7b795988fbf8dd037"⟩,
   "Clause (i) shall not apply to a simplified employee pension unless the requirements of section 401(a)(30) are met.",
   ⟨.inl ⟨"408", [⟨"subsection", "k"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "iv"⟩]⟩, ⟨"408", [⟨"subsection", "k"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to a simplified employee pension", "the requirements of section 401(a)(30) are met"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e149 : Quoted :=
  ⟨⟨"US:408A/c/5/B/ii", "941a6ab22d426d04b179de5994b096e411bb04511f7a46fd2b5fed6f6c4720f3"⟩,
   ⟨"US:408A/c/5/B/i", "5df431f7640a4d040f07a6af758e500b789c2bad037db8125f7227da9cba48cc"⟩,
   "Clause (i) shall not apply to any qualified rollover contribution described in subsection (e)(1)(C).",
   ⟨.inl ⟨"408A", [⟨"subsection", "c"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"408A", [⟨"subsection", "c"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any qualified rollover contribution described in subsection (e)(1)(C)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e150 : Quoted :=
  ⟨⟨"US:408A/d/6/B/i", "50801ed0c805c93bf856d928e53aadcc93ace29b5d09ba8587c930883fd50613"⟩,
   ⟨"US:408A/d/6/A", "2866668239105f33bd0862edc2e64f643a72936111fd7d6115288875fab54b28"⟩,
   "Subparagraph (A) shall not apply to the transfer of any contribution unless such transfer is accompanied by any net income allocable to such contribution.",
   ⟨.inl ⟨"408A", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"408A", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to the transfer of any contribution", "such transfer is accompanied by any net income allocable to such contribution"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e151 : Quoted :=
  ⟨⟨"US:408A/d/6/B/iii", "2d04701519b0edfd276f2679e9464ff9d94ee8982f28e41c1a362629e7205d44"⟩,
   ⟨"US:408A/d/6/A", "2866668239105f33bd0862edc2e64f643a72936111fd7d6115288875fab54b28"⟩,
   "Subparagraph (A) shall not apply in the case of a qualified rollover contribution to which subsection (d)(3) applies (including by reason of subparagraph (C) thereof).",
   ⟨.inl ⟨"408A", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"408A", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "in the case of a qualified rollover contribution to which subsection (d)(3) applies (including by reason of subparagraph (C) thereof)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e152 : Quoted :=
  ⟨⟨"US:408A/e/2/B", "37b2b2ad68ba582b543f5dea03d742719fea0ae87b34e3aeb84a47ba03d7aa80"⟩,
   ⟨"US:408/d/3/B", "2b22d35be5695f0e9fe0ee1f02b10272759a4b4298d396989c97621394382aec"⟩,
   "Section 408(d)(3)(B) shall not apply with respect to amounts treated as a rollover by subparagraph (A).",
   ⟨.inl ⟨"408A", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"408", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, .named true "", "with respect to amounts treated as a rollover by subparagraph (A)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e153 : Quoted :=
  ⟨⟨"US:409/h/7", "37f9844a28af9d628e041b71c22cd7ea4cbbc381ebc11253fcee0d8ee333c578"⟩,
   ⟨"US:409/h/1/A", "438e540001486cc5498a78c7b6b77f139217b0b797ae7a92b2180755f778c8bd"⟩,
   "Paragraph (1)(A) shall not apply with respect to the portion of the participant’s account which the employee elected to have reinvested under section 401(a)(28)(B) or subparagraph (B) or (C) of section 401(a)(35).",
   ⟨.inl ⟨"409", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩]⟩, ⟨"409", [⟨"subsection", "h"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "paragraph" true false, "with respect to the portion of the participant’s account which the employee elected to have reinvested under section 401(a)(28)(B) or subparagraph (B) or (C) of section 401(a)(35)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e154 : Quoted :=
  ⟨⟨"US:410/b/5/B", "fd97bb9ce00a022b58975cd91ee4899394e64bd62963826d16d7a7bc06ae1ff8"⟩,
   ⟨"US:410/b/5/A", "a6b53d25ee78cde3e2abdc993d525bc4bdd7fcc227eb18d4de77f5b3e8d9729e"⟩,
   "Subparagraph (A) shall not apply with respect to any plan maintained by an employer unless such plan benefits such employees as qualify under a classification set up by the employer and found by the Secretary not to be discriminatory in favor of highly compensated employees.",
   ⟨.inl ⟨"410", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"410", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any plan maintained by an employer", "such plan benefits such employees as qualify under a classification set up by the employer and found by the Secretary not to be discriminatory in favor of highly compensated employees"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e155 : Quoted :=
  ⟨⟨"US:411/d/2", "5802682b8483fe283e62ebc9659cceb1eb46fe3e23683f91ec097b72fdddb904"⟩,
   ⟨"US:411/a", "b5ebfa39b344a0a8d09374ff388922d35b140454b7551ef2dc0904ff40e9fbfe"⟩,
   "Subsection (a) shall not apply to benefits which may not be provided for designated employees in the event of early termination of the plan under provisions of the plan adopted pursuant to regulations prescribed by the Secretary to preclude the discrimination prohibited by section 401(a)(4).",
   ⟨.inl ⟨"411", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"411", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to benefits which may not be provided for designated employees in the event of early termination of the plan under provisions of the plan adopted pursuant to regulations prescribed by the Secretary to preclude the discrimination prohibited by section 401(a)(4)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e156 : Quoted :=
  ⟨⟨"US:414/v/7/C", "a799f69bb9d70dccee854b30c805c44a4852573f74f62e589134722ff27bbc58"⟩,
   ⟨"US:414/v/7/A", "8a0aa3516525535c2c3c7a6a48988e48ac1997007244f3b3550251028f28085a"⟩,
   "Subparagraph (A) shall not apply in the case of an applicable employer plan described in paragraph (6)(A)(iv).",
   ⟨.inl ⟨"414", [⟨"subsection", "v"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"414", [⟨"subsection", "v"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "in the case of an applicable employer plan described in paragraph (6)(A)(iv)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e157 : Quoted :=
  ⟨⟨"US:414/w/2/B", "99af375acccc177e3adec829306f0f2baafa6814a98cba48e5189c3a7b768a5f"⟩,
   ⟨"US:414/w/2/A", "75bf4813ee71bb017d4b34e7425feb2ed6b38e246b049cd1472c5177525c5acc"⟩,
   "Subparagraph (A) shall not apply to an election by an employee unless the election is made no later than the date which is 90 days after the date of the first elective contribution with respect to the employee under the arrangement.",
   ⟨.inl ⟨"414", [⟨"subsection", "w"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"414", [⟨"subsection", "w"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to an election by an employee", "the election is made no later than the date which is 90 days after the date of the first elective contribution with respect to the employee under the arrangement"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e158 : Quoted :=
  ⟨⟨"US:414/w/2/C", "9002e990a35dbb5ef05ef44ae69b1f402bcca1aca5c265e7d166e31989a0c46a"⟩,
   ⟨"US:414/w/2/A", "75bf4813ee71bb017d4b34e7425feb2ed6b38e246b049cd1472c5177525c5acc"⟩,
   "Subparagraph (A) shall not apply to any election by an employee unless the amount of any distribution by reason of the election is equal to the amount of elective contributions made with respect to the first payroll period to which the eligible automatic contribution arrangement applies to the employee and any succeeding payroll period beginning before the effective date of the election (and earnings attributable thereto).",
   ⟨.inl ⟨"414", [⟨"subsection", "w"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"414", [⟨"subsection", "w"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any election by an employee", "the amount of any distribution by reason of the election is equal to the amount of elective contributions made with respect to the first payroll period to which the eligible automatic contribution arrangement applies to the employee and any succeeding payroll period beginning before the effective date of the election (and earnings attributable thereto)"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e159 : Quoted :=
  ⟨⟨"US:414/x/6/A", "4f74883c374058d7b135de3791375ae78b81484a037316a84c18e5a0330236fa"⟩,
   ⟨"US:414/k", "3151e705dcd53247dec6212b917a70a01a56df44933d4d35fd31132932648700"⟩,
   "Section 414(k) shall not apply to an eligible combined plan.",
   ⟨.inl ⟨"414", [⟨"subsection", "x"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"414", [⟨"subsection", "k"⟩]⟩, .named true "", "to an eligible combined plan", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e160 : Quoted :=
  ⟨⟨"US:414/z/2", "2626709e68a64c0f251294764feb23d54542685238589e92dfad347386b09d4b"⟩,
   ⟨"US:414/z/1", "449a835b7e07b3b8d27a3ccf4f652b48af12aea1edc59bf8f989c59b9489574b"⟩,
   "Paragraph (1) shall not apply to a transfer or merger unless the participant’s or beneficiary’s total accrued benefit immediately after the transfer or merger is equal to or greater than the participant’s or beneficiary’s total accrued benefit immediately before the transfer or merger, and such total accrued benefit is nonforfeitable after the transfer or merger.",
   ⟨.inl ⟨"414", [⟨"subsection", "z"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"414", [⟨"subsection", "z"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a transfer or merger", "the participant’s or beneficiary’s total accrued benefit immediately after the transfer or merger is equal to or greater than the participant’s or beneficiary’s total accrued benefit immediately before the transfer or merger, and such total accrued benefit is nonforfeitable after the transfer or merger"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e161 : Quoted :=
  ⟨⟨"US:414A/c/1", "11025c2d2d8710c1fd3cdbebf7bc6e1eaee47a8f01b7bfc329e96ec758d936b3"⟩,
   ⟨"US:414A/a", "22cfcedce29ee2e65c1eeacb0e512d0cce0e74e9e0fc8e8415829aba68264055"⟩,
   "Subsection (a) shall not apply to any simple plan (within the meaning of section 401(k)(11)).",
   ⟨.inl ⟨"414A", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"414A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any simple plan (within the meaning of section 401(k)(11))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e162 : Quoted :=
  ⟨⟨"US:414A/c/2/B", "6efb7d126b0018680ddbb4bfd5df31039cff09554e294626700cedc26f4e3108"⟩,
   ⟨"US:414A/c/2/A", "1252c2422ada5935023572cfea26672fd53b0cbabf7f1e944a244ef5b64bdfef"⟩,
   "Subparagraph (A) shall not apply in the case of an employer adopting after such date of enactment a plan maintained by more than one employer, and subsection (a) shall apply with respect to such employer as if such plan were a single plan.",
   ⟨.inl ⟨"414A", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"414A", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "in the case of an employer adopting after such date of enactment a plan maintained by more than one employer, and subsection (a) shall apply with respect to such employer as if such plan were a single plan", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e163 : Quoted :=
  ⟨⟨"US:414A/c/3", "0adce2c5dc6a019822bd679b48b2f4e82a3b0a8e7fe790d33526b018ff751647"⟩,
   ⟨"US:414A/a", "22cfcedce29ee2e65c1eeacb0e512d0cce0e74e9e0fc8e8415829aba68264055"⟩,
   "Subsection (a) shall not apply to any governmental plan (within the meaning of section 414(d)) or any church plan (within the meaning of section 414(e)).",
   ⟨.inl ⟨"414A", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"414A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any governmental plan (within the meaning of section 414(d)) or any church plan (within the meaning of section 414(e))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e164 : Quoted :=
  ⟨⟨"US:414A/c/4/A", "ffc42a0f2000538c18145a4d7d50ea7596885246dd19a225d4aa3dd1a134f298"⟩,
   ⟨"US:414A/a", "22cfcedce29ee2e65c1eeacb0e512d0cce0e74e9e0fc8e8415829aba68264055"⟩,
   "Subsection (a) shall not apply to any qualified cash or deferred arrangement, or any annuity contract purchased under a plan, while the employer maintaining such plan (and any predecessor employer) has been in existence for less than 3 years.",
   ⟨.inl ⟨"414A", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"414A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any qualified cash or deferred arrangement, or any annuity contract purchased under a plan, while the employer maintaining such plan (and any predecessor employer) has been in existence for less than 3 years", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e165 : Quoted :=
  ⟨⟨"US:414A/c/4/B", "2b2932fed1a2fac72e606d87993683fbdcd7b0115330437942976b6492f9739e"⟩,
   ⟨"US:414A/a", "22cfcedce29ee2e65c1eeacb0e512d0cce0e74e9e0fc8e8415829aba68264055"⟩,
   "Subsection (a) shall not apply to any qualified cash or deferred arrangement, or any annuity contract purchased under a plan, earlier than the date that is 1 year after the close of the first taxable year with respect to which the employer maintaining the plan normally employed more than 10 employees.",
   ⟨.inl ⟨"414A", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"414A", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any qualified cash or deferred arrangement, or any annuity contract purchased under a plan, earlier than the date that is 1 year after the close of the first taxable year with respect to which the employer maintaining the plan normally employed more than 10 employees", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e166 : Quoted :=
  ⟨⟨"US:422/c/5", "7baad99850608c2c67e292af1c4899794b808d3591dba804ac7391c638917a2b"⟩,
   ⟨"US:422/b/6", "ca82ff2d792b01e80c5491be37b862fe2fa59052ecc53e017b3a618313f39fc1"⟩,
   "Subsection (b)(6) shall not apply if at the time such option is granted the option price is at least 110 percent of the fair market value of the stock subject to the option and such option by its terms is not exercisable after the expiration of 5 years from the date such option is granted.",
   ⟨.inl ⟨"422", [⟨"subsection", "c"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"422", [⟨"subsection", "b"⟩, ⟨"paragraph", "6"⟩]⟩, .relative "subsection" true false, "if at the time such option is granted the option price is at least 110 percent of the fair market value of the stock subject to the option and such option by its terms is not exercisable after the expiration of 5 years from the date such option is granted", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e167 : Quoted :=
  ⟨⟨"US:430/m/4/D", "d27b63149aa3d3b7b3487d7271c8250e96faf2f6517e3639d370cf8269c1140c"⟩,
   ⟨"US:430/i", "3fd2beab5e33b62d9943dfbe753f925c3a85c6e507d1ee3c8f8f264e3ce4825f"⟩,
   "Subsection (i) shall not apply.",
   ⟨.inl ⟨"430", [⟨"subsection", "m"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"430", [⟨"subsection", "i"⟩]⟩, .relative "subsection" true false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e168 : Quoted :=
  ⟨⟨"US:432/f/2/B", "07ebbd08fc297ebb5f05811485300377b30b3b8cb8081be6aa990a77aa7881b9"⟩,
   ⟨"US:432/f/2/A", "4efb799ae253600b7962a21217f76504ec93875a7a6352c5b9db89d6fc5fa48a"⟩,
   "Subparagraph (A) shall not apply to a benefit which under section 411(a)(11) may be immediately distributed without the consent of the participant or to any makeup payment in the case of a retroactive annuity starting date or any similar payment of benefits owed with respect to a prior period.",
   ⟨.inl ⟨"432", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"432", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to a benefit which under section 411(a)(11) may be immediately distributed without the consent of the participant or to any makeup payment in the case of a retroactive annuity starting date or any similar payment of benefits owed with respect to a prior period", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e169 : Quoted :=
  ⟨⟨"US:436/f/3/B", "92af84bc0e1bc6eb1a32fa19d6f4339763f94cba8f4b0c225afbdecc5027f08e"⟩,
   ⟨"US:436/f/3/A", "9d970c5a027cce52bd0039fcf881aed02c8cf9fb4c51e9ce604c67e17dc5d5ac"⟩,
   "Subparagraph (A) shall not apply with respect to a benefit limitation for any plan year if the application of subparagraph (A) would not result in the benefit limitation not applying for such plan year.",
   ⟨.inl ⟨"436", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"436", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to a benefit limitation for any plan year if the application of subparagraph (A) would not result in the benefit limitation not applying for such plan year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e170 : Quoted :=
  ⟨⟨"US:444/d/3/B", "392e6aba65b78004facef2c08150e240ba939dbc2ca8e71c887ebbdbcc73bd2e"⟩,
   ⟨"US:444/d/3/A", "c0250fd043a9086f43ecf580212574a05937a19d63daa8fc02b21a179b44549a"⟩,
   "Subparagraph (A) shall not apply to any tiered structure which consists only of partnerships or S corporations (or both) all of which have the same taxable year.",
   ⟨.inl ⟨"444", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"444", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any tiered structure which consists only of partnerships or S corporations (or both) all of which have the same taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e171 : Quoted :=
  ⟨⟨"US:451/k/11", "dcab1293314edfb44d2d2a150eca6e6113d400787a710edc89039815a98a14c3"⟩,
   ⟨"US:453", "3ef89461884defc60f4a0ae91afdf90de55a170bfad3a4581800c3110538c60d"⟩,
   "Section 453 shall not apply to any qualifying electric transmission transaction with respect to which an election to apply this subsection is made.",
   ⟨.inl ⟨"451", [⟨"subsection", "k"⟩, ⟨"paragraph", "11"⟩]⟩, ⟨"453", []⟩, .named true "", "to any qualifying electric transmission transaction with respect to which an election to apply this subsection is made", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e172 : Quoted :=
  ⟨⟨"US:453/d/1", "95f6dfdec0bd50a6b06998075a035401228032cd593fd613256a13cad6b35e71"⟩,
   ⟨"US:453/a", "018bc00da787de67099ebf28874cb5825c3b008a00c8707846d6e9ae3eeb4d27"⟩,
   "Subsection (a) shall not apply to any disposition if the taxpayer elects to have subsection (a) not apply to such disposition.",
   ⟨.inl ⟨"453", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"453", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any disposition if the taxpayer elects to have subsection (a) not apply to such disposition", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e173 : Quoted :=
  ⟨⟨"US:453/g/2", "c97c10fd30f0b68d1b170ec67c0e3f334fa27c05b7d8da6795ec7faa4bd6b78a"⟩,
   ⟨"US:453/g/1", "d06253a263c2b92483f2ca0bf4160e09f2dab4528f7a03410410e2eee2721c62"⟩,
   "Paragraph (1) shall not apply if it is established to the satisfaction of the Secretary that the disposition did not have as one of its principal purposes the avoidance of Federal income tax.",
   ⟨.inl ⟨"453", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"453", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "if it is established to the satisfaction of the Secretary that the disposition did not have as one of its principal purposes the avoidance of Federal income tax", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e174 : Quoted :=
  ⟨⟨"US:453B/d", "1d3a279c20dc32756f928afbb3f52325748eaa8b9c86dbf554a2dd4fb36fbc2c"⟩,
   ⟨"US:453B/a", "14cddc424eba5dd2da70dc8a309783656f96a61f06dc9f48fa405869e28979af"⟩,
   "Subsection (a) shall not apply to any distribution to which section 337(a) applies.",
   ⟨.inl ⟨"453B", [⟨"subsection", "d"⟩]⟩, ⟨"453B", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any distribution to which section 337(a) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e175 : Quoted :=
  ⟨⟨"US:457A/d/1/B/iii", "6a871950ffeb7cea0ece6f11b2fb41a16608b708c580165eeb064de90b35cb14"⟩,
   ⟨"US:457A/d/3/B", "05ba2c3489786a2235ebf224b0dcb14ac829990bb871de923ca8fffa830f7af2"⟩,
   "Paragraph (3)(B) shall not apply to any compensation to which clause (i) applies.",
   ⟨.inl ⟨"457A", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"457A", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "to any compensation to which clause (i) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e176 : Quoted :=
  ⟨⟨"US:464/c", "8c4013dcac51a79109a4bd5bce4e49e393e637fea7a2c46d8ace40db79f43fee"⟩,
   ⟨"US:464/a", "5840d1a09f59bd45d0370d1ad15712b00557ff7ac95bcd4a5719964a9eaf8730"⟩,
   "Subsection (a) shall not apply to any amount paid for supplies which are on hand at the close of the taxable year on account of fire, storm, or other casualty, or on account of disease or drought.",
   ⟨.inl ⟨"464", [⟨"subsection", "c"⟩]⟩, ⟨"464", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any amount paid for supplies which are on hand at the close of the taxable year on account of fire, storm, or other casualty, or on account of disease or drought", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e177 : Quoted :=
  ⟨⟨"US:465/b/3/B/i", "4adc504fd41cfdda6dab7bccf4c875101771fc7e087f3d1caa59fde3d17f8b45"⟩,
   ⟨"US:465/b/3/A", "581e722019b226873336d070f2bf7449af303787193108e40833f8eab5c4e12a"⟩,
   "Subparagraph (A) shall not apply to an interest as a creditor in the activity.",
   ⟨.inl ⟨"465", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"465", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to an interest as a creditor in the activity", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e178 : Quoted :=
  ⟨⟨"US:465/c/4/A/ii", "8145912824032fab9c540cd277475551ea904bc768ea74cc38ffa86581f11cb8"⟩,
   ⟨"US:465/a", "14947f5732b708d0e7544fec449b176effa8074a94cbf0d9d118ddac51d4e504"⟩,
   "subsection (a) shall not apply to losses from such activity.",
   ⟨.inl ⟨"465", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"465", [⟨"subsection", "a"⟩]⟩, .relative "subsection" false false, "to losses from such activity", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e179 : Quoted :=
  ⟨⟨"US:465/c/7/A/ii", "250edcd1e95eac5055ef7289fb40de1064ea45670831e3e6164255601447b34e"⟩,
   ⟨"US:465/a", "14947f5732b708d0e7544fec449b176effa8074a94cbf0d9d118ddac51d4e504"⟩,
   "subsection (a) shall not apply to losses from such business.",
   ⟨.inl ⟨"465", [⟨"subsection", "c"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"465", [⟨"subsection", "a"⟩]⟩, .relative "subsection" false false, "to losses from such business", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e180 : Quoted :=
  ⟨⟨"US:468/d/2/B/ii", "d576da108944a2999f56c3b03e825b7001a4373875f4cd29a660fff9f58c4317"⟩,
   ⟨"US:468/d/2/B/i", "52e8c21fcb0408389faccc530b055274737c21db2851ba744b7c09e4ecaacc0a"⟩,
   "Clause (i) shall not apply to that portion of any property which is disturbed after the property is listed in the national contingency plan established under section 105 of the Comprehensive Environmental Response, Compensation, and Liability Act of 1980.",
   ⟨.inl ⟨"468", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"468", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to that portion of any property which is disturbed after the property is listed in the national contingency plan established under section 105 of the Comprehensive Environmental Response, Compensation, and Liability Act of 1980", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e181 : Quoted :=
  ⟨⟨"US:468A/f/3", "fd84f7feb37bd277cd313c7e48d400d96c0d32afb0ca1b7b8fa5e5c5b289dc5f"⟩,
   ⟨"US:468A/f/1", "d3212c60e43f119a8dad077621c776e527d4d0ed354f7dfe7a0e442a025d6065"⟩,
   "Paragraph (1) shall not apply to any transfer unless the taxpayer requests from the Secretary a new schedule of ruling amounts in connection with such transfer.",
   ⟨.inl ⟨"468A", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"468A", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any transfer", "the taxpayer requests from the Secretary a new schedule of ruling amounts in connection with such transfer"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e182 : Quoted :=
  ⟨⟨"US:469/i/3/C", "0417d823317b8040fdcccf3e040fdc26058f967ca44b85a3e507391bf10d4b12"⟩,
   ⟨"US:469/i/3/A", "1bb5469ea7157281caa2674a9e0a41510010c706d7b832722fa71f038cf6357d"⟩,
   "Subparagraph (A) shall not apply to any portion of the passive activity credit for any taxable year which is attributable to any credit determined under section 42.",
   ⟨.inl ⟨"469", [⟨"subsection", "i"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"469", [⟨"subsection", "i"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any portion of the passive activity credit for any taxable year which is attributable to any credit determined under section 42", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e183 : Quoted :=
  ⟨⟨"US:483/e/3", "8ff34a56dfdb8211214da32674963168679947d56f5e98b786de14d702cdd300"⟩,
   ⟨"US:483/e/1", "857b6d7397acefb7dd74b3f358d1ad04c0c51586c221302981a14a023ace1ad4"⟩,
   "Paragraph (1) shall not apply to any qualified sale between individuals made during any calendar year to the extent that the sales price for such sale (when added to the aggregate sales price for prior qualified sales between such individuals during the calendar year) exceeds $500,000.",
   ⟨.inl ⟨"483", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"483", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any qualified sale between individuals made during any calendar year to the extent that the sales price for such sale (when added to the aggregate sales price for prior qualified sales between such individuals during the calendar year) exceeds $500,000", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e184 : Quoted :=
  ⟨⟨"US:483/e/4", "dadb8c45f72989db578b7863448b327e752c226cfe73dbd2145109d1b4d169c6"⟩,
   ⟨"US:483/e/1", "857b6d7397acefb7dd74b3f358d1ad04c0c51586c221302981a14a023ace1ad4"⟩,
   "Paragraph (1) shall not apply to any sale or exchange if any party to such sale or exchange is a nonresident alien individual.",
   ⟨.inl ⟨"483", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"483", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any sale or exchange if any party to such sale or exchange is a nonresident alien individual", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e185 : Quoted :=
  ⟨⟨"US:501/c/4/B", "289cb161cb551f14aec10ff2062693f2bc16edbcba6bb560bd92167381f0df8f"⟩,
   ⟨"US:501/c/4/A", "52a36d9037c8dd962d30a78da119471976fdf3d5c1379ba3eafce23b59522801"⟩,
   "Subparagraph (A) shall not apply to an entity unless no part of the net earnings of such entity inures to the benefit of any private shareholder or individual.",
   ⟨.inl ⟨"501", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"501", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to an entity", "no part of the net earnings of such entity inures to the benefit of any private shareholder or individual"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e186 : Quoted :=
  ⟨⟨"US:501/c/25/G/ii", "26935f1e441d88a8df87e416aeb80e98a7f4308b20010ecce8b2167d25e96ea7"⟩,
   ⟨"US:501/c/25/G/i", "1f8b1fbbf5cefcc71dd511e29adebc7a31d225f7ccb08a63ba70134664d8ee94"⟩,
   "Clause (i) shall not apply if the amount of gross income described in such clause exceeds 10 percent of the organization’s gross income for the taxable year unless the organization establishes to the satisfaction of the Secretary that the receipt of gross income described in clause (i) in excess of such limitation was inadvertent and reasonable steps are being taken to correct the circumstances giving rise to such income.",
   ⟨.inl ⟨"501", [⟨"subsection", "c"⟩, ⟨"paragraph", "25"⟩, ⟨"subparagraph", "G"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"501", [⟨"subsection", "c"⟩, ⟨"paragraph", "25"⟩, ⟨"subparagraph", "G"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "if the amount of gross income described in such clause exceeds 10 percent of the organization’s gross income for the taxable year", "the organization establishes to the satisfaction of the Secretary that the receipt of gross income described in clause (i) in excess of such limitation was inadvertent and reasonable steps are being taken to correct the circumstances giving rise to such income"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e187 : Quoted :=
  ⟨⟨"US:501/n/1/B", "232650f9f11d8ad2d986cf800a6400039528a7ae757a4ea213f355f7965d8323"⟩,
   ⟨"US:501/m", "25010568a3ec02d6edc83bd44c1952e26b2b8a2f5f33dc5eaff6400b52455f44"⟩,
   "subsection (m) shall not apply to a qualified charitable risk pool.",
   ⟨.inl ⟨"501", [⟨"subsection", "n"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"501", [⟨"subsection", "m"⟩]⟩, .relative "subsection" false false, "to a qualified charitable risk pool", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e188 : Quoted :=
  ⟨⟨"US:505/a/2", "b7800dff001559cfeed5df59c64d91afa4e37a0e5b5f51978a97031ec99ff02b"⟩,
   ⟨"US:505/a/1", "1bf26b7a65c98e444bdeda6c0c95333d2a4d74022cd3bc5d3434885ab9b5de40"⟩,
   "Paragraph (1) shall not apply to any organization which is part of a plan maintained pursuant to an agreement between employee representatives and 1 or more employers if the Secretary finds that such agreement is a collective bargaining agreement and that such plan was the subject of good faith bargaining between such employee representatives and such employer or employers.",
   ⟨.inl ⟨"505", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"505", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any organization which is part of a plan maintained pursuant to an agreement between employee representatives and 1 or more employers if the Secretary finds that such agreement is a collective bargaining agreement and that such plan was the subject of good faith bargaining between such employee representatives and such employer or employers", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e189 : Quoted :=
  ⟨⟨"US:508/d/3", "cdf7e51e521602cf262c32d86a6692fb113e555f732732ab32e99d8530d72d84"⟩,
   ⟨"US:508/d/1", "d0f1814f8ba186e47795c3c23b32bf2b2d8bd1ff2946555b4e89bd6fef67e15a"⟩,
   "Paragraph (1) shall not apply if the entire amount of the unpaid portion of the tax imposed by section 507(c) is abated by the Secretary under section 507(g).",
   ⟨.inl ⟨"508", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"508", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "if the entire amount of the unpaid portion of the tax imposed by section 507(c) is abated by the Secretary under section 507(g)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e190 : Quoted :=
  ⟨⟨"US:512/a/3/E/ii/I", "1d8145f58832362451c0099e58e5a52099187722017b247f7fb7fc2aaa8551bc"⟩,
   ⟨"US:512/a/3/E/i", "ed3f9adc9e04982a2710706fe015784e50e0c45acd2863fe489d97e8b480c755"⟩,
   "Clause (i) shall not apply to any income attributable to an existing reserve for post-retirement medical or life insurance benefits.",
   ⟨.inl ⟨"512", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "I"⟩]⟩, ⟨"512", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any income attributable to an existing reserve for post-retirement medical or life insurance benefits", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e191 : Quoted :=
  ⟨⟨"US:529/c/3/C/iii", "8dc92cfdf6acd6206b745eb681b4bed4d71db22700b70e52b258644024d80e57"⟩,
   ⟨"US:529/c/3/C/i/I", "ffc89bbf30b455cb017198a3cbfa65670b3c35080d1c38d220e16ebc50308c36"⟩,
   "Clause (i)(I) shall not apply to any transfer if such transfer occurs within 12 months from the date of a previous transfer to any qualified tuition program for the benefit of the designated beneficiary.",
   ⟨.inl ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩, ⟨"subclause", "I"⟩]⟩, .relative "clause" true false, "to any transfer if such transfer occurs within 12 months from the date of a previous transfer to any qualified tuition program for the benefit of the designated beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e192 : Quoted :=
  ⟨⟨"US:529/c/4/B", "4d7c6091a50e0f4f1a3ba2db29d2e0b950f2b62b25f1f1dc204a29a9a8a9f24f"⟩,
   ⟨"US:529/c/4/A", "2b7555db397f8adf1b4ad83407c0a0a4c15a8fb381f2e24890442e2b22355829"⟩,
   "Subparagraph (A) shall not apply to amounts distributed on account of the death of a beneficiary.",
   ⟨.inl ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to amounts distributed on account of the death of a beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e193 : Quoted :=
  ⟨⟨"US:529A/c/1/C/i", "bfcd3c1bbbf56f8c963ddf71e344f3bb53201b219f7d1ee0a4f3f3eb1822e357"⟩,
   ⟨"US:529A/c/1/A", "b0836b73cd648b9f02a7d852181b83187be15587dfdd0c2a61ae798ff106ecbc"⟩,
   "Subparagraph (A) shall not apply to any amount paid or distributed from an ABLE account to the extent that the amount received is paid, not later than the 60th day after the date of such payment or distribution, into another ABLE account for the benefit of the same designated beneficiary or an eligible individual who is a member of the family of the designated beneficiary.",
   ⟨.inl ⟨"529A", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, ⟨"529A", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any amount paid or distributed from an ABLE account to the extent that the amount received is paid, not later than the 60th day after the date of such payment or distribution, into another ABLE account for the benefit of the same designated beneficiary or an eligible individual who is a member of the family of the designated beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e194 : Quoted :=
  ⟨⟨"US:529A/c/1/C/iii", "1cb4923178a22b9012f03cc95fa2a25e68e07fa8999d867e5001e7ff225ef158"⟩,
   ⟨"US:529A/c/1/C/i", "bfcd3c1bbbf56f8c963ddf71e344f3bb53201b219f7d1ee0a4f3f3eb1822e357"⟩,
   "Clause (i) shall not apply to any transfer if such transfer occurs within 12 months from the date of a previous transfer to any qualified ABLE program for the benefit of the designated beneficiary.",
   ⟨.inl ⟨"529A", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"529A", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any transfer if such transfer occurs within 12 months from the date of a previous transfer to any qualified ABLE program for the benefit of the designated beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e195 : Quoted :=
  ⟨⟨"US:529A/c/3/B", "569e724acc49f381813c8ce1e41e50b74be11a6f784cba581213f39d4f473841"⟩,
   ⟨"US:529A/c/3/A", "4b3ca5173b994e807fed43113606e91d1852f441801a38838299bd8a1e2eddfa"⟩,
   "Subparagraph (A) shall not apply if the payment or distribution is made to a beneficiary (or to the estate of the designated beneficiary) on or after the death of the designated beneficiary.",
   ⟨.inl ⟨"529A", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"529A", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if the payment or distribution is made to a beneficiary (or to the estate of the designated beneficiary) on or after the death of the designated beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e196 : Quoted :=
  ⟨⟨"US:530A/c/3", "4b85b672ef32292803b7b1d9569c4d24fb087da8e2d88b279c967b5208682413"⟩,
   ⟨"US:219/f/3", "d817833caadf6db787a50c4ad36f694b2b82fdd7a00a9df42681846b90d578aa"⟩,
   "Section 219(f)(3) shall not apply to any contribution made to a Trump account for any taxable year ending before the calendar year in which the account beneficiary attains age 18.",
   ⟨.inl ⟨"530A", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"219", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩]⟩, .named true "", "to any contribution made to a Trump account for any taxable year ending before the calendar year in which the account beneficiary attains age 18", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e197 : Quoted :=
  ⟨⟨"US:530A/d/3", "71370e55aa9f931e5a26e7962be120d0e9dc353d90de2b5a4c5e17766f1f5dab"⟩,
   ⟨"US:530A/d/1", "cf1afa20e9ec665fe0f58c0f0cb6c759e0a0cdf37622bdf062aac8fad71dea1e"⟩,
   "Paragraph (1) shall not apply to any distribution which is a qualified rollover contribution and the amount of such distribution shall not be included in the gross income of the beneficiary.",
   ⟨.inl ⟨"530A", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"530A", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any distribution which is a qualified rollover contribution and the amount of such distribution shall not be included in the gross income of the beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e198 : Quoted :=
  ⟨⟨"US:530A/d/4/A", "d5a58fe429866fc3876034529ad0dfe623f7f83abdf508143184c4fbd8396ef6"⟩,
   ⟨"US:530A/d/1", "cf1afa20e9ec665fe0f58c0f0cb6c759e0a0cdf37622bdf062aac8fad71dea1e"⟩,
   "Paragraph (1) shall not apply to any distribution which is a qualified ABLE rollover contribution and the amount of such distribution shall not be included in the gross income of the beneficiary.",
   ⟨.inl ⟨"530A", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"530A", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any distribution which is a qualified ABLE rollover contribution and the amount of such distribution shall not be included in the gross income of the beneficiary", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e199 : Quoted :=
  ⟨⟨"US:536", "1b4529ca16d0384e90dc4d107e0d7f33686b1ba46631519d1244d7304a77a902"⟩,
   ⟨"US:443/b", "299c748999f19a400bca81a289cbadb35dc3a0ea781d3f41c90289134b83924c"⟩,
   "Section 443(b) (relating to computation of tax on change of annual accounting period) shall not apply in the computation of the accumulated earnings tax imposed by section 531.",
   ⟨.inl ⟨"536", []⟩, ⟨"443", [⟨"subsection", "b"⟩]⟩, .named true "computation of tax on change of annual accounting period", "in the computation of the accumulated earnings tax imposed by section 531", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e200 : Quoted :=
  ⟨⟨"US:542/b/3", "1ede9df664fdf1662a4cccade57220c27e9526310fabaab5ecc4e6ab943f4acb"⟩,
   ⟨"US:542/b/1", "3b92c41dd5eefeb222dc2db6aac60afcbcdbb8c0cce647c3bede1e519c9368d2"⟩,
   "Paragraph (1) shall not apply to an affiliated group of corporations if any member of the affiliated group (including the common parent corporation) is a corporation excluded from the definition of personal holding company under subsection (c).",
   ⟨.inl ⟨"542", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"542", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to an affiliated group of corporations if any member of the affiliated group (including the common parent corporation) is a corporation excluded from the definition of personal holding company under subsection (c)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e201 : Quoted :=
  ⟨⟨"US:546", "12a7c5f40123b3a10ebdfeb8740e883b7d008d04bbd696e9485d0482b9daf3f7"⟩,
   ⟨"US:443/b", "299c748999f19a400bca81a289cbadb35dc3a0ea781d3f41c90289134b83924c"⟩,
   "Section 443(b) (relating to computation of tax on change of annual accounting period) shall not apply in the computation of the personal holding company tax imposed by section 541.",
   ⟨.inl ⟨"546", []⟩, ⟨"443", [⟨"subsection", "b"⟩]⟩, .named true "computation of tax on change of annual accounting period", "in the computation of the personal holding company tax imposed by section 541", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e202 : Quoted :=
  ⟨⟨"US:585/c/3/B/ii", "3f23b96f2e35014b6ffc3170350d0f33f92162b1abc287b2357bb2a2e6a5d336"⟩,
   ⟨"US:585/c/3/B/i", "57c08318786c0a0b7edebc5e556ff860986a0bc87ef93c53cc6a723183219a68"⟩,
   "Clause (i) shall not apply to the 1st taxable year referred to in subparagraph (A)(iii)(I) if the taxpayer elects a higher percentage in accordance with such subparagraph.",
   ⟨.inl ⟨"585", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"585", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to the 1st taxable year referred to in subparagraph (A)(iii)(I) if the taxpayer elects a higher percentage in accordance with such subparagraph", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e203 : Quoted :=
  ⟨⟨"US:641/c/2/E/i", "3d510aa587d5500579f690ebc8bd5530be9955bc6b349c7e8c643a41b17f0dc4"⟩,
   ⟨"US:642/c", "4ffa97846c173b59de25c7a28297f712ff71ce723c90a4560bcd9462317b4aef"⟩,
   "Section 642(c) shall not apply.",
   ⟨.inl ⟨"641", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, ⟨"642", [⟨"subsection", "c"⟩]⟩, .named true "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e204 : Quoted :=
  ⟨⟨"US:644/b", "5f2156107b25b81bf201b74113a3f7357d4aa90eebb95a86212bb6829b862630"⟩,
   ⟨"US:644/a", "0566525cc6c2a8ef64f23c246670754dc3f5ec19778754bdd664f9333e914374"⟩,
   "Subsection (a) shall not apply to a trust exempt from taxation under section 501(a) or to a trust described in section 4947(a)(1).",
   ⟨.inl ⟨"644", [⟨"subsection", "b"⟩]⟩, ⟨"644", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to a trust exempt from taxation under section 501(a) or to a trust described in section 4947(a)(1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e205 : Quoted :=
  ⟨⟨"US:672/f/3/B", "e923b9a9b2ec834792e91b087ba5f236ced6e5df3333b9c0576583e9da3022a9"⟩,
   ⟨"US:672/f/1", "147f3f73b83e5be20b8580d795159cb3c3bb61e659b4aa1f75d8f2b32a5c3b43"⟩,
   "paragraph (1) shall not apply for purposes of applying section 1297.",
   ⟨.inl ⟨"672", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"672", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" false false, "for purposes of applying section 1297", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e206 : Quoted :=
  ⟨⟨"US:678/b", "a9fb227e341d52c78fb09eb92cf71f45e1fecd5a72c385f309d29e94644015cc"⟩,
   ⟨"US:678/a", "bcb6fdbe68c51906aa7483ca2110200d82524adc96ce66cfe2a7521ee18032ba"⟩,
   "Subsection (a) shall not apply with respect to a power over income, as originally granted or thereafter modified, if the grantor of the trust or a transferor (to whom section 679 applies) is otherwise treated as the owner under the provisions of this subpart other than this section.",
   ⟨.inl ⟨"678", [⟨"subsection", "b"⟩]⟩, ⟨"678", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "with respect to a power over income, as originally granted or thereafter modified, if the grantor of the trust or a transferor (to whom section 679 applies) is otherwise treated as the owner under the provisions of this subpart other than this section", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e207 : Quoted :=
  ⟨⟨"US:678/d", "2b71d6d5eddeb51ada4dfb81673e782fd357868881c2e0c05325add3ece1a353"⟩,
   ⟨"US:678/a", "bcb6fdbe68c51906aa7483ca2110200d82524adc96ce66cfe2a7521ee18032ba"⟩,
   "Subsection (a) shall not apply with respect to a power which has been renounced or disclaimed within a reasonable time after the holder of the power first became aware of its existence.",
   ⟨.inl ⟨"678", [⟨"subsection", "d"⟩]⟩, ⟨"678", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "with respect to a power which has been renounced or disclaimed within a reasonable time after the holder of the power first became aware of its existence", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e208 : Quoted :=
  ⟨⟨"US:683/b", "fbd3c6d2af0d181c732c8120ee9da945d3c3260846b916ade24b4e3b163496ff"⟩,
   ⟨"US:683/a", "2160bce8be2bcb2c59ec9efa521ad9a3bbbfbb2bb106ac379abd97b8bcfce48f"⟩,
   "Subsection (a) shall not apply to any transfer to a pooled income fund (within the meaning of section 642(c)(5)).",
   ⟨.inl ⟨"683", [⟨"subsection", "b"⟩]⟩, ⟨"683", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any transfer to a pooled income fund (within the meaning of section 642(c)(5))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e209 : Quoted :=
  ⟨⟨"US:684/b", "c426cb3776bec468686109e1f53b1554aea1926bcb4a65f902d979f7cabfc563"⟩,
   ⟨"US:684/a", "82f6aa6fb76e97740f8f1313dbb0b28cfbffc6792ea8cbd3a621fa7a1797565c"⟩,
   "Subsection (a) shall not apply to a transfer to a trust by a United States person to the extent that any person is treated as the owner of such trust under section 671.",
   ⟨.inl ⟨"684", [⟨"subsection", "b"⟩]⟩, ⟨"684", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to a transfer to a trust by a United States person to the extent that any person is treated as the owner of such trust under section 671", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e210 : Quoted :=
  ⟨⟨"US:721/b", "494887afba46058dc9031de704e6f3919f8442d2d4d0ce2dbeac4bfd69af0fa7"⟩,
   ⟨"US:721/a", "8b896bd0babaeb1c8f387c490eb143c4c578fd0ef226cda84eb0aae5ecd0f9b4"⟩,
   "Subsection (a) shall not apply to gain realized on a transfer of property to a partnership which would be treated as an investment company (within the meaning of section 351) if the partnership were incorporated.",
   ⟨.inl ⟨"721", [⟨"subsection", "b"⟩]⟩, ⟨"721", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to gain realized on a transfer of property to a partnership which would be treated as an investment company (within the meaning of section 351) if the partnership were incorporated", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e211 : Quoted :=
  ⟨⟨"US:724/d/3/B", "1b137ede00bbbd7888b5253f43d9adc938cd10540485129a5737d7806edde4d1"⟩,
   ⟨"US:724/d/3/A", "c7ba3471f34bb9419dcfeab67b6b11c4987d959427c5b2df6e0ece3df901135b"⟩,
   "Subparagraph (A) shall not apply to any stock in a C corporation received in an exchange described in section 351.",
   ⟨.inl ⟨"724", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"724", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any stock in a C corporation received in an exchange described in section 351", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e212 : Quoted :=
  ⟨⟨"US:735/c/2/B", "413db84372cdcf4fa286df95ce2b17dca94d9738a0d27f0a080370636e16badc"⟩,
   ⟨"US:735/c/2/A", "467f62631fb361bdaa734bb20a9df942f94fda41abcbc76b46326e90ea31a6a7"⟩,
   "Subparagraph (A) shall not apply to any stock in a C corporation received in an exchange described in section 351.",
   ⟨.inl ⟨"735", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"735", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any stock in a C corporation received in an exchange described in section 351", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e213 : Quoted :=
  ⟨⟨"US:803/b/2/B", "2a8ffcaec584ff8c3492e7c603647c33ad5feeb226bf476aa8ad982e8dedc1d0"⟩,
   ⟨"US:803/b/2/A", "c1ccfd63fccf299811224a6e2c9009cbd795fff8eed2518f9992d8b4e71f35cf"⟩,
   "Subparagraph (A) shall not apply to amounts of premiums or other consideration returned to another life insurance company in respect of indemnity reinsurance.",
   ⟨.inl ⟨"803", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"803", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to amounts of premiums or other consideration returned to another life insurance company in respect of indemnity reinsurance", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e214 : Quoted :=
  ⟨⟨"US:805/b/3/A", "d8dc6d0ff822281cf10bbe686cca32f0b07bde9bc83c0919eee0a6653819e4e8"⟩,
   ⟨"US:171", "2ff8d0887717c18ecceebbe4db2e299542a3ea958d2462aaad8ed0dc273bdc2e"⟩,
   "Section 171 shall not apply.",
   ⟨.inl ⟨"805", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"171", []⟩, .named true "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e215 : Quoted :=
  ⟨⟨"US:818/g/3", "3cd4db73cced9c468b88e0c7c068663b7d897f2a62b5a8665a340ecfc26c2ed6"⟩,
   ⟨"US:818/g/1", "c9ccb2e6a84327b93bc0ae38f5b34d0d64b3a6710f6a1126a7c1fc3b2479b5d1"⟩,
   "Paragraph (1) shall not apply to any rider which is treated as a long-term care insurance contract under section 7702B.",
   ⟨.inl ⟨"818", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"818", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any rider which is treated as a long-term care insurance contract under section 7702B", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e216 : Quoted :=
  ⟨⟨"US:848/b/4", "abb340198a726ae2c74b7aef0f338747c6d45913f5ee5d9eef6b584b9c3cc10b"⟩,
   ⟨"US:848/b/1", "def240b8c9b02f102557f032db0b4ef46a573b33109e8cc78fae9b6a574b7923"⟩,
   "Paragraph (1) shall not apply to any specified policy acquisition expenses for any taxable year which are attributable to premiums or other consideration under any reinsurance contract.",
   ⟨.inl ⟨"848", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"848", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any specified policy acquisition expenses for any taxable year which are attributable to premiums or other consideration under any reinsurance contract", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e217 : Quoted :=
  ⟨⟨"US:852/b/6", "d8c0fdbcaaae8c4c9759ba51eb4f7975a5ae66f3f7803a3e17f1999c316d62de"⟩,
   ⟨"US:311/b", "64b1f4b42b40909792859c20156c3b183eda6938068ccc1feb65c3bab3e26184"⟩,
   "Section 311(b) shall not apply to any distribution by a regulated investment company to which this part applies, if such distribution is in redemption of its stock upon the demand of the shareholder.",
   ⟨.inl ⟨"852", [⟨"subsection", "b"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"311", [⟨"subsection", "b"⟩]⟩, .named true "", "to any distribution by a regulated investment company to which this part applies, if such distribution is in redemption of its stock upon the demand of the shareholder", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e218 : Quoted :=
  ⟨⟨"US:852/c/1/B/ii", "6f08b412768ee2e0ee2e8a94d6d103610efca78d4219bf53f3d07927a9a57452"⟩,
   ⟨"US:852/c/1/B/i", "7936c27b3325f043aaeeedd6986e83bf233322e34c96af997d5c9d23d592dadd"⟩,
   "Clause (i) shall not apply to a net capital loss to which subparagraph (A) applies.",
   ⟨.inl ⟨"852", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"852", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to a net capital loss to which subparagraph (A) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e219 : Quoted :=
  ⟨⟨"US:856/h/3/A/ii", "bec474e9b11aad85f07a511eb8c5a72a658502bbabd1852a5846ae58a8132dad"⟩,
   ⟨"US:856/h/3/A/i", "7d051f3f6fe5bf8334a7bca6aa630441a6f8093590e7762d33dc99e745d5ab2d"⟩,
   "Clause (i) shall not apply to any qualified trust if one or more disqualified persons (as defined in section 4975(e)(2), without regard to subparagraphs (B) and (I) thereof) with respect to such qualified trust hold in the aggregate 5 percent or more in value of the interests in the real estate investment trust and such real estate investment trust has accumulated earnings and profits attributable to any period for which it did not qualify as a real estate investment trust.",
   ⟨.inl ⟨"856", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"856", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any qualified trust if one or more disqualified persons (as defined in section 4975(e)(2), without regard to subparagraphs (B) and (I) thereof) with respect to such qualified trust hold in the aggregate 5 percent or more in value of the interests in the real estate investment trust and such real estate investment trust has accumulated earnings and profits attributable to any period for which it did not qualify as a real estate investment trust", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e220 : Quoted :=
  ⟨⟨"US:857/b/7/B/ii", "7502f87db1ac5e19d9d31d5af237aec916eff3d491fb167e86d985fb830b8ded"⟩,
   ⟨"US:857/b/7/B/i", "18af2302a43dab039d224895517658ddcb3ba957130cd02c14230cfcad98c7b5"⟩,
   "Clause (i) shall not apply to amounts described in section 856(d)(7)(A) with respect to a property to the extent such amounts do not exceed the one percent threshold described in section 856(d)(7)(B) with respect to such property.",
   ⟨.inl ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to amounts described in section 856(d)(7)(A) with respect to a property to the extent such amounts do not exceed the one percent threshold described in section 856(d)(7)(B) with respect to such property", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e221 : Quoted :=
  ⟨⟨"US:857/b/7/B/v", "a71629fa69b47f84c31763ba2749d1a5dde725260f28641a7dca3921031dee6f"⟩,
   ⟨"US:857/b/7/B/i", "18af2302a43dab039d224895517658ddcb3ba957130cd02c14230cfcad98c7b5"⟩,
   "Clause (i) shall not apply to any service rendered by a taxable REIT subsidiary of a real estate investment trust to a tenant of such trust if the gross income of such subsidiary from such service is not less than 150 percent of such subsidiary’s direct cost in furnishing or rendering the service.",
   ⟨.inl ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "v"⟩]⟩, ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any service rendered by a taxable REIT subsidiary of a real estate investment trust to a tenant of such trust if the gross income of such subsidiary from such service is not less than 150 percent of such subsidiary’s direct cost in furnishing or rendering the service", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e222 : Quoted :=
  ⟨⟨"US:857/b/7/E/ii", "0c80a20b3390e2f583e857b202362a1c3e996fb61d9fbf96763acbeae4704cf3"⟩,
   ⟨"US:857/b/7/E/i", "ce6d1c82f51bfb23e53a76ca55a0a23c2a186c26af9c068925a8c750770a1225"⟩,
   "Clause (i) shall not apply with respect to gross income attributable to services furnished or rendered to a tenant of the real estate investment trust (or to deductions properly allocable thereto).",
   ⟨.inl ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "with respect to gross income attributable to services furnished or rendered to a tenant of the real estate investment trust (or to deductions properly allocable thereto)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e223 : Quoted :=
  ⟨⟨"US:861/d/2", "fd3b62907a6e3df36ab5ac04c98265bdc42002ed9f60714c4cf318fd5d18a645"⟩,
   ⟨"US:861/d/1", "1218efc9f316496d2d191d3bd1c618b91f81d7e704c57f5e451c40bd052a1428"⟩,
   "Paragraph (1) shall not apply to a lease between two members of the same controlled group of corporations (as defined in section 1563) if any member of such group is a domestic common carrier by railroad or a switching or terminal company all of whose stock is owned by one or more domestic common carriers by railroad.",
   ⟨.inl ⟨"861", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"861", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a lease between two members of the same controlled group of corporations (as defined in section 1563) if any member of such group is a domestic common carrier by railroad or a switching or terminal company all of whose stock is owned by one or more domestic common carriers by railroad", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e224 : Quoted :=
  ⟨⟨"US:865/e/1/B", "1e45d5aad22559b683a9fd07a8f79e0407ce93b173fcf6b09e61a3ae91c08b21"⟩,
   ⟨"US:865/e/1/A", "dd0d3cc0a99076ecd66a52b314d4c4fe0a3934fbe29f19d70b2aa29f0d0a98b1"⟩,
   "Subparagraph (A) shall not apply unless an income tax equal to at least 10 percent of the income from the sale is actually paid to a foreign country with respect to such income.",
   ⟨.inl ⟨"865", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"865", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "", "an income tax equal to at least 10 percent of the income from the sale is actually paid to a foreign country with respect to such income"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e225 : Quoted :=
  ⟨⟨"US:865/e/2/B", "aef47006f714550cc01bc03ab0fdd279679459be9e90c43b38d99c6d0e3ae233"⟩,
   ⟨"US:865/e/2/A", "33e1dfdb77c2c20abd120ecd2eca42710217f7827275cf314edc3cdd34c286a2"⟩,
   "Subparagraph (A) shall not apply to any sale of inventory property which is sold for use, disposition, or consumption outside the United States if an office or other fixed place of business of the taxpayer in a foreign country materially participated in the sale.",
   ⟨.inl ⟨"865", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"865", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any sale of inventory property which is sold for use, disposition, or consumption outside the United States if an office or other fixed place of business of the taxpayer in a foreign country materially participated in the sale", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e226 : Quoted :=
  ⟨⟨"US:871/a/3/B", "e8d0524e56e8491443788ac749b2cd76ee0c2ddb83839c7fd93d15d62ac0ad38"⟩,
   ⟨"US:86", "f7f882eae6f684f486ede26d9fcb8e82616df1938a3ff99f6c0da5c152c7403b"⟩,
   "section 86 shall not apply.",
   ⟨.inl ⟨"871", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"86", []⟩, .named false "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e227 : Quoted :=
  ⟨⟨"US:871/h/6/B", "7044c69ad2d64275c9361b5280df1083a71f8f3b1a4b94587596b2e0c3df9318"⟩,
   ⟨"US:871/h/6/A", "fd8dc2a716c7c2f5df0c09fe032b22edb00dc9f9e2df8f0d6986ad8f43cef636"⟩,
   "Subparagraph (A) shall not apply to the payment of interest on any obligation which is issued on or before the date of the publication of the Secretary’s determination under such subparagraph.",
   ⟨.inl ⟨"871", [⟨"subsection", "h"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"871", [⟨"subsection", "h"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to the payment of interest on any obligation which is issued on or before the date of the publication of the Secretary’s determination under such subparagraph", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e228 : Quoted :=
  ⟨⟨"US:871/k/2/B", "4a4c49d8427f3775c18b945e9f5381c1dbdc55ce17de3e20620c060dbee2ae42"⟩,
   ⟨"US:871/k/2/A", "286a4f9a486498f21b0f8cc920c54f053e699b345caa05613638d2de47f7dfaa"⟩,
   "Subparagraph (A) shall not apply in the case of any nonresident alien individual subject to tax under subsection (a)(2).",
   ⟨.inl ⟨"871", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"871", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "in the case of any nonresident alien individual subject to tax under subsection (a)(2)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e229 : Quoted :=
  ⟨⟨"US:877/e/3/A", "89460f90ae9215e7be636a3a27e1ac55e4b47ed4e9a084f0101838b84b0a5933"⟩,
   ⟨"US:877/c", "01b23015a7e217ca7feb1e208f9f79bf985632a04e21501c0d395928856df086"⟩,
   "Subsection (c) shall not apply to an individual who is treated as provided in paragraph (1).",
   ⟨.inl ⟨"877", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"877", [⟨"subsection", "c"⟩]⟩, .relative "subsection" true false, "to an individual who is treated as provided in paragraph (1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e230 : Quoted :=
  ⟨⟨"US:879/b", "2b2075eb91d2fdcd81e951920e0be4f663eb54e31fdb638afbe2654efbc0dc30"⟩,
   ⟨"US:879/a", "5ea969c6d7072568b4ae1aafd4815c54a6b09edbb34c640d5dceb6140c65c91d"⟩,
   "Subsection (a) shall not apply for any taxable year for which an election under subsection (g) or (h) of section 6013 (relating to election to treat nonresident alien individual as resident of the United States) is in effect.",
   ⟨.inl ⟨"879", [⟨"subsection", "b"⟩]⟩, ⟨"879", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "for any taxable year for which an election under subsection (g) or (h) of section 6013 (relating to election to treat nonresident alien individual as resident of the United States) is in effect", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e231 : Quoted :=
  ⟨⟨"US:883/c/2", "134027b184dc953655656b19fde0b9d1a418d220a0c54607746ff6242db5a9fb"⟩,
   ⟨"US:883/c/1", "d87580e517815d15e1e794664cbde615ad52148a2ce4c7402335180c1d10f609"⟩,
   "Paragraph (1) shall not apply to any foreign corporation which is a controlled foreign corporation (as defined in section 957(a)).",
   ⟨.inl ⟨"883", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"883", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any foreign corporation which is a controlled foreign corporation (as defined in section 957(a))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e232 : Quoted :=
  ⟨⟨"US:883/c/3/A", "064f652e53612b690df12970d7f88a91f039ceb630feedd67c4816ded78cdc12"⟩,
   ⟨"US:883/c/1", "d87580e517815d15e1e794664cbde615ad52148a2ce4c7402335180c1d10f609"⟩,
   "Paragraph (1) shall not apply to any corporation which is organized in a foreign country meeting the requirements of paragraph (1) or (2) of subsection (a) (as the case may be) and the stock of which is primarily and regularly traded on an established securities market in such foreign country, another foreign country meeting the requirements of such paragraph, or the United States.",
   ⟨.inl ⟨"883", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"883", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any corporation which is organized in a foreign country meeting the requirements of paragraph (1) or (2) of subsection (a) (as the case may be) and the stock of which is primarily and regularly traded on an established securities market in such foreign country, another foreign country meeting the requirements of such paragraph, or the United States", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e233 : Quoted :=
  ⟨⟨"US:901/l/2/A", "1b2b88e383c7283eb52523ac2a8d863bb6a26ad5a0b1626a32d6f3ca41409ab9"⟩,
   ⟨"US:901/l/1", "bb6839ef5a3d65b5a7597a37248504d179bd8ce88dfc5b84b48681b9ee5cb7b9"⟩,
   "Paragraph (1) shall not apply to any qualified tax with respect to any property held in the active conduct in a foreign country of a business as a dealer in such property.",
   ⟨.inl ⟨"901", [⟨"subsection", "l"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"901", [⟨"subsection", "l"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any qualified tax with respect to any property held in the active conduct in a foreign country of a business as a dealer in such property", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e234 : Quoted :=
  ⟨⟨"US:911/d/8/C", "2866a3ec207db1ec0a9264ccbcb1b0da987070e2ec6d569b4f6655db7eeb56f3"⟩,
   ⟨"US:911/d/8/A", "ded68c87c9e784e56f092bba3958158b468a2fbaa022d8a7aac9efa91d0f7da0"⟩,
   "Subparagraph (A) shall not apply to any individual during any period in which such individual’s activities are not in violation of the regulations described in subparagraph (B).",
   ⟨.inl ⟨"911", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"911", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any individual during any period in which such individual’s activities are not in violation of the regulations described in subparagraph (B)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e235 : Quoted :=
  ⟨⟨"US:934/b/2", "7774cf31bdaa6c3b72b7f99ef5e348a2289110055da7420a9401c2a58f41c5dd"⟩,
   ⟨"US:934/b/1", "912bb7271364fce28d7672032f2ac42a94982e5dc36b8341716fbd5da0dc1e46"⟩,
   "Paragraph (1) shall not apply to any liability payable to the Virgin Islands under section 932(b).",
   ⟨.inl ⟨"934", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"934", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any liability payable to the Virgin Islands under section 932(b)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e236 : Quoted :=
  ⟨⟨"US:953/c/3/B", "93f7f4c82c2a68e0ec26c48670c200b254f065d03cd48bebfa3a50256a1fc7e2"⟩,
   ⟨"US:953/c/1", "235cbbfbd6fead9c48c2948dda3bbdf99bbb63cadd2949dc7182f41cfa8361f9"⟩,
   "Paragraph (1) shall not apply to any foreign corporation for a taxable year of such corporation if the related person insurance income (determined on a gross basis) of such corporation for such taxable year is less than 20 percent of its insurance income (as so determined) for such taxable year determined without regard to those provisions of subsection (a)(1) which limit insurance income to income from countries other than the country in which the corporation was created or organized.",
   ⟨.inl ⟨"953", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"953", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any foreign corporation for a taxable year of such corporation if the related person insurance income (determined on a gross basis) of such corporation for such taxable year is less than 20 percent of its insurance income (as so determined) for such taxable year determined without regard to those provisions of subsection (a)(1) which limit insurance income to income from countries other than the country in which the corporation was created or organized", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e237 : Quoted :=
  ⟨⟨"US:954/c/3/B", "3172ae191f8fa9301e9cb5734404fd286b9dd9b3a4bdf3b9cd18df0cafa768d4"⟩,
   ⟨"US:954/c/3/A", "ecd96ed4abb3ca5daa239b4b73c0211cfdec6ede3567e7864862353d7307eaa1"⟩,
   "Subparagraph (A) shall not apply in the case of any interest, rent, or royalty to the extent such interest, rent, or royalty reduces the payor’s subpart F income or creates (or increases) a deficit which under section 952(c) may reduce the subpart F income of the payor or another controlled foreign corporation.",
   ⟨.inl ⟨"954", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"954", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "in the case of any interest, rent, or royalty to the extent such interest, rent, or royalty reduces the payor’s subpart F income or creates (or increases) a deficit which under section 952(c) may reduce the subpart F income of the payor or another controlled foreign corporation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e238 : Quoted :=
  ⟨⟨"US:954/c/3/C", "bb5bcfa1d3edf335930e7e01179d3c16b56903caef8ee80f22467a1e1dedcbf6"⟩,
   ⟨"US:954/c/3/A/i", "9c5d45a627e10a0f7a39dcdd44f6a2e81dcc188eee2a8b29c4f8741560d46a03"⟩,
   "Subparagraph (A)(i) shall not apply to any dividend with respect to any stock which is attributable to earnings and profits of the distributing corporation accumulated during any period during which the person receiving such dividend did not hold such stock either directly, or indirectly through a chain of one or more subsidiaries each of which meets the requirements of subparagraph (A)(i).",
   ⟨.inl ⟨"954", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"954", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "subparagraph" true false, "to any dividend with respect to any stock which is attributable to earnings and profits of the distributing corporation accumulated during any period during which the person receiving such dividend did not hold such stock either directly, or indirectly through a chain of one or more subsidiaries each of which meets the requirements of subparagraph (A)(i)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e239 : Quoted :=
  ⟨⟨"US:954/c/6/B", "14abaa772ed3456228142fedfbc626bc3763e5ca4ce168d2d8e2219d7edf4acb"⟩,
   ⟨"US:954/c/6/A", "923d5fba5f0c4c90362f0295a15c0a2af5f672cf402b321af06729563769eed7"⟩,
   "Subparagraph (A) shall not apply in the case of any interest, rent, or royalty to the extent such interest, rent, or royalty creates (or increases) a deficit which under section 952(c) may reduce the subpart F income of the payor or another controlled foreign corporation.",
   ⟨.inl ⟨"954", [⟨"subsection", "c"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"954", [⟨"subsection", "c"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "in the case of any interest, rent, or royalty to the extent such interest, rent, or royalty creates (or increases) a deficit which under section 952(c) may reduce the subpart F income of the payor or another controlled foreign corporation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e240 : Quoted :=
  ⟨⟨"US:954/h/6", "84dd6f9b66338743e4645a9a187ff182df014911c5e68b102644135a64188d10"⟩,
   ⟨"US:954/h/1", "fdafbd9e7ef1ce79b55746ce5c3e4c938e1947d177abd6807d0ad2b3dd5bf5ec"⟩,
   "Paragraph (1) shall not apply to income described in subsection (c)(2)(C)(ii) of a dealer in securities (within the meaning of section 475) which is an eligible controlled foreign corporation described in paragraph (2)(B)(iii).",
   ⟨.inl ⟨"954", [⟨"subsection", "h"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"954", [⟨"subsection", "h"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to income described in subsection (c)(2)(C)(ii) of a dealer in securities (within the meaning of section 475) which is an eligible controlled foreign corporation described in paragraph (2)(B)(iii)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e241 : Quoted :=
  ⟨⟨"US:982/b/1", "e29bdedd40c5236441c40aef1a52a14f8ce21fcdfa0e404adea08c89213a8154"⟩,
   ⟨"US:982/a", "6fd274a65392c1b03405ca1150a1a7d89a4d57eadd9a623c60fcd396c58abeb7"⟩,
   "Subsection (a) shall not apply with respect to any documentation if the taxpayer establishes that the failure to provide the documentation as requested by the Secretary is due to reasonable cause.",
   ⟨.inl ⟨"982", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"982", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "with respect to any documentation if the taxpayer establishes that the failure to provide the documentation as requested by the Secretary is due to reasonable cause", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e242 : Quoted :=
  ⟨⟨"US:986/a/1/C", "03ac42b3060cbe025afec13a3d419f9b374cd438de7819ae10f7f20cf43b8e19"⟩,
   ⟨"US:986/a/1/A", "086e8dd39ee00797d12ad391a77f18dcaad027062e5b578980ddafde9d18a52e"⟩,
   "Subparagraph (A) shall not apply to any foreign income taxes the liability for which is denominated in any inflationary currency (as determined under regulations).",
   ⟨.inl ⟨"986", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"986", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any foreign income taxes the liability for which is denominated in any inflationary currency (as determined under regulations)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e243 : Quoted :=
  ⟨⟨"US:1001/e/3", "7d97a60e6e3ed699264f0d7eb21d67244c0f62534a11e6f50980959cdd0ebec9"⟩,
   ⟨"US:1001/e/1", "a1f8cfb020d43b377995c1e9826a06816cd49e4133701e30e57ed7169d5cf6d4"⟩,
   "Paragraph (1) shall not apply to a sale or other disposition which is a part of a transaction in which the entire interest in property is transferred to any person or persons.",
   ⟨.inl ⟨"1001", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"1001", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a sale or other disposition which is a part of a transaction in which the entire interest in property is transferred to any person or persons", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e244 : Quoted :=
  ⟨⟨"US:1033/g/2", "515f496b6865850c44e571d8681869a76f495d9e852fbcfa7de5c08ae6226de3"⟩,
   ⟨"US:1033/g/1", "d858694e68e294a0398fa6679e38e5cbc90f7c2fc8fe1c1ff9d4c395e920abd2"⟩,
   "Paragraph (1) shall not apply to the purchase of stock in the acquisition of control of a corporation described in subsection (a)(2)(A).",
   ⟨.inl ⟨"1033", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"1033", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the purchase of stock in the acquisition of control of a corporation described in subsection (a)(2)(A)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e245 : Quoted :=
  ⟨⟨"US:1041/d", "6432d81bb1d72bf4e070ca8532ac01bff699452961497dfe34c840f4a002baff"⟩,
   ⟨"US:1041/a", "981852c0e5cb3c70215384918d23d820e7761dccdcc304c66d98d4f8f7161960"⟩,
   "Subsection (a) shall not apply if the spouse (or former spouse) of the individual making the transfer is a nonresident alien.",
   ⟨.inl ⟨"1041", [⟨"subsection", "d"⟩]⟩, ⟨"1041", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "if the spouse (or former spouse) of the individual making the transfer is a nonresident alien", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e246 : Quoted :=
  ⟨⟨"US:1042/c/7", "96ab1eb3e6be5149b42f9acebf1d4423f492726de878a68093f7bbb5ac202160"⟩,
   ⟨"US:1042/a", "7b3b5a724919df8dd1d59a58638268695515d40b7231ea6a47f72984a6380e68"⟩,
   "Subsection (a) shall not apply to any gain on the sale of any qualified securities which is includible in the gross income of any C corporation.",
   ⟨.inl ⟨"1042", [⟨"subsection", "c"⟩, ⟨"paragraph", "7"⟩]⟩, ⟨"1042", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any gain on the sale of any qualified securities which is includible in the gross income of any C corporation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e247 : Quoted :=
  ⟨⟨"US:1202/a/2/C", "9dae3fc33a024f686a90430524c9b8e70426da1c4c921c584bd45089942bc5ae"⟩,
   ⟨"US:1202/a/2/A", "427b7af313bc447cb4ec760da3037ef9dce089d97d813a89bb551e58d2d4833c"⟩,
   "Subparagraph (A) shall not apply to gain attributable to periods after December 31, 2018 .",
   ⟨.inl ⟨"1202", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"1202", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to gain attributable to periods after December 31, 2018 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e248 : Quoted :=
  ⟨⟨"US:1202/a/3/B", "c83fc2fa0b766dacb90236d1ea1b6520384e30b63f2655f88edef30c9d599848"⟩,
   ⟨"US:1202/a/2", "66ace7308adbae0a46ec7c5849f19bea6107ac1b0e1b5e273d142fe60737f24f"⟩,
   "paragraph (2) shall not apply.",
   ⟨.inl ⟨"1202", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1202", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" false false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e249 : Quoted :=
  ⟨⟨"US:1202/a/4/B", "5833a855aae5e7e6f4772bc9e946458d06eb02abe4f12f8b701500caa218f972"⟩,
   ⟨"US:1202/a/2", "66ace7308adbae0a46ec7c5849f19bea6107ac1b0e1b5e273d142fe60737f24f"⟩,
   "paragraph (2) shall not apply.",
   ⟨.inl ⟨"1202", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1202", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" false false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e250 : Quoted :=
  ⟨⟨"US:1202/d/3/B/ii", "af62ed331b880b726c48bd63677841961ae48604f0f53bd2212677bccdc50b9e"⟩,
   ⟨"US:1563/a/4", "b244a7b684c8f9beff0cb84e4802fd1362ad5d926830c958f9afc7b182a0f7cd"⟩,
   "section 1563(a)(4) shall not apply.",
   ⟨.inl ⟨"1202", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"1563", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩]⟩, .named false "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e251 : Quoted :=
  ⟨⟨"US:1202/g/3", "2720c9e2f8555d7f92e8ca5dc198bb6d240d83c6d736fddd5b4bde6def6e4170"⟩,
   ⟨"US:1202/g/1", "63bd427394ce9cd4e5107c3f876a4267e073aa397aebe098d217adf0ecc257b8"⟩,
   "Paragraph (1) shall not apply to any amount to the extent such amount exceeds the amount to which paragraph (1) would have applied if such amount were determined by reference to the interest the taxpayer held in the pass-thru entity on the date the qualified small business stock was acquired.",
   ⟨.inl ⟨"1202", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"1202", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any amount to the extent such amount exceeds the amount to which paragraph (1) would have applied if such amount were determined by reference to the interest the taxpayer held in the pass-thru entity on the date the qualified small business stock was acquired", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e252 : Quoted :=
  ⟨⟨"US:1244/c/2/C", "c1c5e622b625c8649d42017ce0382a3c3fae2c41570e4aa91c794c8f9b403fdd"⟩,
   ⟨"US:1244/c/1/C", "36764b7dbbaa9f115d49ae565b2a3eea3244acb275cccbe258e38dfd5ba13faa"⟩,
   "Paragraph (1)(C) shall not apply with respect to any corporation if, for the period taken into account for purposes of paragraph (1)(C), the amount of the deductions allowed by this chapter (other than by sections 172, 243, and 245) exceeds the amount of gross income.",
   ⟨.inl ⟨"1244", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"1244", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩]⟩, .relative "paragraph" true false, "with respect to any corporation if, for the period taken into account for purposes of paragraph (1)(C), the amount of the deductions allowed by this chapter (other than by sections 172, 243, and 245) exceeds the amount of gross income", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e253 : Quoted :=
  ⟨⟨"US:1245/b/1", "6c3d50f9d9f776acca178060363526f1b81bcae8e3a2db4eb90e911bf36275cc"⟩,
   ⟨"US:1245/a", "34b1580fc6a3d933d35af1409b50413c312a12cf3f9daec8b550571ec234282a"⟩,
   "Subsection (a) shall not apply to a disposition by gift.",
   ⟨.inl ⟨"1245", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"1245", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to a disposition by gift", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e254 : Quoted :=
  ⟨⟨"US:1245/b/8/B", "a63ccc5d985961146950c8f833e0d3c91772919e4040a56da07366ae73e20b73"⟩,
   ⟨"US:1245/b/8/A", "d0c74d982419185e8ad1b89e9fa76f9503bcd7b46a5d908c0c17122fd6333ee6"⟩,
   "Subparagraph (A) shall not apply to any amortizable section 197 intangible (as so defined) with respect to which the adjusted basis exceeds the fair market value.",
   ⟨.inl ⟨"1245", [⟨"subsection", "b"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1245", [⟨"subsection", "b"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any amortizable section 197 intangible (as so defined) with respect to which the adjusted basis exceeds the fair market value", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e255 : Quoted :=
  ⟨⟨"US:1250/d/1", "21ca99e829232e8d5040c6be44f76bc1c9aef76e0f5d1fe6918c05cff19a60e3"⟩,
   ⟨"US:1250/a", "f8ff682a63e4296f47a0232f12f629154343b031fcd2e11253b54b3dbd985af9"⟩,
   "Subsection (a) shall not apply to a disposition by gift.",
   ⟨.inl ⟨"1250", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"1250", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to a disposition by gift", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e256 : Quoted :=
  ⟨⟨"US:1256/e/1", "0315631e26c82b0c7cfa98c722448bce8e14f7afb717bbd61e8e668fb5e67b8f"⟩,
   ⟨"US:1256/a", "a5e1f92acb290107e67fbf0d77d59e1f2e9b379dbd48597fcfa5feac2b57c38e"⟩,
   "Subsection (a) shall not apply in the case of a hedging transaction.",
   ⟨.inl ⟨"1256", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"1256", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "in the case of a hedging transaction", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e257 : Quoted :=
  ⟨⟨"US:1256/e/4/B", "432b4cec274dfc4f0612c78f4791d247ea9968adb9400b337ebacb6b15713c72"⟩,
   ⟨"US:1256/e/4/A/i", "c7ee910dad040ae981585e6e5192f41e510368007c30089dffd5b43ab3ee728c"⟩,
   "Subparagraph (A)(i) shall not apply to any hedging loss to the extent that such loss exceeds the aggregate unrecognized gains from hedging transactions as of the close of the taxable year attributable to the trade or business in which the hedging transactions were entered into.",
   ⟨.inl ⟨"1256", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1256", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "subparagraph" true false, "to any hedging loss to the extent that such loss exceeds the aggregate unrecognized gains from hedging transactions as of the close of the taxable year attributable to the trade or business in which the hedging transactions were entered into", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e258 : Quoted :=
  ⟨⟨"US:1256/f/3/B", "f80f1cfd25e64dea218b34b582f405a118cb25647ada1e72035ce792746b3e2f"⟩,
   ⟨"US:1256/f/3/A", "336931d2d5547d0c810a28fc3782f32908cc09666a3af142843bf0dbed6ac788"⟩,
   "Subparagraph (A) shall not apply to any section 1256 contract to the extent such contract is held for purposes of hedging property if any loss with respect to such property in the hands of the taxpayer would be ordinary loss.",
   ⟨.inl ⟨"1256", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1256", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any section 1256 contract to the extent such contract is held for purposes of hedging property if any loss with respect to such property in the hands of the taxpayer would be ordinary loss", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e259 : Quoted :=
  ⟨⟨"US:1256/f/5", "2f9c2be361feff4374e00131a500e245a489bcd4224065ee52cdee05340ebbd7"⟩,
   ⟨"US:1091", "92ebd517b657c2b7bd9366b422f8ec625daec639c8af4955f976bcec6afb550a"⟩,
   "Section 1091 (relating to loss from wash sales of stock or securities) shall not apply to any loss taken into account by reason of paragraph (1) of subsection (a).",
   ⟨.inl ⟨"1256", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"1091", []⟩, .named true "loss from wash sales of stock or securities", "to any loss taken into account by reason of paragraph (1) of subsection (a)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e260 : Quoted :=
  ⟨⟨"US:1272/a/2/D/ii", "00da62fd50f69d413bf11a5fcc5d7e29a4609826f00d94bfbb9ba1893d144c26"⟩,
   ⟨"US:1272/a/2/D/i", "2ac2951a8c8202566acd72247395d72f9174c30a92c275a9024a98a63df89c91"⟩,
   "Clause (i) shall not apply if the loan has as 1 of its principal purposes the avoidance of any Federal tax.",
   ⟨.inl ⟨"1272", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"1272", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "if the loan has as 1 of its principal purposes the avoidance of any Federal tax", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e261 : Quoted :=
  ⟨⟨"US:1274/e/2", "1a8fc16f54312f5a867ba4a45a0821c38d173ef6bb7405f80377688787a5fc27"⟩,
   ⟨"US:1274A", "1c16c5c4d8fcd6cb06b6f085105159aacdddebdc957226cc9711301d85433d32"⟩,
   "Section 1274A shall not apply to any debt instrument to which this subsection applies.",
   ⟨.inl ⟨"1274", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"1274A", []⟩, .named true "", "to any debt instrument to which this subsection applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e262 : Quoted :=
  ⟨⟨"US:1297/d/3/B", "5d053a53114dec9ef8b0b289cfa3a38e02e14ea440cfe07b06cfaad39cce61a4"⟩,
   ⟨"US:1297/d/3/A", "3c017f872e884a4380eb1667af9461b85e1129e8685c7b25ebf67eb61b792314"⟩,
   "Subparagraph (A) shall not apply if such stock was, with respect to such shareholder, stock in a passive foreign investment company at any time before the qualified portion of the shareholder’s holding period with respect to such stock and no election under section 1298(b)(1) is made.",
   ⟨.inl ⟨"1297", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1297", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if such stock was, with respect to such shareholder, stock in a passive foreign investment company at any time before the qualified portion of the shareholder’s holding period with respect to such stock and no election under section 1298(b)(1) is made", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e263 : Quoted :=
  ⟨⟨"US:1297/d/4", "0f15b98446f8f21de8c67b6ed391ded96396e9669bb226d93b0fe15602cc6738"⟩,
   ⟨"US:1297/d/1", "d50a217cf8f08b3352125ba00627105010c01ecaea7d8f9cde6d7ca0d497bfbd"⟩,
   "Paragraph (1) shall not apply to stock treated as owned by a person by reason of section 1298(a)(4) (relating to the treatment of a person that has an option to acquire stock as owning such stock) unless such person establishes that such stock is owned (within the meaning of section 958(a)) by a United States shareholder (as defined in section 951(b)) who is not exempt from tax under this chapter.",
   ⟨.inl ⟨"1297", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"1297", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to stock treated as owned by a person by reason of section 1298(a)(4) (relating to the treatment of a person that has an option to acquire stock as owning such stock)", "such person establishes that such stock is owned (within the meaning of section 958(a)) by a United States shareholder (as defined in section 951(b)) who is not exempt from tax under this chapter"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e264 : Quoted :=
  ⟨⟨"US:1355/f/4", "1e3e165b60ff7552805ffa4e4c6dd1c035e1d5511be1e6d775d0a3e3850ae33b"⟩,
   ⟨"US:1355/f/1", "186615fc009aecac333ab139bf347ea04d43ec5bc5b490f3a11c8c98bd5ec67c"⟩,
   "Paragraph (1) shall not apply to any qualifying vessel which is operated in the United States domestic trade for more than 30 days during the taxable year.",
   ⟨.inl ⟨"1355", [⟨"subsection", "f"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"1355", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any qualifying vessel which is operated in the United States domestic trade for more than 30 days during the taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e265 : Quoted :=
  ⟨⟨"US:1355/g/1/B", "55f94e5ea00677612af9b7d169b4b11c5f7b2634562096f0dcf931231cb53b07"⟩,
   ⟨"US:1355/f", "4a84fe25d03a50ec30427bfedab8d240f7caeeaa7160312cb82cd2770a1b2a19"⟩,
   "subsection (f) shall not apply with respect to such vessel for such taxable year.",
   ⟨.inl ⟨"1355", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"1355", [⟨"subsection", "f"⟩]⟩, .relative "subsection" false false, "with respect to such vessel for such taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e266 : Quoted :=
  ⟨⟨"US:1355/g/2/D", "a460f723a257bb56c336f0ab2d76ba42749b2f464136d4880439f40b15d14883"⟩,
   ⟨"US:1355/g/2/A", "e0094b7fd687515c77970901f552e2f08723893d0c6a4f6258f4dbf305d346e5"⟩,
   "Subparagraph (A) shall not apply to any qualifying vessel which is operated in the United States domestic trade (other than qualified zone domestic trade) for more than 30 days during the taxable year.",
   ⟨.inl ⟨"1355", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"1355", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any qualifying vessel which is operated in the United States domestic trade (other than qualified zone domestic trade) for more than 30 days during the taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e267 : Quoted :=
  ⟨⟨"US:1357/c/2/B/ii", "68026bb12f9e9c7bd892eda1417299516d4d379f39623c3ad130acb9958591a3"⟩,
   ⟨"US:1357/c/2/B/i", "bfe20e692de587d1bd83170b16f53cd6588a7a6168ba987c1a100b4d9f5265f9"⟩,
   "Clause (i) shall not apply to any qualifying vessel which is subject to a charter entered into before the date of the enactment of this subchapter.",
   ⟨.inl ⟨"1357", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"1357", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to any qualifying vessel which is subject to a charter entered into before the date of the enactment of this subchapter", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e268 : Quoted :=
  ⟨⟨"US:1362/e/6/C", "c2edfecb6665a42d5659c2bc684f651b695de4f90f1ed4bd01578bd397129d85"⟩,
   ⟨"US:1362/e/2", "449a405d74ffb18fa4ddee42e6c0a3d7ae0c464e8e6b9e169fa31e6a28b5d04c"⟩,
   "Paragraph (2) shall not apply with respect to any item resulting from the application of section 338.",
   ⟨.inl ⟨"1362", [⟨"subsection", "e"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"1362", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "with respect to any item resulting from the application of section 338", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e269 : Quoted :=
  ⟨⟨"US:1362/e/6/D", "e865303ae3b20a09e4878968eb0ee866b07c633778818c435c33bf61bb7a6e2a"⟩,
   ⟨"US:1362/e/2", "449a405d74ffb18fa4ddee42e6c0a3d7ae0c464e8e6b9e169fa31e6a28b5d04c"⟩,
   "Paragraph (2) shall not apply to an S termination year if there is a sale or exchange of 50 percent or more of the stock in such corporation during such year.",
   ⟨.inl ⟨"1362", [⟨"subsection", "e"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"1362", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "to an S termination year if there is a sale or exchange of 50 percent or more of the stock in such corporation during such year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e270 : Quoted :=
  ⟨⟨"US:1366/f/1", "7b95d8a26052b575d891eb9f9ca1d7ed7f4b53bc11af82c792a492482e0119ec"⟩,
   ⟨"US:1366/a", "85a9bd83bb48330020aba43bb4aedb52a2b0b2fb937eb5d294e5196441c91ced"⟩,
   "Subsection (a) shall not apply with respect to any credit allowable under section 34 (relating to certain uses of gasoline and special fuels).",
   ⟨.inl ⟨"1366", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"1366", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "with respect to any credit allowable under section 34 (relating to certain uses of gasoline and special fuels)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e271 : Quoted :=
  ⟨⟨"US:1371/c/3", "5e332588163a0148c70faa385084e83e464f6f498971ba16bf9e12bb514470b4"⟩,
   ⟨"US:1371/c/1", "d46161a5c89aea3993b436f5f410cea16696bd2ad1de818163f2ec0da5bcabd4"⟩,
   "Paragraph (1) shall not apply with respect to that portion of a distribution which is treated as a dividend under section 1368(c)(2).",
   ⟨.inl ⟨"1371", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"1371", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to that portion of a distribution which is treated as a dividend under section 1368(c)(2)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e272 : Quoted :=
  ⟨⟨"US:1374/d/8/B/ii", "ab5fd4bb7079d1641f42af28d3f40992ab6f28d9513fa0029ef451bdadf9cb3d"⟩,
   ⟨"US:1374/c/1", "e3c689b560eacaeb0072006df58b9d626b95bc44963082b5eb460b5d0dcb1496"⟩,
   "Subsection (c)(1) shall not apply.",
   ⟨.inl ⟨"1374", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"1374", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "subsection" true false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e273 : Quoted :=
  ⟨⟨"US:1377/b/3/A", "a2b1f61995a17204ba9f2a767f3c208a4765bc3f5ff94b4375a9555d5bfa1383"⟩,
   ⟨"US:1377/b/1/B", "dba0ee43e6f09979b3a5c7b2b2b31c9c00245f87f6141b402ec8a48e6b83b0b4"⟩,
   "Paragraph (1)(B) shall not apply for purposes of section 1366(d)(3).",
   ⟨.inl ⟨"1377", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"1377", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "for purposes of section 1366(d)(3)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e274 : Quoted :=
  ⟨⟨"US:1391/g/3/D", "bed37170c1ec28d318fba6039332b8d23f7b88ca48405c98139c027abb0a7556"⟩,
   ⟨"US:1391/e/5", "1d1e4033f28a71092833f4c2d81352c4bd040db8d201c742d31adbc79c229b34"⟩,
   "Subsection (e)(5) shall not apply to any enterprise community designated under subsection (a) that is also nominated for designation under this subsection.",
   ⟨.inl ⟨"1391", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"1391", [⟨"subsection", "e"⟩, ⟨"paragraph", "5"⟩]⟩, .relative "subsection" true false, "to any enterprise community designated under subsection (a) that is also nominated for designation under this subsection", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e275 : Quoted :=
  ⟨⟨"US:1391/g/3/E/i", "af7828f7e9738455fb74ffb54cbe29085d0e7e26e22abee0ba731710139b93bf"⟩,
   ⟨"US:1393/a/4", "63b43f574f856e195a24f987435a07132a60401f81ff313a830c98acabfd0d80"⟩,
   "Section 1393(a)(4) shall not apply to an area nominated for designation under this subsection.",
   ⟨.inl ⟨"1391", [⟨"subsection", "g"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "i"⟩]⟩, ⟨"1393", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩]⟩, .named true "", "to an area nominated for designation under this subsection", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e276 : Quoted :=
  ⟨⟨"US:1402/j/3", "199ce241b3c77948bcc7c01c553acb92c936364b00194c812a7172a3171ee5ff"⟩,
   ⟨"US:1402/j/1", "763cf068ab28c28138bd07e9639ea14520a4ed480ce39aca5997a830a8b79fc0"⟩,
   "Paragraph (1) shall not apply to any amount allowable as a deduction under subsection (a)(12), and paragraph (1) shall be applied before determining the amount so allowable.",
   ⟨.inl ⟨"1402", [⟨"subsection", "j"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"1402", [⟨"subsection", "j"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any amount allowable as a deduction under subsection (a)(12), and paragraph (1) shall be applied before determining the amount so allowable", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e277 : Quoted :=
  ⟨⟨"US:2031/c/5/A", "7420fe48619aef5e05d7083442216da55fcaba6d9376084545952ac965b687ae"⟩,
   ⟨"US:2031/c/1", "bce2e83a4974baeef75328b69d8e328b5c29c2e4d52ad1a3a05d316102d18473"⟩,
   "Paragraph (1) shall not apply to the value of any development right retained by the donor in the conveyance of a qualified conservation easement.",
   ⟨.inl ⟨"2031", [⟨"subsection", "c"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"2031", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the value of any development right retained by the donor in the conveyance of a qualified conservation easement", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e278 : Quoted :=
  ⟨⟨"US:2032A/e/14/B", "760cfaf5579a5fb56af18dfefd2bca451443fcf4fd457b1b183ffd53d4161c25"⟩,
   ⟨"US:2032A/e/14/A", "4cccea639873660181a391d8ee10905bf35a42c6dc653f53658a5787cb9878f8"⟩,
   "Subparagraph (A) shall not apply to the extent that the fair market value of the qualified replacement property (as of the date of its acquisition) exceeds the fair market value of the replaced property (as of the date of its disposition).",
   ⟨.inl ⟨"2032A", [⟨"subsection", "e"⟩, ⟨"paragraph", "14"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"2032A", [⟨"subsection", "e"⟩, ⟨"paragraph", "14"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to the extent that the fair market value of the qualified replacement property (as of the date of its acquisition) exceeds the fair market value of the replaced property (as of the date of its disposition)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e279 : Quoted :=
  ⟨⟨"US:2035/c/3", "2e1a1c1f160906a0d426a0b018e265f523d0ad9086168bc22261caa0b75ecbd4"⟩,
   ⟨"US:2035/c/1", "0a95cdcf0620cb3473490377e9aec931bb02e4c7d23a4840fab6883361ae2019"⟩,
   "Paragraph (1) shall not apply to any transfer (other than a transfer with respect to a life insurance policy) made during a calendar year to any donee if the decedent was not required by section 6019 (other than by reason of section 6019(2)) to file any gift tax return for such year with respect to transfers to such donee.",
   ⟨.inl ⟨"2035", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"2035", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any transfer (other than a transfer with respect to a life insurance policy) made during a calendar year to any donee if the decedent was not required by section 6019 (other than by reason of section 6019(2)) to file any gift tax return for such year with respect to transfers to such donee", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e280 : Quoted :=
  ⟨⟨"US:2056/d/1/B", "ec28b1afe775b63faf7dcc9a91575c54822d6b43271ca47718e868e86dc4ca58"⟩,
   ⟨"US:2040/b", "074c9c97c5e2da3ebf62bd60bcc2763e5940c5dc627f36c9aaf11afd69d8667f"⟩,
   "section 2040(b) shall not apply.",
   ⟨.inl ⟨"2056", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"2040", [⟨"subsection", "b"⟩]⟩, .named false "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e281 : Quoted :=
  ⟨⟨"US:2056/d/2/A", "ed611d7549a543792f780fdaedfa631c8deae7062c3d0d0ea0078722b811a09f"⟩,
   ⟨"US:2056/d/1", "808f26fa9c1b4fa2b7445d5310d737af4f5908ae13debe87f6c78b886c8cdb31"⟩,
   "Paragraph (1) shall not apply to any property passing to the surviving spouse in a qualified domestic trust.",
   ⟨.inl ⟨"2056", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"2056", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any property passing to the surviving spouse in a qualified domestic trust", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e282 : Quoted :=
  ⟨⟨"US:2207A/a/2", "9bd34db7a3f6d2b77114cf3701383d2043001b6c8e4fc8ff955ee45b8ec59a2a"⟩,
   ⟨"US:2207A/a/1", "a9d9baf1b65663435c6b715b0321187c92ebaba5d68f6a073288654a5d93049f"⟩,
   "Paragraph (1) shall not apply with respect to any property to the extent that the decedent in his will (or a revocable trust) specifically indicates an intent to waive any right of recovery under this subchapter with respect to such property.",
   ⟨.inl ⟨"2207A", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"2207A", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any property to the extent that the decedent in his will (or a revocable trust) specifically indicates an intent to waive any right of recovery under this subchapter with respect to such property", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e283 : Quoted :=
  ⟨⟨"US:2207B/a/2", "684b53cb91522b88cdf99643ff4f59e5390c6bf280afeed991c739880333cf2e"⟩,
   ⟨"US:2207B/a/1", "ca3bc52ebfb16e314d900fd2045c32c7e3431a011ba4ce5cc09ae238cbb91016"⟩,
   "Paragraph (1) shall not apply with respect to any property to the extent that the decedent in his will (or a revocable trust) specifically indicates an intent to waive any right of recovery under this subchapter with respect to such property.",
   ⟨.inl ⟨"2207B", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"2207B", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any property to the extent that the decedent in his will (or a revocable trust) specifically indicates an intent to waive any right of recovery under this subchapter with respect to such property", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e284 : Quoted :=
  ⟨⟨"US:2501/a/3/A", "8aab4e4e6e50c842c531a6823c9183e88ed1c09aa76ada8da4967fc0b6adea49"⟩,
   ⟨"US:2501/a/2", "3d179a73f5523cbfaa33a5db08b48c4bd5248d2409a89344683e87e6de92a209"⟩,
   "Paragraph (2) shall not apply in the case of a donor to whom section 877(b) applies for the taxable year which includes the date of the transfer.",
   ⟨.inl ⟨"2501", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"2501", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "in the case of a donor to whom section 877(b) applies for the taxable year which includes the date of the transfer", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e285 : Quoted :=
  ⟨⟨"US:2501/a/4", "fb2b850538e5cf8dc43bfe9b82fd7ba183664c3a1964fb8076ba78658fe7844d"⟩,
   ⟨"US:2501/a/1", "26b4194238161450eb5be74bd4de801eb877feddeaa9b5d65c2a1c63b3d55f90"⟩,
   "Paragraph (1) shall not apply to the transfer of money or other property to a political organization (within the meaning of section 527(e)(1)) for the use of such organization.",
   ⟨.inl ⟨"2501", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"2501", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the transfer of money or other property to a political organization (within the meaning of section 527(e)(1)) for the use of such organization", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e286 : Quoted :=
  ⟨⟨"US:2501/a/6", "c6bc73239d6b9596e45df7f52baa9609c8c598e1d549f7881d80258b4ab995a4"⟩,
   ⟨"US:2501/a/1", "26b4194238161450eb5be74bd4de801eb877feddeaa9b5d65c2a1c63b3d55f90"⟩,
   "Paragraph (1) shall not apply to the transfer of money or other property to an organization described in paragraph (4), (5), or (6) of section 501(c) and exempt from tax under section 501(a), for the use of such organization.",
   ⟨.inl ⟨"2501", [⟨"subsection", "a"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"2501", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to the transfer of money or other property to an organization described in paragraph (4), (5), or (6) of section 501(c) and exempt from tax under section 501(a), for the use of such organization", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e287 : Quoted :=
  ⟨⟨"US:2523/f/5/B", "af53a0fe7064ed109fa22aad36179fdd3d6ddda9537649a27ab2087c5158dd84"⟩,
   ⟨"US:2523/f/5/A", "80ce7272913f06f6b7efc6e2db7df9e4f8eeb4d114ad82cee78e46c1c40d9fe1"⟩,
   "Subparagraph (A) shall not apply with respect to any property after the donee spouse is treated as having transferred such property under section 2519, or such property is includible in the donee spouse’s gross estate under section 2044.",
   ⟨.inl ⟨"2523", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"2523", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any property after the donee spouse is treated as having transferred such property under section 2519, or such property is includible in the donee spouse’s gross estate under section 2044", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e288 : Quoted :=
  ⟨⟨"US:2701/d/3/B/i", "6941c7b3fe42c14fb3e2f4d57a959e837e0404d7e049f1a8c3e5a8c10b72a02d"⟩,
   ⟨"US:2701/d/3/A/i", "08652c45e6d9bfd7f2d823e91d7c126cbfe66826c43abdd432c829f355c83017"⟩,
   "Subparagraph (A)(i) shall not apply to any interest includible in the gross estate of the transferor if a deduction with respect to such interest is allowable under section 2056 or 2106(a)(3).",
   ⟨.inl ⟨"2701", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"2701", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "subparagraph" true false, "to any interest includible in the gross estate of the transferor if a deduction with respect to such interest is allowable under section 2056 or 2106(a)(3)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e289 : Quoted :=
  ⟨⟨"US:3121/z/4/A", "a9c46439eee575d96794a93c295bba5fbd90aa5ddbc8539a716ff485335a0654"⟩,
   ⟨"US:3121/z/1", "909946df398d19fe72374bef87a3d124c900f976c4d568630d280a1c9f874775"⟩,
   "Paragraph (1) shall not apply to any services which are covered by an agreement under subsection ( l ).",
   ⟨.inl ⟨"3121", [⟨"subsection", "z"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"3121", [⟨"subsection", "z"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any services which are covered by an agreement under subsection ( l )", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e290 : Quoted :=
  ⟨⟨"US:3121/z/4/B", "6cd736be5cfb9033f12f20be3cbfd2e8306d8e1b0b1ce72f9da5863a28bed239"⟩,
   ⟨"US:3121/z/1", "909946df398d19fe72374bef87a3d124c900f976c4d568630d280a1c9f874775"⟩,
   "Paragraph (1) shall not apply to any services if the employer establishes to the satisfaction of the Secretary that the remuneration paid by such employer for such services is subject to a tax imposed by a foreign country which is substantially equivalent to the taxes imposed by this chapter.",
   ⟨.inl ⟨"3121", [⟨"subsection", "z"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"3121", [⟨"subsection", "z"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any services if the employer establishes to the satisfaction of the Secretary that the remuneration paid by such employer for such services is subject to a tax imposed by a foreign country which is substantially equivalent to the taxes imposed by this chapter", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e291 : Quoted :=
  ⟨⟨"US:3405/c/2", "ec2884a67411a94923282d4409771a1afb918190799f0f3c62ab806d3bdc39f5"⟩,
   ⟨"US:3405/c/1/B", "e4d8bc07fdd6ee857351d3364bb965f2426765327739c04e6f1fa2bb2da913ba"⟩,
   "Paragraph (1)(B) shall not apply to any distribution if the distributee elects under section 401(a)(31)(A) to have such distribution paid directly to an eligible retirement plan.",
   ⟨.inl ⟨"3405", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"3405", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "to any distribution if the distributee elects under section 401(a)(31)(A) to have such distribution paid directly to an eligible retirement plan", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e292 : Quoted :=
  ⟨⟨"US:3406/b/8/B", "0d3789dfd9afa704d10357d99603609be2e1910731e549debbb61f7be816c652"⟩,
   ⟨"US:3406/b/8/A", "cb7f6309262071601fcaec50215f01b4c43a7351fed1d426b6eda097b21599f9"⟩,
   "Subparagraph (A) shall not apply with respect to payments to any participating payee during any calendar year if one or more payments in settlement of third party network transactions made by the payor to the participating payee during the preceding calendar year were reportable payments.",
   ⟨.inl ⟨"3406", [⟨"subsection", "b"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"3406", [⟨"subsection", "b"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to payments to any participating payee during any calendar year if one or more payments in settlement of third party network transactions made by the payor to the participating payee during the preceding calendar year were reportable payments", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e293 : Quoted :=
  ⟨⟨"US:3406/g/2", "92acbbbd5909d5ec27dae88c1d777869600ccba138b2d2c5c047a609fb7de538"⟩,
   ⟨"US:3406/a", "e7dd4f86c1c1ff91ed255e4b60ea0c70688e5a711578c3a4a82e10e0530c5113"⟩,
   "Subsection (a) shall not apply to any amount for which withholding is otherwise required by this title.",
   ⟨.inl ⟨"3406", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"3406", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any amount for which withholding is otherwise required by this title", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e294 : Quoted :=
  ⟨⟨"US:4052/a/3/B", "ae6901e42ae636e0d03a313454fffffae7335b71a60af681a00c3e806237e36d"⟩,
   ⟨"US:4052/a/3/A", "e8536192ef63985a6f4d5dddb4f77d7228ad2c0ea372a0ec7420adb6602fa816"⟩,
   "Subparagraph (A) shall not apply to use of an article as material in the manufacture or production of, or as a component part of, another article to be manufactured or produced by him.",
   ⟨.inl ⟨"4052", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"4052", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to use of an article as material in the manufacture or production of, or as a component part of, another article to be manufactured or produced by him", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e295 : Quoted :=
  ⟨⟨"US:4052/f/2", "48aa477712d52cdf789458ef1194c9763e4613e449da4094d540c99728c118c1"⟩,
   ⟨"US:4052/f/1", "bfd7ddbaf6ef026eb546ebf8f9be3d8a24a53e6a015c42e686b3fb7c2df815f7"⟩,
   "Paragraph (1) shall not apply if the article (as repaired or modified) would, if new, be taxable under section 4051 and the article when new was not taxable under such section or the corresponding provision of prior law.",
   ⟨.inl ⟨"4052", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"4052", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "if the article (as repaired or modified) would, if new, be taxable under section 4051 and the article when new was not taxable under such section or the corresponding provision of prior law", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e296 : Quoted :=
  ⟨⟨"US:4082/f/1", "306c9d2711fd65ed800675ce8a047f07280125d740be0163ae006e1a85f869de"⟩,
   ⟨"US:4082/a", "66d7d2b666c6b2906937f691c0f39e0a718b905fb979d19e2b112adefa33f73f"⟩,
   "Subsection (a) shall not apply to the tax imposed under section 4081 at the Leaking Underground Storage Tank Trust Fund financing rate.",
   ⟨.inl ⟨"4082", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"4082", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to the tax imposed under section 4081 at the Leaking Underground Storage Tank Trust Fund financing rate", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e297 : Quoted :=
  ⟨⟨"US:4082/f/2", "1c39af4218f54dbbbda2b7a4dbe80df9d867c936b1c3adce1655121b2b4270e1"⟩,
   ⟨"US:4082/f/1", "306c9d2711fd65ed800675ce8a047f07280125d740be0163ae006e1a85f869de"⟩,
   "Paragraph (1) shall not apply with respect to any fuel if the Secretary determines that such fuel is destined for export or for use by the purchaser as supplies for vessels (within the meaning of section 4221(d)(3)) employed in foreign trade or trade between the United States and any of its possessions.",
   ⟨.inl ⟨"4082", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"4082", [⟨"subsection", "f"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any fuel if the Secretary determines that such fuel is destined for export or for use by the purchaser as supplies for vessels (within the meaning of section 4221(d)(3)) employed in foreign trade or trade between the United States and any of its possessions", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e298 : Quoted :=
  ⟨⟨"US:4132/c/2", "214a5807c6a060386a3706cae97e266fdf24ce529b59a4330c187900fc5ba406"⟩,
   ⟨"US:4221/a/2", "4381a68e26f056e2c16796058eeab267e026af8c287c6e9e47407991df2e7981"⟩,
   "Section 4221(a)(2) shall not apply to any vaccine shipped to a possession of the United States.",
   ⟨.inl ⟨"4132", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"4221", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, .named true "", "to any vaccine shipped to a possession of the United States", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e299 : Quoted :=
  ⟨⟨"US:4217/d/1", "db16cc442a04d51c68eff8592416bbe129fb16e8dac3953b013b67f8171a0a90"⟩,
   ⟨"US:4217/b", "6a6632b7b18ca9c147b8b209d093b1bbdfb38ebfa792cea96e019df19d9e5d8d"⟩,
   "Subsection (b) shall not apply to any lease of an article unless at the time of making the lease, or any prior lease of such article to which subsection (b) applies, the person making the lease or prior lease was also engaged in the business of selling in arm’s length transactions the same type and model of article.",
   ⟨.inl ⟨"4217", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"4217", [⟨"subsection", "b"⟩]⟩, .relative "subsection" true false, "to any lease of an article", "at the time of making the lease, or any prior lease of such article to which subsection (b) applies, the person making the lease or prior lease was also engaged in the business of selling in arm’s length transactions the same type and model of article"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e300 : Quoted :=
  ⟨⟨"US:4222/b/1", "4fef52d5de68e006fe0452a3a9991df329e680d1692cfee2a30814a39abdc182"⟩,
   ⟨"US:4222/a", "7510a95291017a4f717bf36355f420c84f39b79d87c436cb042a5d424ae5afd8"⟩,
   "Subsection (a) shall not apply to any State or local government in connection with the purchase by it of any article if such State or local government complies with such regulations relating to the use of exemption certificates in lieu of registration as the Secretary shall prescribe to carry out the purpose of this paragraph.",
   ⟨.inl ⟨"4222", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"4222", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any State or local government in connection with the purchase by it of any article if such State or local government complies with such regulations relating to the use of exemption certificates in lieu of registration as the Secretary shall prescribe to carry out the purpose of this paragraph", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e301 : Quoted :=
  ⟨⟨"US:4222/b/5", "2734d4b9a0bce2c1116554443f889de5de852587691405bf5e832a97ad62b30f"⟩,
   ⟨"US:4222/a", "7510a95291017a4f717bf36355f420c84f39b79d87c436cb042a5d424ae5afd8"⟩,
   "Subsection (a) shall not apply to a sale of an article for use by the purchaser as supplies for any vessel or aircraft if such purchaser complies with such regulations relating to the use of exemption certificates in lieu of registration as the Secretary shall prescribe to carry out the purpose of this paragraph.",
   ⟨.inl ⟨"4222", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"4222", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to a sale of an article for use by the purchaser as supplies for any vessel or aircraft if such purchaser complies with such regulations relating to the use of exemption certificates in lieu of registration as the Secretary shall prescribe to carry out the purpose of this paragraph", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e302 : Quoted :=
  ⟨⟨"US:4611/b/2", "2af97e97985fd8520a8ef4de572d5fa7ff9f29ddcd8df2aa569de9c00e0f2aad"⟩,
   ⟨"US:4611/b/1", "379e53f7dfdbfcf90c371c3fddd792257107c29fdbb242280a751b789b67de2c"⟩,
   "Paragraph (1) shall not apply to any use of crude oil for extracting oil or natural gas on the premises where such crude oil was produced.",
   ⟨.inl ⟨"4611", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"4611", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any use of crude oil for extracting oil or natural gas on the premises where such crude oil was produced", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e303 : Quoted :=
  ⟨⟨"US:4662/b/8/B", "b26fe289cbd026f60f64669defca48ff57015c5a4d95c6c0ad377068399ed51d"⟩,
   ⟨"US:4662/b/8/A", "ec6e15832c9ed8cf25f6344d6ab05264430ef713712792ae581087db56619a0a"⟩,
   "Subparagraph (A) shall not apply during any period that required corrective action by the taxpayer at the unit at which the recycling occurs is uncompleted.",
   ⟨.inl ⟨"4662", [⟨"subsection", "b"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"4662", [⟨"subsection", "b"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "during any period that required corrective action by the taxpayer at the unit at which the recycling occurs is uncompleted", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e304 : Quoted :=
  ⟨⟨"US:4662/b/10/C", "1b5b5d4c019d970e92f30db8eb4a0745bc0c7b9c7cbcfb39025c8d5bf78cfac4"⟩,
   ⟨"US:4662/b/10/A", "5a8176100469fab5668977813fe3b35ab4db8bb7c7b212a4459a74a8940c9e1d"⟩,
   "Subparagraph (A) shall not apply to any sale of any intermediate hydrocarbon stream unless the registration requirements of clauses (i) and (ii) of subsection (c)(2)(B) are satisfied.",
   ⟨.inl ⟨"4662", [⟨"subsection", "b"⟩, ⟨"paragraph", "10"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"4662", [⟨"subsection", "b"⟩, ⟨"paragraph", "10"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any sale of any intermediate hydrocarbon stream", "the registration requirements of clauses (i) and (ii) of subsection (c)(2)(B) are satisfied"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e305 : Quoted :=
  ⟨⟨"US:4942/f/2/D", "501eb8ebdfbbb93701c28aa90ef377da8a468adbb13f8e16bff64876590de867"⟩,
   ⟨"US:483", "fa77f12a3b8f7dafcb448d724798e3f2f4b2dd987acc38827dc451255d08ed33"⟩,
   "section 483 (relating to imputed interest) shall not apply in the case of a binding contract made in a taxable year beginning before January 1, 1970 .",
   ⟨.inl ⟨"4942", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"483", []⟩, .named false "imputed interest", "in the case of a binding contract made in a taxable year beginning before January 1, 1970 ", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e306 : Quoted :=
  ⟨⟨"US:4942/f/3/B", "a343cfeb0d22c8319a19c86cf825ddde727065259df6bd19c6c1f7357b593ad3"⟩,
   ⟨"US:265", "2964b9342fe6ca0c129849fa719e41c443c9c0a8099866da5cec9d134e07fd75"⟩,
   "section 265 (relating to expenses and interest relating to tax-exempt interest) shall not apply.",
   ⟨.inl ⟨"4942", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"265", []⟩, .named false "expenses and interest relating to tax-exempt interest", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e307 : Quoted :=
  ⟨⟨"US:4943/g/1", "41325bb472ee616c04cc0357b901d4a829f851bdfcaae3fc060317f34a9254fb"⟩,
   ⟨"US:4943/a", "6b1e84dadd1fd5ea79254521b19dd91f1176f4ef72fe22402bfc1512836a6d31"⟩,
   "Subsection (a) shall not apply with respect to the holdings of a private foundation in any business enterprise which meets the requirements of paragraphs (2), (3), and (4) for the taxable year.",
   ⟨.inl ⟨"4943", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"4943", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "with respect to the holdings of a private foundation in any business enterprise which meets the requirements of paragraphs (2), (3), and (4) for the taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e308 : Quoted :=
  ⟨⟨"US:4975/f/6/B/ii", "5609282f1ee3caaa932d13b6b1d8514952d3002a0a2e68a35fb500a258312dd7"⟩,
   ⟨"US:4975/f/6/A/iii", "17a0caca83933c921c5718398161fd327fa45957d25765dd54f831b328ab3ad9"⟩,
   "Subparagraph (A)(iii) shall not apply to a transaction which consists of a sale of employer securities to an employee stock ownership plan (as defined in subsection (e)(7)) by a shareholder-employee, a member of the family (as defined in section 267(c)(4)) of such shareholder-employee, or a corporation in which such a shareholder-employee owns stock representing a 50 percent or greater interest described in subparagraph (A).",
   ⟨.inl ⟨"4975", [⟨"subsection", "f"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"4975", [⟨"subsection", "f"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "iii"⟩]⟩, .relative "subparagraph" true false, "to a transaction which consists of a sale of employer securities to an employee stock ownership plan (as defined in subsection (e)(7)) by a shareholder-employee, a member of the family (as defined in section 267(c)(4)) of such shareholder-employee, or a corporation in which such a shareholder-employee owns stock representing a 50 percent or greater interest described in subparagraph (A)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e309 : Quoted :=
  ⟨⟨"US:4976/b/2", "d44340fad26d6647743cc2bfd246a152992a80946d05dcdc93c52f4f48edcf9b"⟩,
   ⟨"US:4976/b/1/B", "5d2d382c6fbd2250e3a1e01568aa6af946449818195f50b0a9bfbf875d0be641"⟩,
   "Paragraph (1)(B) shall not apply to any plan maintained pursuant to an agreement between employee representatives and 1 or more employers if the Secretary finds that such agreement is a collective bargaining agreement and that the benefits referred to in paragraph (1)(B) were the subject of good faith bargaining between such employee representatives and such employer or employers.",
   ⟨.inl ⟨"4976", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"4976", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "to any plan maintained pursuant to an agreement between employee representatives and 1 or more employers if the Secretary finds that such agreement is a collective bargaining agreement and that the benefits referred to in paragraph (1)(B) were the subject of good faith bargaining between such employee representatives and such employer or employers", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e310 : Quoted :=
  ⟨⟨"US:4976/b/3", "72ccb6555e42736232196d83111bf7bd17055f54c75eb1c996561ee085ee96ff"⟩,
   ⟨"US:4976/b/1/C", "6e5ef2f57279b77bc2102b0d27340549557e1efa93688eebe9b78d26e31acf13"⟩,
   "Paragraph (1)(C) shall not apply to any amount attributable to a contribution to the fund which is not allowable as a deduction under section 419 for the taxable year or any prior taxable year (and such contribution shall not be included in any carryover under section 419(d)).",
   ⟨.inl ⟨"4976", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"4976", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩]⟩, .relative "paragraph" true false, "to any amount attributable to a contribution to the fund which is not allowable as a deduction under section 419 for the taxable year or any prior taxable year (and such contribution shall not be included in any carryover under section 419(d))", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e311 : Quoted :=
  ⟨⟨"US:5061/d/4/B/i", "539791f4b15f3e1aa6b067b60018eeacde764fe83ea2a6c480f3c4510f561a0f"⟩,
   ⟨"US:5061/d/4/A/i", "1d375d3e4f9d9fcc45de7eb2ccab176df54189c507b4bf6e4a5a8c2f33def9e3"⟩,
   "Subparagraph (A)(i) shall not apply to any taxpayer for any portion of the calendar year following the first date on which the aggregate amount of tax due under subparts A, C, and D and section 7652 from such taxpayer during such calendar year exceeds $50,000, and any tax under such subparts which has not been paid on such date shall be due on the 14th day after the last day of the semimonthly period in which such date occurs.",
   ⟨.inl ⟨"5061", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"5061", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "i"⟩]⟩, .relative "subparagraph" true false, "to any taxpayer for any portion of the calendar year following the first date on which the aggregate amount of tax due under subparts A, C, and D and section 7652 from such taxpayer during such calendar year exceeds $50,000, and any tax under such subparts which has not been paid on such date shall be due on the 14th day after the last day of the semimonthly period in which such date occurs", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e312 : Quoted :=
  ⟨⟨"US:5061/d/4/B/ii", "70b569957c7ceba34a435eff84a8f63d36568355b74d3eaa5fdd9eb039d95a71"⟩,
   ⟨"US:5061/d/4/A/ii", "4128d8924673c304a0e12b090dff3f447b121948f4900d5b8f2d8be390707e14"⟩,
   "Subparagraph (A)(ii) shall not apply to any taxpayer for any portion of the calendar year following the first date on which the aggregate amount of tax due under subparts A, C, and D and section 7652 from such taxpayer during such calendar year exceeds $1,000, and any tax under such subparts which has not been paid on such date shall be due on the 14th day after the last day of the calendar quarter in which such date occurs.",
   ⟨.inl ⟨"5061", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"5061", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .relative "subparagraph" true false, "to any taxpayer for any portion of the calendar year following the first date on which the aggregate amount of tax due under subparts A, C, and D and section 7652 from such taxpayer during such calendar year exceeds $1,000, and any tax under such subparts which has not been paid on such date shall be due on the 14th day after the last day of the calendar quarter in which such date occurs", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e313 : Quoted :=
  ⟨⟨"US:5171/d/2", "acfb1a3427ef0fe5a5f4b057c64364dfc3e58b8ed124e0de6528f6dc1f8b8254"⟩,
   ⟨"US:5171/d/1", "0fb4af2db8eedd17aaa3a0e5de9cb8f391928c6897f27052ecea25a51d86e004"⟩,
   "Paragraph (1) shall not apply to any agency of a State or political subdivision thereof or to any officer or employee of any such agency, and no such agency, officer, or employee shall be required to obtain a permit thereunder.",
   ⟨.inl ⟨"5171", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"5171", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any agency of a State or political subdivision thereof or to any officer or employee of any such agency, and no such agency, officer, or employee shall be required to obtain a permit thereunder", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e314 : Quoted :=
  ⟨⟨"US:5401/c", "ef3d04a0bacdd96e81097dabfbabdd9273e07d8c35a4c150513851208d121b74"⟩,
   ⟨"US:5401/b", "97f7cfed30a84daebf7e6da0084a79aa087f0c827b2cb8c6f38ac96a795fe6ce"⟩,
   "Subsection (b) shall not apply to any taxpayer for any period described in section 5551(d).",
   ⟨.inl ⟨"5401", [⟨"subsection", "c"⟩]⟩, ⟨"5401", [⟨"subsection", "b"⟩]⟩, .relative "subsection" true false, "to any taxpayer for any period described in section 5551(d)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e315 : Quoted :=
  ⟨⟨"US:5761/d/3/A", "ccc023be47ea2ba8aa088a0a5e5686fd2e76ad8e1d7abaf6c2668a927efd5fcf"⟩,
   ⟨"US:5761/d/2", "3c3ad98f0f734d624e3e012581d6783c072d4b01d7dd6a9949bdc18c7d09be48"⟩,
   "Paragraph (2) shall not apply to any tobacco product sold in connection with a delivery sale.",
   ⟨.inl ⟨"5761", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"5761", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "to any tobacco product sold in connection with a delivery sale", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e316 : Quoted :=
  ⟨⟨"US:6015/c/4/B/ii/II", "a94ed08d457e40599c9992a2d5f0a2642146e114da0c26dfd2f65362ea2e09d8"⟩,
   ⟨"US:6015/c/4/B/ii/I", "8f3920b83bb4f17ac33f824fb85abd1dae6c0f50fac1fc7f2c88ac7d83bd979c"⟩,
   "Subclause (I) shall not apply to any transfer pursuant to a decree of divorce or separate maintenance or a written instrument incident to such a decree or to any transfer which an individual establishes did not have as its principal purpose the avoidance of tax or payment of tax.",
   ⟨.inl ⟨"6015", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "II"⟩]⟩, ⟨"6015", [⟨"subsection", "c"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "I"⟩]⟩, .relative "subclause" true false, "to any transfer pursuant to a decree of divorce or separate maintenance or a written instrument incident to such a decree or to any transfer which an individual establishes did not have as its principal purpose the avoidance of tax or payment of tax", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e317 : Quoted :=
  ⟨⟨"US:6033/e/3", "c71cc64a93eeafb218fdcb7914bdf1f0bfe00e9432a4af6fdbd58738ce8ab949"⟩,
   ⟨"US:6033/e/1/A", "c0d64f6a84462ec80281e576d69515e394eb1b50ef169fded37d3b56fd6f9cea"⟩,
   "Paragraph (1)(A) shall not apply to an organization which establishes to the satisfaction of the Secretary that substantially all of the dues or other similar amounts paid by persons to such organization are not deductible without regard to section 162(e).",
   ⟨.inl ⟨"6033", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"6033", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "paragraph" true false, "to an organization which establishes to the satisfaction of the Secretary that substantially all of the dues or other similar amounts paid by persons to such organization are not deductible without regard to section 162(e)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e318 : Quoted :=
  ⟨⟨"US:6038B/c/2", "343a46fe8d9a93842bf5f6c160836e356ca6001f060d6bcdc779c5782fbf0967"⟩,
   ⟨"US:6038B/c/1", "614417c2114eac1655bc2c64a85d36f6f1de87faae0a4e689aecdca818a83950"⟩,
   "Paragraph (1) shall not apply to any failure if the United States person shows such failure is due to reasonable cause and not to willful neglect.",
   ⟨.inl ⟨"6038B", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6038B", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any failure if the United States person shows such failure is due to reasonable cause and not to willful neglect", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e319 : Quoted :=
  ⟨⟨"US:6039F/c/2", "a5c47c036f142e977858cd121daf004b1ae211be93ffc4cb9b85f2ed5146bd3f"⟩,
   ⟨"US:6039F/c/1", "2899f6e49063ffce1f63af52e142cce6ab59abc0d51facb094a6883c56c38657"⟩,
   "Paragraph (1) shall not apply to any failure to report a foreign gift if the United States person shows that the failure is due to reasonable cause and not due to willful neglect.",
   ⟨.inl ⟨"6039F", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6039F", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any failure to report a foreign gift if the United States person shows that the failure is due to reasonable cause and not due to willful neglect", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e320 : Quoted :=
  ⟨⟨"US:6050J/b", "01881b0147304517bf621347342948238b3e281e1c4e6880dd25526d2e96e066"⟩,
   ⟨"US:6050J/a", "818d83be2192f663279f69005bdbe939c1faf4dfd1e114e3af3040a4ed6137ad"⟩,
   "Subsection (a) shall not apply to any loan to an individual secured by an interest in tangible personal property which is not held for investment and which is not used in a trade or business.",
   ⟨.inl ⟨"6050J", [⟨"subsection", "b"⟩]⟩, ⟨"6050J", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any loan to an individual secured by an interest in tangible personal property which is not held for investment and which is not used in a trade or business", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e321 : Quoted :=
  ⟨⟨"US:6050P/b", "c011e426e42fd22e9f205e5a3ed9aac1c90c7b428b91a6e45bdfa62b632ff95c"⟩,
   ⟨"US:6050P/a", "f2650915c89f3aaba44659dc731e8d4a8567258fd034d90268d43e8c36a707b3"⟩,
   "Subsection (a) shall not apply to any discharge of less than $600.",
   ⟨.inl ⟨"6050P", [⟨"subsection", "b"⟩]⟩, ⟨"6050P", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any discharge of less than $600", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e322 : Quoted :=
  ⟨⟨"US:6104/d/4", "e4f1ca0da333e57a2b7c43ec4a37551cc5806ef53a6c0e9c41c8805587a9caa1"⟩,
   ⟨"US:6104/d/1/B", "ca08af00ba84c8550fe1e84770ca72b83ecc26a45309d0c15b374bd8b5102013"⟩,
   "Paragraph (1)(B) shall not apply to any request if, in accordance with regulations promulgated by the Secretary, the organization has made the requested documents widely available, or the Secretary determines, upon application by an organization, that such request is part of a harassment campaign and that compliance with such request is not in the public interest.",
   ⟨.inl ⟨"6104", [⟨"subsection", "d"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"6104", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "to any request if, in accordance with regulations promulgated by the Secretary, the organization has made the requested documents widely available, or the Secretary determines, upon application by an organization, that such request is part of a harassment campaign and that compliance with such request is not in the public interest", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e323 : Quoted :=
  ⟨⟨"US:6110/d/2", "4981f7bfb20918493fad46efef7433f520edfdc4748f666f491e95d41d005c4e"⟩,
   ⟨"US:6110/d/1", "8596f5576fcd1dc561b23aad87f816b326c722762e3fa84863b5e8d3ad088ca5"⟩,
   "Paragraph (1) shall not apply to any communication made by the Chief of Staff of the Joint Committee on Taxation.",
   ⟨.inl ⟨"6110", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6110", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any communication made by the Chief of Staff of the Joint Committee on Taxation", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e324 : Quoted :=
  ⟨⟨"US:6110/h/5", "747db468b3f9537847a1a426b7d8f47c1260a9dcb4cbe7135dc74b4938ca2060"⟩,
   ⟨"US:6110/d", "8892505df479d162093d38e333a32ce461a3d2618211e03893d932c44b7248cc"⟩,
   "Subsection (d) shall not apply to any written determination described in paragraph (1).",
   ⟨.inl ⟨"6110", [⟨"subsection", "h"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"6110", [⟨"subsection", "d"⟩]⟩, .relative "subsection" true false, "to any written determination described in paragraph (1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e325 : Quoted :=
  ⟨⟨"US:6213/b/5/B", "28a2c14cca550c92699c2f69b4cc330e377458efc16328a8e4426bbe5f675d39"⟩,
   ⟨"US:6213/a", "5a189c942330d07e10131376e5d37ac55fb6a5611ea9011d1c2e10b3a6993a65"⟩,
   "subsection (a) shall not apply with respect to the amount of such assessment.",
   ⟨.inl ⟨"6213", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6213", [⟨"subsection", "a"⟩]⟩, .relative "subsection" false false, "with respect to the amount of such assessment", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e326 : Quoted :=
  ⟨⟨"US:6325/b/4/D", "4840135df110649d6808bd2bba35ea14c67841d415f71356e59aba0b65e63a59"⟩,
   ⟨"US:6325/b/4/A", "ed9b99c78ff859e7b72731a3d03425eed98d87f196632495c4739272b9270752"⟩,
   "Subparagraph (A) shall not apply if the owner of the property is the person whose unsatisfied liability gave rise to the lien.",
   ⟨.inl ⟨"6325", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "D"⟩]⟩, ⟨"6325", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if the owner of the property is the person whose unsatisfied liability gave rise to the lien", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e327 : Quoted :=
  ⟨⟨"US:6330/e/2", "3a1abfa857ac9ff2a648c9d7dd3d937d8e7f1b2379582563e34c69d6cf494573"⟩,
   ⟨"US:6330/e/1", "807f229b56afa82918d8fe08a3936034a03ae4d94a55c00de1079ff37c1b1cb5"⟩,
   "Paragraph (1) shall not apply to a levy action while an appeal is pending if the underlying tax liability is not at issue in the appeal and the court determines that the Secretary has shown good cause not to suspend the levy.",
   ⟨.inl ⟨"6330", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6330", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a levy action while an appeal is pending if the underlying tax liability is not at issue in the appeal and the court determines that the Secretary has shown good cause not to suspend the levy", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e328 : Quoted :=
  ⟨⟨"US:6331/d/3", "6204d6dfd5fa6de1ab12bcb4e2efba20661970d885773f2b9c565b4bbe566d1f"⟩,
   ⟨"US:6331/d/1", "c10d5e8f8752be315dcd44f2540c28772f8b4d9824ff1e0a8c426d3e43af20fc"⟩,
   "Paragraph (1) shall not apply to a levy if the Secretary has made a finding under the last sentence of subsection (a) that the collection of tax is in jeopardy.",
   ⟨.inl ⟨"6331", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"6331", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a levy if the Secretary has made a finding under the last sentence of subsection (a) that the collection of tax is in jeopardy", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e329 : Quoted :=
  ⟨⟨"US:6343/f/3/B", "a5712a253d2830065044f5ceef7ea57e44fba8c153d78bd8a38cf358474b2a49"⟩,
   ⟨"US:6343/f/3/A", "ae1e763b6ff992004598b95f26848edd50b7e040895b41e10693c965f632bfa2"⟩,
   "Subparagraph (A) shall not apply to a rollover contribution under this subsection which is made from an eligible retirement plan which is not a Roth IRA or a designated Roth account (within the meaning of section 402A) to a Roth IRA or a designated Roth account under an eligible retirement plan.",
   ⟨.inl ⟨"6343", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6343", [⟨"subsection", "f"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to a rollover contribution under this subsection which is made from an eligible retirement plan which is not a Roth IRA or a designated Roth account (within the meaning of section 402A) to a Roth IRA or a designated Roth account under an eligible retirement plan", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e330 : Quoted :=
  ⟨⟨"US:6417/d/6/B", "0da8bbb593c6ca6c29a9921c294835b8f42700e640c568b638f23cc3a2a5cb56"⟩,
   ⟨"US:6417/d/6/A/ii", "392f33d3bdc7191486352cad4528b1b56ffebfd9c58861b212bbda2abe113556"⟩,
   "Subparagraph (A)(ii) shall not apply if the applicable entity demonstrates to the satisfaction of the Secretary that the excessive payment resulted from reasonable cause.",
   ⟨.inl ⟨"6417", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6417", [⟨"subsection", "d"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .relative "subparagraph" true false, "if the applicable entity demonstrates to the satisfaction of the Secretary that the excessive payment resulted from reasonable cause", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e331 : Quoted :=
  ⟨⟨"US:6418/g/2/B", "50e06a3534e13bd9fd318885e2aa6f8773d51b0523a952f41940f38db0a4ffc8"⟩,
   ⟨"US:6418/g/2/A/ii", "f69e9cd5043081f09123f2e25d9738632472122e6ea933676ccdd57fb99f1379"⟩,
   "Subparagraph (A)(ii) shall not apply if the transferee taxpayer demonstrates to the satisfaction of the Secretary that the excessive credit transfer resulted from reasonable cause.",
   ⟨.inl ⟨"6418", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6418", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .relative "subparagraph" true false, "if the transferee taxpayer demonstrates to the satisfaction of the Secretary that the excessive credit transfer resulted from reasonable cause", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e332 : Quoted :=
  ⟨⟨"US:6421/b/2", "f35a376e0f5efbf5fe63bb48aa03393b8edb0abc899d1d2fe5789c272044246b"⟩,
   ⟨"US:6421/b/1/A", "b61eeab96af0cf9aa704041600925e039527884be927a00854386bc922d786a5"⟩,
   "Paragraph (1)(A) shall not apply in respect of gasoline used in any automobile bus while engaged in furnishing transportation which is not scheduled and not along regular routes unless the seating capacity of such bus is at least 20 adults (not including the driver).",
   ⟨.inl ⟨"6421", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6421", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "paragraph" true false, "in respect of gasoline used in any automobile bus while engaged in furnishing transportation which is not scheduled and not along regular routes", "the seating capacity of such bus is at least 20 adults (not including the driver)"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e333 : Quoted :=
  ⟨⟨"US:6421/i/2", "a922404e57fcd4701c7e91869417160b93fe633209a660004faf941e818b5fc8"⟩,
   ⟨"US:6421/i/1", "3ab8a254987c62982f0956f874873106e0aee45405bd26bcaf697ed1945ebe6e"⟩,
   "Paragraph (1) shall not apply to a payment of a claim filed under subsection (d)(2).",
   ⟨.inl ⟨"6421", [⟨"subsection", "i"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6421", [⟨"subsection", "i"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a payment of a claim filed under subsection (d)(2)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e334 : Quoted :=
  ⟨⟨"US:6427/b/2/B", "98c269fb6df12f7ec0cf5d9825186cb1025483046d667bf527df06e68458380c"⟩,
   ⟨"US:6427/b/2/A", "b0ba1ca659cb751b17c398220d7d8e6188ba2e7b843dde08149396729a523fed"⟩,
   "Subparagraph (A) shall not apply to fuel used in an automobile bus while engaged in the transportation described in paragraph (1)(B).",
   ⟨.inl ⟨"6427", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6427", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to fuel used in an automobile bus while engaged in the transportation described in paragraph (1)(B)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e335 : Quoted :=
  ⟨⟨"US:6427/b/3", "0866925204588175baa58de2a1ca987a055fcef3f3c321b40465c5073a0cef6b"⟩,
   ⟨"US:6427/b/1/A", "531eff7dd6ee593bce3a584935aca3463a6948fa055060d332027889a21afff9"⟩,
   "Paragraph (1)(A) shall not apply in respect of fuel used in any automobile bus while engaged in furnishing transportation which is not scheduled and not along regular routes unless the seating capacity of such bus is at least 20 adults (not including the driver).",
   ⟨.inl ⟨"6427", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"6427", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "paragraph" true false, "in respect of fuel used in any automobile bus while engaged in furnishing transportation which is not scheduled and not along regular routes", "the seating capacity of such bus is at least 20 adults (not including the driver)"⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e336 : Quoted :=
  ⟨⟨"US:6427/k/2", "bdfbe7d28cb1f1620247e0ae216b4d2296320ce05cb315d10793e322980245bc"⟩,
   ⟨"US:6427/k/1", "639f8039c505b8fc7ef1d628c23eb7c1b4a1d84e43dada98caf384fb70b98d12"⟩,
   "Paragraph (1) shall not apply to a payment of a claim filed under paragraph (2), (3), or (4) of subsection (i).",
   ⟨.inl ⟨"6427", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6427", [⟨"subsection", "k"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to a payment of a claim filed under paragraph (2), (3), or (4) of subsection (i)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e337 : Quoted :=
  ⟨⟨"US:6427/l/5/A", "fe4063488e48cb9bfd4b5dd1d7fa65c0a8ad0885f47c36a9410c02dda063362d"⟩,
   ⟨"US:6427/l/1", "d2ee7ec8cb3a06aed1ed6612361f8666eb274d0510b13e5c3e6eb248e1c89ab1"⟩,
   "Paragraph (1) shall not apply to diesel fuel or kerosene used by a State or local government.",
   ⟨.inl ⟨"6427", [⟨"subsection", "l"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "A"⟩]⟩, ⟨"6427", [⟨"subsection", "l"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to diesel fuel or kerosene used by a State or local government", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e338 : Quoted :=
  ⟨⟨"US:6428A/g/5", "fca4a0c4ff16e1c27f5bf5c5a945be1d4522452f73993b9add457e931443f905"⟩,
   ⟨"US:6428A/g/2", "b012ea3437076d338e03ae58b71fee914f96b91810de1dddd662987482afd855"⟩,
   "Paragraph (2) shall not apply in the case where at least 1 spouse was a member of the Armed Forces of the United States at any time during the taxable year and the valid identification number of at least 1 spouse is included on the return of tax for the taxable year.",
   ⟨.inl ⟨"6428A", [⟨"subsection", "g"⟩, ⟨"paragraph", "5"⟩]⟩, ⟨"6428A", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩]⟩, .relative "paragraph" true false, "in the case where at least 1 spouse was a member of the Armed Forces of the United States at any time during the taxable year and the valid identification number of at least 1 spouse is included on the return of tax for the taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e339 : Quoted :=
  ⟨⟨"US:6428B/e/2/E", "6f7da1632e351f16e22dcdd2398c26684142aaaa5cc06f0b57e05703a7d13ec7"⟩,
   ⟨"US:6428B/e/2/B", "374b1e774d0e2e25a9aa41dff44f8b48acbe535788a82865aac2cb37008e04f7"⟩,
   "Subparagraph (B) shall not apply in the case where at least 1 spouse was a member of the Armed Forces of the United States at any time during the taxable year and the valid identification number of at least 1 spouse is included on the return of tax for the taxable year.",
   ⟨.inl ⟨"6428B", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "E"⟩]⟩, ⟨"6428B", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "subparagraph" true false, "in the case where at least 1 spouse was a member of the Armed Forces of the United States at any time during the taxable year and the valid identification number of at least 1 spouse is included on the return of tax for the taxable year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e340 : Quoted :=
  ⟨⟨"US:6511/d/8/B", "893bc82809c08049df4a7d3ac98462d5d7acfd41b12574b2c32278360cfbe9db"⟩,
   ⟨"US:6511/d/8/A", "a3a265550aa1a0fdcdf5cb50a2e8a80347fcc4f16b3c0d0c2373386b6053ad80"⟩,
   "Subparagraph (A) shall not apply with respect to any taxable year which began more than 5 years before the date of such determination.",
   ⟨.inl ⟨"6511", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6511", [⟨"subsection", "d"⟩, ⟨"paragraph", "8"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any taxable year which began more than 5 years before the date of such determination", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e341 : Quoted :=
  ⟨⟨"US:6622/b", "53d83ec3273e4486cf54362470132309092aac51102cf2b9c5ca65cd637efa82"⟩,
   ⟨"US:6622/a", "07f61cfda87d91161e7c716d33f936703ea9335df7997e61c8c1d4c4e9b0ceb2"⟩,
   "Subsection (a) shall not apply for purposes of computing the amount of any addition to tax under section 6654 or 6655.",
   ⟨.inl ⟨"6622", [⟨"subsection", "b"⟩]⟩, ⟨"6622", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "for purposes of computing the amount of any addition to tax under section 6654 or 6655", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e342 : Quoted :=
  ⟨⟨"US:6658/b", "854e85e3ed6e99dc0046e499a2e727333f3a4bc421474dbef8d64ff7ad4f8c59"⟩,
   ⟨"US:6658/a", "0ea9d200f1653e988a480793b4711031bc2ae54ac3780780d4643f0665ed1f7f"⟩,
   "Subsection (a) shall not apply to any liability for an addition to the tax which arises from the failure to pay or deposit a tax withheld or collected from others and required to be paid to the United States.",
   ⟨.inl ⟨"6658", [⟨"subsection", "b"⟩]⟩, ⟨"6658", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any liability for an addition to the tax which arises from the failure to pay or deposit a tax withheld or collected from others and required to be paid to the United States", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e343 : Quoted :=
  ⟨⟨"US:6662/d/2/C/i", "ecb24c0aba4976a34923143b3691c649f7a55d81b318a3c853cf2282abf4d8f9"⟩,
   ⟨"US:6662/d/2/B", "8c7af40692be820ab0ec31a85eb200ca8752a9cd904a562b526ba8576bcdd775"⟩,
   "Subparagraph (B) shall not apply to any item attributable to a tax shelter.",
   ⟨.inl ⟨"6662", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, ⟨"6662", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "subparagraph" true false, "to any item attributable to a tax shelter", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e344 : Quoted :=
  ⟨⟨"US:6664/c/2", "a05ce5148631ff797a774754f9700424a8755ad6f48720314351b823b6c150b3"⟩,
   ⟨"US:6664/c/1", "48e04e905c4e21043959ab8cf577b6fb46477e45743dbbdb7862c5ab25d47ffb"⟩,
   "Paragraph (1) shall not apply to any portion of an underpayment which is attributable to one or more transactions described in section 6662(b)(6) or to any disallowance of a deduction described in section 6662(b)(10).",
   ⟨.inl ⟨"6664", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6664", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any portion of an underpayment which is attributable to one or more transactions described in section 6662(b)(6) or to any disallowance of a deduction described in section 6662(b)(10)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e345 : Quoted :=
  ⟨⟨"US:6664/d/2", "38d6f10e574a9a7852c0b636fa652ddbf46b8c2131a565af19507c58885cf77e"⟩,
   ⟨"US:6664/d/1", "b1d3c3ee6cc961f13d6cae69b4567e895ec066428221e4018f61fcf22261b7aa"⟩,
   "Paragraph (1) shall not apply to any portion of a reportable transaction understatement which is attributable to one or more transactions described in section 6662(b)(6).",
   ⟨.inl ⟨"6664", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"6664", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any portion of a reportable transaction understatement which is attributable to one or more transactions described in section 6662(b)(6)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e346 : Quoted :=
  ⟨⟨"US:6721/c/3/B", "b66ed2dcf8330382d083895aeb39c98a327bb08da6f297f21a3dab7a3bdd1e4f"⟩,
   ⟨"US:6721/c/3/A", "456c7f1416b34e2733711e0b80c2f8962c63d8e9159031a365c2dbfd90ce9a5a"⟩,
   "Subparagraph (A) shall not apply with respect to any incorrect dollar amount to the extent that such error relates to an amount with respect to which an election is made under section 6722(c)(3)(B).",
   ⟨.inl ⟨"6721", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6721", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "with respect to any incorrect dollar amount to the extent that such error relates to an amount with respect to which an election is made under section 6722(c)(3)(B)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e347 : Quoted :=
  ⟨⟨"US:6722/c/3/B", "218f3e4057e4203d7840198a20b0f64fcd2483ec526f1b9852a3c05f87ff9288"⟩,
   ⟨"US:6722/c/3/A", "a315507d6663498c823adc76b77fb89914efff30b52b882879b8a52979e979c0"⟩,
   "Subparagraph (A) shall not apply to any payee statement if the person to whom such statement is required to be furnished makes an election (at such time and in such manner as the Secretary may prescribe) that subparagraph (A) not apply with respect to such statement.",
   ⟨.inl ⟨"6722", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"6722", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any payee statement if the person to whom such statement is required to be furnished makes an election (at such time and in such manner as the Secretary may prescribe) that subparagraph (A) not apply with respect to such statement", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e348 : Quoted :=
  ⟨⟨"US:7216/b/2", "ce5bf45cda177f823a3f08b62bcc611174bffc852bcf92f8e4e2a39648e0fd8f"⟩,
   ⟨"US:7216/a", "3162595db48f07f46f607cd1c985492dc0922489a3832e5694fba6430ad6b856"⟩,
   "Subsection (a) shall not apply to the use of information in the preparation of, or in connection with the preparation of, State and local tax returns and declarations of estimated tax of the person to whom the information relates.",
   ⟨.inl ⟨"7216", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"7216", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to the use of information in the preparation of, or in connection with the preparation of, State and local tax returns and declarations of estimated tax of the person to whom the information relates", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e349 : Quoted :=
  ⟨⟨"US:7435/f", "ca33c31ecee2355770bf8885c500bcf261ac30cfe0f1673a4b22e1593fbfdea2"⟩,
   ⟨"US:7435/a", "217a98a9476623b9185fa3dacf97dd240b89cb8d2415b3aeb27d3272d5d14f24"⟩,
   "Subsection (a) shall not apply to information conveyed to an attorney, certified public accountant, or enrolled agent for the purpose of perpetrating a fraud or crime.",
   ⟨.inl ⟨"7435", [⟨"subsection", "f"⟩]⟩, ⟨"7435", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to information conveyed to an attorney, certified public accountant, or enrolled agent for the purpose of perpetrating a fraud or crime", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e350 : Quoted :=
  ⟨⟨"US:7491/a/3", "ab5d5cffb6c70b61eff4b1b287b069228bfd67357b65a72236ab660bb28c0045"⟩,
   ⟨"US:7491/a/1", "85c86d944eff162f8a67438519a86d05a2b1c235aaf1dc5aff7cab0d9946afd7"⟩,
   "Paragraph (1) shall not apply to any issue if any other provision of this title provides for a specific burden of proof with respect to such issue.",
   ⟨.inl ⟨"7491", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"7491", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any issue if any other provision of this title provides for a specific burden of proof with respect to such issue", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e351 : Quoted :=
  ⟨⟨"US:7502/e/3", "2510938c4fb7cc57a1f941b4dff2a866ba73bf49262df0e0f8e181d95604324b"⟩,
   ⟨"US:7502/e/1", "85b70cc96b8cc52b5f76f15a077d6b9fdb9ea6b43c364f4e6a8eee376ce11264"⟩,
   "Paragraph (1) shall not apply with respect to any deposit of $20,000 or more by any person who is required to deposit any tax more than once a month.",
   ⟨.inl ⟨"7502", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"7502", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any deposit of $20,000 or more by any person who is required to deposit any tax more than once a month", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e352 : Quoted :=
  ⟨⟨"US:7508/b/1", "852e94c944ca7f2054972cffd4e202f1f17f6c77f7e0a4c2787b90f17207e9a7"⟩,
   ⟨"US:7508/a", "dcc35bc31ff0eb54fdcf4a13be259e343ec13200906b110b0ec09e5ead0172c6"⟩,
   "Subsection (a) shall not apply for purposes of determining the amount of interest on any overpayment of tax.",
   ⟨.inl ⟨"7508", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"7508", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "for purposes of determining the amount of interest on any overpayment of tax", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e353 : Quoted :=
  ⟨⟨"US:7609/c/3", "bda1cb54ef619475192bb1c58ba526908e013f7fee25cf5f6353c4c1155a182e"⟩,
   ⟨"US:7609/a", "a41eb25c16805a308ba50d94049bbfcaf1740783642ecc364d1fa6d8d06b789f"⟩,
   "Subsection (a) shall not apply to any summons described in subsection (f) or (g).",
   ⟨.inl ⟨"7609", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩]⟩, ⟨"7609", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to any summons described in subsection (f) or (g)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e354 : Quoted :=
  ⟨⟨"US:7623/b/2/B", "68ff78b2195332b4cd0c6d0daf6fc8638e61c0633abb2b15120088a03ca5b76e"⟩,
   ⟨"US:7623/b/2/A", "0580534057fab6a7614637ce00fc771b796534cf3fa51279459ece24414fc161"⟩,
   "Subparagraph (A) shall not apply if the information resulting in the initiation of the action described in paragraph (1) was originally provided by the individual described in paragraph (1).",
   ⟨.inl ⟨"7623", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"7623", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "if the information resulting in the initiation of the action described in paragraph (1) was originally provided by the individual described in paragraph (1)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e355 : Quoted :=
  ⟨⟨"US:7652/e/4", "2482096cf2426a01a5f88fd924ca0c086451ff216902f7a2161c1fa21c5273ec"⟩,
   ⟨"US:7652/e/1", "89f793f6837c4f2e988bf427aecba07a6dbb5976edfb851fab3bcec578b720c0"⟩,
   "Paragraph (1) shall not apply with respect to any rum subject to tax under subsection (a) or (b).",
   ⟨.inl ⟨"7652", [⟨"subsection", "e"⟩, ⟨"paragraph", "4"⟩]⟩, ⟨"7652", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "with respect to any rum subject to tax under subsection (a) or (b)", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e356 : Quoted :=
  ⟨⟨"US:7701/b/2/C/ii", "5940deddfe7b67825d45cfc19eec94661ec5820849d44e59ac65956436392fbd"⟩,
   ⟨"US:7701/b/2/C/i", "bcb5988d466b2acb571175145fd746520a00b4403a6de94539851b24a5cda415"⟩,
   "Clause (i) shall not apply to more than 10 days on which the individual is present in the United States.",
   ⟨.inl ⟨"7701", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "ii"⟩]⟩, ⟨"7701", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩, ⟨"clause", "i"⟩]⟩, .relative "clause" true false, "to more than 10 days on which the individual is present in the United States", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e357 : Quoted :=
  ⟨⟨"US:7702B/b/2/B/i", "ca5f98673bf7d5d055c701a32b3edd0e6047c76466f1c1bc5a4d11b1bdb8c947"⟩,
   ⟨"US:7702B/b/1/B", "25a1d24bfd958f7cb810a5b0a1ff01d0129b94fe1d2b2f589bca651b00de6019"⟩,
   "Paragraph (1)(B) shall not apply to expenses which are reimbursable under title XVIII of the Social Security Act only as a secondary payor.",
   ⟨.inl ⟨"7702B", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "i"⟩]⟩, ⟨"7702B", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, .relative "paragraph" true false, "to expenses which are reimbursable under title XVIII of the Social Security Act only as a secondary payor", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e358 : Quoted :=
  ⟨⟨"US:7704/g/1", "5246909ca23efd4e6c47a699512694e0943c834bd83c6cb9cc70d0980a7dde90"⟩,
   ⟨"US:7704/a", "601fc51bb09c0123cb81b126c0dccf7d0edce4f76856c0d880829b4f7580890f"⟩,
   "Subsection (a) shall not apply to an electing 1987 partnership.",
   ⟨.inl ⟨"7704", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, ⟨"7704", [⟨"subsection", "a"⟩]⟩, .relative "subsection" true false, "to an electing 1987 partnership", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e359 : Quoted :=
  ⟨⟨"US:7805/b/2", "cf35545e146d5f5458fcade795aefbef27fbc75162ef5c63dee9a1deddadb1f4"⟩,
   ⟨"US:7805/b/1", "06e151c0a1028767266fb188627080038e496fe2e9b95ec6f60d9bf438ef93b1"⟩,
   "Paragraph (1) shall not apply to regulations filed or issued within 18 months of the date of the enactment of the statutory provision to which the regulation relates.",
   ⟨.inl ⟨"7805", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"7805", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to regulations filed or issued within 18 months of the date of the enactment of the statutory provision to which the regulation relates", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e360 : Quoted :=
  ⟨⟨"US:7871/c/3/A/iii", "91ea836292c60fda4377e58acc59645bfe36b986926e7dfe0ed5523dd31f8f87"⟩,
   ⟨"US:146", "3205935c3869c309f0703de5e607d1a720cc29a5a35e7f5520b315e7ddfdda2d"⟩,
   "section 146 shall not apply.",
   ⟨.inl ⟨"7871", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"146", []⟩, .named false "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e361 : Quoted :=
  ⟨⟨"US:7871/c/3/D/ii/II", "38d76c9274c4cf3836511cb55c15b4cfc3007b3b32217ab4bcf153361e656dd1"⟩,
   ⟨"US:7871/c/3/D/ii/I", "47fdda391f56485460627552e82b9e6df38e8152be60f18a2dc0650cf7fb08bf"⟩,
   "Subclause (I) shall not apply if the requirements of this subparagraph would be met if the aggregate face amount of all tax-exempt private activity bonds issued to provide financing for the establishment and outstanding at the close of the 90th day after the close of the calendar year were substituted in clause (i) for such bonds outstanding at the close of such calendar year.",
   ⟨.inl ⟨"7871", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "II"⟩]⟩, ⟨"7871", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩, ⟨"subclause", "I"⟩]⟩, .relative "subclause" true false, "if the requirements of this subparagraph would be met if the aggregate face amount of all tax-exempt private activity bonds issued to provide financing for the establishment and outstanding at the close of the 90th day after the close of the calendar year were substituted in clause (i) for such bonds outstanding at the close of such calendar year", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e362 : Quoted :=
  ⟨⟨"US:7871/f/2/C", "3240f341ec9b8cb7578d22fdf96d1debd317e0f74a027bd1135b8372d34192fd"⟩,
   ⟨"US:146", "3205935c3869c309f0703de5e607d1a720cc29a5a35e7f5520b315e7ddfdda2d"⟩,
   "section 146 shall not apply.",
   ⟨.inl ⟨"7871", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, ⟨"146", []⟩, .named false "", "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e363 : Quoted :=
  ⟨⟨"US:7872/c/2/B", "97bcd27c37ae177642c889dc95dedc9adfed2278f76ab4f71bc34a6b36bff8bd"⟩,
   ⟨"US:7872/c/2/A", "334db6a95f12bbbb7a18548f374a377aec48e4c30ed2809311ea5bdf222fca05"⟩,
   "Subparagraph (A) shall not apply to any gift loan directly attributable to the purchase or carrying of income-producing assets.",
   ⟨.inl ⟨"7872", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"7872", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any gift loan directly attributable to the purchase or carrying of income-producing assets", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e364 : Quoted :=
  ⟨⟨"US:7872/c/3/B", "f4d950152b3c58dae640891bc2ac412ae59c9d0460bc13bf5f2ef8023bc338b9"⟩,
   ⟨"US:7872/c/3/A", "62a1d2e891c7315ebaa78245b1b22ae8e065ccce3cba181cc151c7dcdc093cdb"⟩,
   "Subparagraph (A) shall not apply to any loan the interest arrangements of which have as 1 of their principal purposes the avoidance of any Federal tax.",
   ⟨.inl ⟨"7872", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"7872", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any loan the interest arrangements of which have as 1 of their principal purposes the avoidance of any Federal tax", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e365 : Quoted :=
  ⟨⟨"US:7872/d/1/B", "cddc5edd0e0c320f631c32630702bd90efdc340706cd2a644dfac186d8fd4308"⟩,
   ⟨"US:7872/d/1/A", "5632f8045048980f2276845522af36e87306c9249d3804544883bc4a5acc37f5"⟩,
   "Subparagraph (A) shall not apply to any loan the interest arrangements of which have as 1 of their principal purposes the avoidance of any Federal tax.",
   ⟨.inl ⟨"7872", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"7872", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any loan the interest arrangements of which have as 1 of their principal purposes the avoidance of any Federal tax", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e366 : Quoted :=
  ⟨⟨"US:7872/g/6", "d8be4484e011c7404835baa4e406d4126d1073ef9f17d514a465599c5542ff83"⟩,
   ⟨"US:7872/g/1", "d98578b360651e513a4120b5b879be88d1676120d6f172ea640f72004297d038"⟩,
   "Paragraph (1) shall not apply for any calendar year to which subsection (h) applies.",
   ⟨.inl ⟨"7872", [⟨"subsection", "g"⟩, ⟨"paragraph", "6"⟩]⟩, ⟨"7872", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "for any calendar year to which subsection (h) applies", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e367 : Quoted :=
  ⟨⟨"US:9502/e/2", "40ad40f6298244786bb8fbe039d8231e24867b62bc6651f61c8e25f39b082ce7"⟩,
   ⟨"US:9502/e/1", "7b4ad9cc13008eb6305cf86830ae26161dae9df5ad8176e01782e2c479319682"⟩,
   "Paragraph (1) shall not apply to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before October 1, 2028 , in accordance with the provisions of this section.",
   ⟨.inl ⟨"9502", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"9502", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before October 1, 2028 , in accordance with the provisions of this section", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e368 : Quoted :=
  ⟨⟨"US:9503/b/6/B", "f15d31ec36eda3fa312aeb703be53776f85ea3920bc35b1d7541fc2a7f5afbd5"⟩,
   ⟨"US:9503/b/6/A", "5aa27cf0a6b069b1755395668cd34923d7df243b6d935a1dbe819cefbae1d234"⟩,
   "Subparagraph (A) shall not apply to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before December 12, 2026 , in accordance with the provisions of this section.",
   ⟨.inl ⟨"9503", [⟨"subsection", "b"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "B"⟩]⟩, ⟨"9503", [⟨"subsection", "b"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "subparagraph" true false, "to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before December 12, 2026 , in accordance with the provisions of this section", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e369 : Quoted :=
  ⟨⟨"US:9504/d/2", "4480c435e8a4be503d87602a981fa1b8578b2886e3c7d233ca7d662f096f1471"⟩,
   ⟨"US:9504/d/1", "dcfbb1c27f038d4cd748d1d57293976fc24fb5dccd431bb8fa5c4f11bd605bd5"⟩,
   "Paragraph (1) shall not apply to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before December 12, 2026 , in accordance with the provisions of this section.",
   ⟨.inl ⟨"9504", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"9504", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before December 12, 2026 , in accordance with the provisions of this section", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e370 : Quoted :=
  ⟨⟨"US:9508/e/2", "80b670061ebea1c726db054c3b9849b34e277ef9250fbc1d42feffbc7a9c73d1"⟩,
   ⟨"US:9508/e/1", "6da730a125808350d33a90e37410b2a48bdac174b63cc8421911c01638e0355a"⟩,
   "Paragraph (1) shall not apply to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before December 12, 2026 , in accordance with the provisions of this section.",
   ⟨.inl ⟨"9508", [⟨"subsection", "e"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"9508", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .relative "paragraph" true false, "to any expenditure to liquidate any contract entered into (or for any amount otherwise obligated) before December 12, 2026 , in accordance with the provisions of this section", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e371 : Quoted :=
  ⟨⟨"US:9704/i/1/D/iii", "e384675a344d30c84412adb033e793ff27390ef7604c62d2231f4e045ed442fd"⟩,
   ⟨"US:9704/i/1/D/ii", "7e9ce0e3da2c0e9a95c0b373a588fcbc17ffaeaad51eb27fd48635ae4dae7bcf"⟩,
   "Clause (ii) shall not apply to the extent the amounts paid exceed the contributions.",
   ⟨.inl ⟨"9704", [⟨"subsection", "i"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "iii"⟩]⟩, ⟨"9704", [⟨"subsection", "i"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "D"⟩, ⟨"clause", "ii"⟩]⟩, .relative "clause" true false, "to the extent the amounts paid exceed the contributions", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e372 : Quoted :=
  ⟨⟨"US:9811/a/2", "fde54caffd23d7e08ec6d1f1953cf68903a83aafc1ce27a2f20c813d01322531"⟩,
   ⟨"US:9811/a/1/A", "e38a121796724f037e45066cbf093b68e197580b718b0532581e9c5cdbbc0ec2"⟩,
   "Paragraph (1)(A) shall not apply in connection with any group health plan in any case in which the decision to discharge the mother or her newborn child prior to the expiration of the minimum length of stay otherwise required under paragraph (1)(A) is made by an attending provider in consultation with the mother.",
   ⟨.inl ⟨"9811", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, ⟨"9811", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .relative "paragraph" true false, "in connection with any group health plan in any case in which the decision to discharge the mother or her newborn child prior to the expiration of the minimum length of stay otherwise required under paragraph (1)(A) is made by an attending provider in consultation with the mother", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e373 : Quoted :=
  ⟨⟨"CA:17052.12@RTC17052.12.20252313/5", "5fcd0421dc596bdba19068b9aba70edc9451ef0e211927b5372a7851dcf967f4"⟩,
   ⟨"US:41/a/2", "6e7876416eccd1647cb5e8f40fa5a9107216b39d029c2b899035213011b5158c"⟩,
   "(c) Section 41(a)(2) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17052.12@RTC17052.12.20252313/5", ⟨"41", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(c) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e374 : Quoted :=
  ⟨⟨"CA:17052.12@RTC17052.12.20252313/20", "258c4e3df0b8b22042db9f1e99bb010dd6c258ee18c8cd22255ef4e7d90d5b28"⟩,
   ⟨"US:41/h", "28e3a93a3a9496e7cb81008d8a4c0ab361fa348a7e4b6aa505054894fd9193b2"⟩,
   "(i) Section 41(h) of the Internal Revenue Code, relating to treatment of credit for qualified small businesses, shall not apply.",
   ⟨.inr "17052.12@RTC17052.12.20252313/20", ⟨"41", [⟨"subsection", "h"⟩]⟩, .california "(i) " "treatment of credit for qualified small businesses" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e375 : Quoted :=
  ⟨⟨"CA:17052.12@RTC17052.12.20252313/24", "99d537c32cfb7292834e94f2dffa2cf5a50a9d9698c4a8a14fa974d4c75e516c"⟩,
   ⟨"US:41/a/3", "3d7e62a9b789356a0387384f52963db398fd4060346c86c09e3c8853557091d5"⟩,
   "(k) Section 41(a)(3) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17052.12@RTC17052.12.20252313/24", ⟨"41", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(k) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e376 : Quoted :=
  ⟨⟨"CA:17052.12@RTC17052.12.20252313/25", "a941cb092322126a1456cda74e4ba92560ad199429f94ab7c8b3af6bb918f3b2"⟩,
   ⟨"US:41/b/3/D", "81a8ad57e49e1c1ce75b2c2ae567bebe6e1e10966d89db453e74dcd413fa9dd6"⟩,
   "(l) Section 41(b)(3)(D) of the Internal Revenue Code, relating to amounts paid to eligible small businesses, universities, and federal laboratories, shall not apply.",
   ⟨.inr "17052.12@RTC17052.12.20252313/25", ⟨"41", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(l) " "amounts paid to eligible small businesses, universities, and federal laboratories" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e377 : Quoted :=
  ⟨⟨"CA:17052@RTC17052.20262362/8", "1b6ccdbe26a1d2cb41856e296d3d94ebd5986f321607f12b23d72c6810470931"⟩,
   ⟨"US:32/b/2/B", "dfe518fbb606315c5ddd1246f97b94dc721029836b245474774a9e7c3264a759"⟩,
   "(B) Section 32(b)(2)(B) of the Internal Revenue Code, relating to joint returns, shall not apply.",
   ⟨.inr "17052@RTC17052.20262362/8", ⟨"32", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "B"⟩]⟩, .california "(B) " "joint returns" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e378 : Quoted :=
  ⟨⟨"CA:17052@RTC17052.20262362/13", "3987f807fc4a0d108be08037087d4e760131d361c101d30a104c6bc424026814"⟩,
   ⟨"US:32/c/2/A/ii", "789327714803fc85c410cc8a676131111ac29acdcf5433fb7d3707b07a3b0dc7"⟩,
   "(B) Section 32(c)(2)(A)(ii) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17052@RTC17052.20262362/13", ⟨"32", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .california "(B) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e379 : Quoted :=
  ⟨⟨"CA:17052.6@RTC17052.6.20252312/14", "9847b3a70acfb0c7e5f7103cd5e566709c0b5017493dab69ab38de3efb67fe25"⟩,
   ⟨"US:21/g", "16d356f2c6326cbe20fbb263a76584fa337fe75945fe093267eedfac8c4bee37"⟩,
   "(f) Section 21(g) of the Internal Revenue Code, relating to special rules for 2021, as added by Section 9631(a) of the American Rescue Plan Act of 2021 (Public Law 117-2), shall not apply.",
   ⟨.inr "17052.6@RTC17052.6.20252312/14", ⟨"21", [⟨"subsection", "g"⟩]⟩, .california "(f) " "special rules for 2021, as added by Section 9631(a) of the American Rescue Plan Act of 2021 (Public Law 117-2)" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e380 : Quoted :=
  ⟨⟨"CA:17053.91@RTC17053.91.20265151/9", "b1b07a739e888467ba99b22c800ed02aec4c59fa245e4cc5bf03be2a223510e2"⟩,
   ⟨"US:47/c/1/B/ii", "df847de4536676742ef70af75b9c61f0872a0531cc0417a4636c56a2e6963985"⟩,
   "(B) Section 47(c)(1)(B)(ii) of the Internal Revenue Code, relating to special rule for phased rehabilitation, shall not apply.",
   ⟨.inr "17053.91@RTC17053.91.20265151/9", ⟨"47", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, .california "(B) " "special rule for phased rehabilitation" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e381 : Quoted :=
  ⟨⟨"CA:17062.3@RTC17062.3.20252319/0", "4f5724353b38ce2fcf48efa6262e0f9528f964d67f31bda81dd5c1bae22b89f5"⟩,
   ⟨"US:56A", "dd08bf77514b9991dc3980c6a97101cb7c53910a89db89be6ae9988deb2c3780"⟩,
   "Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply.",
   ⟨.inr "17062.3@RTC17062.3.20252319/0", ⟨"56A", []⟩, .california "" "adjusted financial statement income" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e382 : Quoted :=
  ⟨⟨"CA:17062.5@RTC17062.5.199832215/0", "042bade9c1091b1ec52d2b1a8772c619c0e85fbdabe78463941c56978d7f60d4"⟩,
   ⟨"US:55/b/3", "b5e14a0ae6d6991ee3c409a6cfdf8bfc63d69f6025428b2f603f06cf67da6eb3"⟩,
   "Section 55(b)(3) of the Internal Revenue Code, relating to maximum rate of tax on net capital gain of noncorporate taxpayers, shall not apply.",
   ⟨.inr "17062.5@RTC17062.5.199832215/0", ⟨"55", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, .california "" "maximum rate of tax on net capital gain of noncorporate taxpayers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e383 : Quoted :=
  ⟨⟨"CA:17063@RTC17063.202523110/5", "200ae5eac6eb2172668c3b2bcb385705055213722a98288920a5ef1840871ab1"⟩,
   ⟨"US:53/e", "4d7cf78ecaa9bd78a3c7fdab4bc25a72586e86ef69485ce11634c8fc7f064eea"⟩,
   "(d) Section 53(e) of the Internal Revenue Code, relating to the application to applicable corporations, does not apply.",
   ⟨.inr "17063@RTC17063.202523110/5", ⟨"53", [⟨"subsection", "e"⟩]⟩, .california "(d) " "the application to applicable corporations" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e384 : Quoted :=
  ⟨⟨"CA:17072@RTC17072.2010149/1", "32d2475f753c1ecf2f79b7ae32422d936a695b95a0b0d658062a6fb3e3a004cd"⟩,
   ⟨"US:62/a/2/D", "dc8b7243a431e3ed45980e44d7b0d21c6979d72d34f47860e887b129f2b0269c"⟩,
   "(b) Section 62(a)(2)(D) of the Internal Revenue Code, relating to certain expenses of elementary and secondary school teachers, shall not apply.",
   ⟨.inr "17072@RTC17072.2010149/1", ⟨"62", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(b) " "certain expenses of elementary and secondary school teachers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e385 : Quoted :=
  ⟨⟨"CA:17072@RTC17072.2010149/2", "4282ade60ce492f6b169139b7a38e6fc91070dba1fa5d1e1438146229bc0ef3b"⟩,
   ⟨"US:62/a/21", "fbaabf7cc72083e48b559003a0c5850f044b132495b9b675287a5c8feeadb9db"⟩,
   "(c) Section 62(a)(21) of the Internal Revenue Code, relating to attorneys fees relating to awards to whistleblowers, shall not apply.",
   ⟨.inr "17072@RTC17072.2010149/2", ⟨"62", [⟨"subsection", "a"⟩, ⟨"paragraph", "21"⟩]⟩, .california "(c) " "attorneys fees relating to awards to whistleblowers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e386 : Quoted :=
  ⟨⟨"CA:17076@RTC17076.202523111/2", "60dfd537e2579ea74e2e8e32c9228c6dd388e27f7903d31529570fa481aeb304"⟩,
   ⟨"US:67/g", "7b1204d1e63bcc30a0c447e0793634416d0ed05fbc838b2335e0701b440a28b5"⟩,
   "(c) Section 67(g) of the Internal Revenue Code, relating to suspension for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17076@RTC17076.202523111/2", ⟨"67", [⟨"subsection", "g"⟩]⟩, .california "(c) " "suspension for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e387 : Quoted :=
  ⟨⟨"CA:17078@RTC17078.199387713/1", "a0e8c6a05d29d08af0b2e556b3972d12747b5965032c1f9797ef7a098ddffb93"⟩,
   ⟨"US:988/a/3", "2e93e1dbea4b55ae1468405e6d0255c42986d1a987277a4febd3e9231dc2bc02"⟩,
   "(b) Section 988(a)(3) of the Internal Revenue Code, relating to source, shall not apply.",
   ⟨.inr "17078@RTC17078.199387713/1", ⟨"988", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(b) " "source" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e388 : Quoted :=
  ⟨⟨"CA:17083@RTC17083.199998714/0", "4b6c4c8748688cdb646619e096da18d3d66303c0f5f9d8f364ad72e9d10587ef"⟩,
   ⟨"US:85", "91bb166f12660b8bf344e734bd7c4f72ff6c10909a77304c3cf8aac1ce566132"⟩,
   "Section 85 of the Internal Revenue Code, relating to unemployment compensation, shall not apply.",
   ⟨.inr "17083@RTC17083.199998714/0", ⟨"85", []⟩, .california "" "unemployment compensation" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e389 : Quoted :=
  ⟨⟨"CA:17087@RTC17087.199998718/0", "585602bd98db940aad1d7312391481cb86db6eb3f1865bb77ac2a35b06823d96"⟩,
   ⟨"US:86", "f7f882eae6f684f486ede26d9fcb8e82616df1938a3ff99f6c0da5c152c7403b"⟩,
   "(a) Section 86 of the Internal Revenue Code, relating to Social Security and Tier 1 Railroad Retirement Benefits, shall not apply.",
   ⟨.inr "17087@RTC17087.199998718/0", ⟨"86", []⟩, .california "(a) " "Social Security and Tier 1 Railroad Retirement Benefits" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e390 : Quoted :=
  ⟨⟨"CA:17087@RTC17087.199998718/1", "069959432908d8512d1050e48063d38f3e8cb715bf8ea72816a8bec59eb4200c"⟩,
   ⟨"US:72/r", "999be4e3022cea3f2c5af2234e1105a0bbeab0d10ba353d52aa09a96fb7bd677"⟩,
   "(b) Section 72(r) of the Internal Revenue Code, relating to Tier 2 Railroad Retirement Benefits, shall not apply.",
   ⟨.inr "17087@RTC17087.199998718/1", ⟨"72", [⟨"subsection", "r"⟩]⟩, .california "(b) " "Tier 2 Railroad Retirement Benefits" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e391 : Quoted :=
  ⟨⟨"CA:17087@RTC17087.199998718/2", "1e506b92d2cdf5a11173fa3eda0084b7eb8ef5355ee8fab50c8d2171b76b1558"⟩,
   ⟨"US:105/h", "85ad416969d92e46376eddc324813db6ef9ccfcfa0e489ebcd93e46359341169"⟩,
   "(c) Section 105(h) of the Internal Revenue Code, relating to sick pay under the Railroad Unemployment Insurance Act, shall not apply.",
   ⟨.inr "17087@RTC17087.199998718/2", ⟨"105", [⟨"subsection", "h"⟩]⟩, .california "(c) " "sick pay under the Railroad Unemployment Insurance Act" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e392 : Quoted :=
  ⟨⟨"CA:17087.5@RTC17087.5.202523113/1", "8ab1cf8d2dc11c3ade8e9ce66a71ce068ad25e9656290ce17129a539126570c2"⟩,
   ⟨"US:1371/f", "d9de1e29f0e4db1adaa8493dc56170b952382bfa52cfc1b327cee86a5f7fce67"⟩,
   "(b) Section 1371(f) of the Internal Revenue Code, relating to cash distributions following post-termination transition period, shall not apply.",
   ⟨.inr "17087.5@RTC17087.5.202523113/1", ⟨"1371", [⟨"subsection", "f"⟩]⟩, .california "(b) " "cash distributions following post-termination transition period" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e393 : Quoted :=
  ⟨⟨"CA:17088@RTC17088.20153595/2", "5029da86b99570b44694464dc0e2d7a5e501695e3e5733cb7389b498da15ee98"⟩,
   ⟨"US:852/b/3/D", "c21c5cb5e5b658b8ba1ccb5f2ee1b35174c5fd25ed3aebc1e7548663d296a144"⟩,
   "(c) (1) Section 852(b)(3)(D) of the Internal Revenue Code, relating to treatment by shareholders of undistributed capital gains, shall not apply.",
   ⟨.inr "17088@RTC17088.20153595/2", ⟨"852", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(c) (1) " "treatment by shareholders of undistributed capital gains" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e394 : Quoted :=
  ⟨⟨"CA:17131.4@RTC17131.4.202523116/0", "b0914de006b4e2d95de859211075ac08a0275540478719a60b4b14f0976ffbcb"⟩,
   ⟨"US:106/d", "4096212bb1eb13bf0704bc747bd8096ea170bb1ea13df14151d5bc03b904a06b"⟩,
   "(a) Section 106(d) of the Internal Revenue Code, relating to contributions to health savings accounts, shall not apply.",
   ⟨.inr "17131.4@RTC17131.4.202523116/0", ⟨"106", [⟨"subsection", "d"⟩]⟩, .california "(a) " "contributions to health savings accounts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e395 : Quoted :=
  ⟨⟨"CA:17131.4@RTC17131.4.202523116/1", "d323b4b6238503a6da026cd27348190794a03b754c4e9dbe62653b75839f0f21"⟩,
   ⟨"US:106/g", "b8d42b2a02e5f98b8a040f9c1d0fd979aca2098d9a4e9207c2b9cfd08fedc329"⟩,
   "(b) Section 106(g) of the Internal Revenue Code, relating to qualified small employer health reimbursement arrangement, shall not apply.",
   ⟨.inr "17131.4@RTC17131.4.202523116/1", ⟨"106", [⟨"subsection", "g"⟩]⟩, .california "(b) " "qualified small employer health reimbursement arrangement" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e396 : Quoted :=
  ⟨⟨"CA:17131.5@RTC17131.5.20056917.6/0", "f3de2d3ef9bc707e1897e316e49da7687b9499ae9cf50d53df51bd68617ac275"⟩,
   ⟨"US:125/d/2/D", "c88422cbc7e25b6930eee0d16732258f4937452cfd3b535f66fb35ac3bc9b6e1"⟩,
   "Section 125(d)(2)(D) of the Internal Revenue Code, relating to the exception for health savings accounts, shall not apply.",
   ⟨.inr "17131.5@RTC17131.5.20056917.6/0", ⟨"125", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "" "the exception for health savings accounts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e397 : Quoted :=
  ⟨⟨"CA:17139.6@RTC17139.6.200569112/0", "ff6799fb5d97eca8d2d610550dcb93daf885988087aae30c97fe97cba3d04630"⟩,
   ⟨"US:139A", "7e8c72438d0db981c2e7b5dc853450584406b9686290d8335c64e69008c08850"⟩,
   "Section 139A of the Internal Revenue Code, relating to federal subsidies for prescription drug plans, shall not apply.",
   ⟨.inr "17139.6@RTC17139.6.200569112/0", ⟨"139A", []⟩, .california "" "federal subsidies for prescription drug plans" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e398 : Quoted :=
  ⟨⟨"CA:17140@RTC17140.202523119/29", "1e06791be58a43906832624cf18f8bf8d6ac0a512f9d8b058dd64362f1a9fa63"⟩,
   ⟨"US:529/c/3/E", "5a51e021919383a37111705bfdf0469eba591968c074747ce29f88990540fc09"⟩,
   "(h) (1) Section 529(c)(3)(E) of the Internal Revenue Code, relating to special rollovers to Roth IRAs from long-term qualified tuition programs, shall not apply.",
   ⟨.inr "17140@RTC17140.202523119/29", ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(h) (1) " "special rollovers to Roth IRAs from long-term qualified tuition programs" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e399 : Quoted :=
  ⟨⟨"CA:17140.3@RTC17140.3.202523120/15", "55999dd809dc3acdd8fdff72fbb87a21c4ce384752b09ebc3cdc9f20226ee8a0"⟩,
   ⟨"US:529/c/3/E", "5a51e021919383a37111705bfdf0469eba591968c074747ce29f88990540fc09"⟩,
   "(f) (1) Section 529(c)(3)(E) of the Internal Revenue Code, relating to special rollovers to Roth IRAs from long-term qualified tuition programs, shall not apply.",
   ⟨.inr "17140.3@RTC17140.3.202523120/15", ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(f) (1) " "special rollovers to Roth IRAs from long-term qualified tuition programs" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e400 : Quoted :=
  ⟨⟨"CA:17144@RTC17144.201535910/1", "605f31b12d8089ceef59700c88fd6aa93e231a4b88314ba16f1aa2e90a1d4fa9"⟩,
   ⟨"US:108/b/2/G", "ccf353c56fcca7ef3dd4f14d9fb39ac152f5b0624c3b1bb519ba7be0380df191"⟩,
   "(b) Section 108(b)(2)(G) of the Internal Revenue Code, relating to foreign tax credit carryovers, shall not apply.",
   ⟨.inr "17144@RTC17144.201535910/1", ⟨"108", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(b) " "foreign tax credit carryovers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e401 : Quoted :=
  ⟨⟨"CA:17144@RTC17144.201535910/6", "4684902e3fec6753f10663bea462fc3feea0c95703006f73dec36088d578a511"⟩,
   ⟨"US:108/i", "bd4284ed044991576e596ce6aa9298dd6c26afbe954ab63e1236d786fbc801b2"⟩,
   "(f) Section 108(i) of the Internal Revenue Code, relating to deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument, shall not apply.",
   ⟨.inr "17144@RTC17144.201535910/6", ⟨"108", [⟨"subsection", "i"⟩]⟩, .california "(f) " "deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e402 : Quoted :=
  ⟨⟨"CA:17149.2@RTC17149.2.202523123/0", "e8f9fc6121c067945158f8ed134e3f6998d1ed05f49351af5ab0e6c7a7ece094"⟩,
   ⟨"US:132/g/2", "31fbbd54e922b0b58b36f6b1a7d5d9d5fb2e67362ecd7647bd54ec44adb9f377"⟩,
   "Section 132(g)(2) of the Internal Revenue Code, relating to qualified moving expense reimbursement suspension for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17149.2@RTC17149.2.202523123/0", ⟨"132", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩]⟩, .california "" "qualified moving expense reimbursement suspension for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e403 : Quoted :=
  ⟨⟨"CA:17151@RTC17151.20001076/22", "e61c771a550166b1cd4f798969e8737691c8bd414d0ac8e82cff110b007fd577"⟩,
   ⟨"US:127", "5bf14ef15660f9bbf4f31fb857353dd7193331e6ef7efb8f488019ec70268f82"⟩,
   "(e) Section 127 of the Internal Revenue Code shall not apply.",
   ⟨.inr "17151@RTC17151.20001076/22", ⟨"127", []⟩, .california "(e) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e404 : Quoted :=
  ⟨⟨"CA:17152@RTC17152.20101415/9", "79377a48eb230014e23b0be480023d8b68ac5a71895029370805d52a9ac340df"⟩,
   ⟨"US:121/d/11", "bdec316b9aa49073fe33cea77da4214dafacf0341c3796a0472d428065214f98"⟩,
   "(f) Section 121(d)(11) of the Internal Revenue Code, relating to property acquired from a decedent, shall not apply.",
   ⟨.inr "17152@RTC17152.20101415/9", ⟨"121", [⟨"subsection", "d"⟩, ⟨"paragraph", "11"⟩]⟩, .california "(f) " "property acquired from a decedent" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e405 : Quoted :=
  ⟨⟨"CA:17201.1@RTC17201.1.202523127/1", "b8f2be5d9421c18540a23aefa09cd9bc7043c4e9b5b6edbef54c63b9929968ba"⟩,
   ⟨"US:217/k", "b19909f5b0baaf0f81a3eba141c5acaa76088adcba69118b9e59959c3f729224"⟩,
   "(b) Section 217(k) of the Internal Revenue Code, relating to the suspension of the moving expense deduction for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17201.1@RTC17201.1.202523127/1", ⟨"217", [⟨"subsection", "k"⟩]⟩, .california "(b) " "the suspension of the moving expense deduction for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e406 : Quoted :=
  ⟨⟨"CA:17201.4@RTC17201.4.200569119/0", "10cdf58777d82400cc81206fcdbced32511233c0c428535eab5bd2f0dce7b03c"⟩,
   ⟨"US:179B", "64cf48997c616d16e14ec46aac26d3165aa334b54639c2d0365fa7c373eb2a14"⟩,
   "Section 179B of the Internal Revenue Code, relating to deductions for capital costs incurred in complying with Environmental Protection Agency sulfur regulations, shall not apply.",
   ⟨.inr "17201.4@RTC17201.4.200569119/0", ⟨"179B", []⟩, .california "" "deductions for capital costs incurred in complying with Environmental Protection Agency sulfur regulations" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e407 : Quoted :=
  ⟨⟨"CA:17201.5@RTC17201.5.200569120/0", "f5b8b56bc5a39f7402ee0bacf52cbb646a2aad85c6de1a6e61911896abe9d10b"⟩,
   ⟨"US:181", "b6426e92eaba8980ed9209d905a17fc4c894fd1e880c30bf0419e670715c8a1b"⟩,
   "Section 181 of the Internal Revenue Code, relating to treatment of certain qualified film and television productions, shall not apply.",
   ⟨.inr "17201.5@RTC17201.5.200569120/0", ⟨"181", []⟩, .california "" "treatment of certain qualified film and television productions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e408 : Quoted :=
  ⟨⟨"CA:17201.6@RTC17201.6.202523129/0", "45ff541685376af9070204b169d8e85313fd545c001ffa4e3b162e9521ad3d3c"⟩,
   ⟨"US:199A", "18b105451e9f710751c29b2c89afb08f27452393fbb5d1971d47eb89e851ae87"⟩,
   "Section 199A of the Internal Revenue Code, relating to qualified business income, shall not apply.",
   ⟨.inr "17201.6@RTC17201.6.202523129/0", ⟨"199A", []⟩, .california "" "qualified business income" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e409 : Quoted :=
  ⟨⟨"CA:17204@RTC17204.202523130/0", "a7cb197b9a7863972529b8549fb1dd2d7eff4ba0ba25f6233db7c78fafedcc61"⟩,
   ⟨"US:165/h/3", "8e48024b2f4b908c7aaec97d4e632bb3ff125f2d6442d9a0e5fccbfd174d9e58"⟩,
   "(a) Section 165(h)(3) of the Internal Revenue Code, relating to special rules for losses in federally declared disasters, shall not apply.",
   ⟨.inr "17204@RTC17204.202523130/0", ⟨"165", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(a) " "special rules for losses in federally declared disasters" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e410 : Quoted :=
  ⟨⟨"CA:17204@RTC17204.202523130/1", "e2a4e6dda32745d307d0b8d76c7820c5d1f79c793798fa5588c01173ab81aa61"⟩,
   ⟨"US:165/h/5", "e637c2e6f5de68951574bd1fac4e0939b455524e56803768100732a8c8e38a26"⟩,
   "(b) Section 165(h)(5) of the Internal Revenue Code, relating to limitation for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17204@RTC17204.202523130/1", ⟨"165", [⟨"subsection", "h"⟩, ⟨"paragraph", "5"⟩]⟩, .california "(b) " "limitation for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e411 : Quoted :=
  ⟨⟨"CA:17215.1@RTC17215.1.200569126.5/0", "c4f323b790d4c23626f907405bafcb2e66c52778c8e17d86b1803675ce304a57"⟩,
   ⟨"US:220/f/5", "8f3d2725e65744cf01c30381d4c67884290b9fd12c8ad065ac4912ea67e51d60"⟩,
   "Section 220(f)(5) of the Internal Revenue Code, relating to rollover contributions, shall not apply.",
   ⟨.inr "17215.1@RTC17215.1.200569126.5/0", ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩]⟩, .california "" "rollover contributions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e412 : Quoted :=
  ⟨⟨"CA:17215.4@RTC17215.4.200569126.6/0", "377c7fa64c09df8f8998140b21835758130db306e0fa8132c6aec4665da18cf1"⟩,
   ⟨"US:223", "ad0a8df5d0ebec8f23a5bc23f6f4ac86e1fe526006e305721ef11f00425741ac"⟩,
   "Section 223 of the Internal Revenue Code, relating to health savings accounts, shall not apply.",
   ⟨.inr "17215.4@RTC17215.4.200569126.6/0", ⟨"223", []⟩, .california "" "health savings accounts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e413 : Quoted :=
  ⟨⟨"CA:17220@RTC17220.202523133/0", "d7a9a835bd5ba4324c6f5f6d1b6b4a6345b3e65f689b448e71e467fedd85316f"⟩,
   ⟨"US:164/a/3", "56afab30b6ff26702885b4d1b2d18474f57e2bd159def3c4706cbb5199fc530f"⟩,
   "(a) Section 164(a)(3) of the Internal Revenue Code, relating to the deductibility of state, local, and foreign income, war profits, and excess profits taxes, shall not apply.",
   ⟨.inr "17220@RTC17220.202523133/0", ⟨"164", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(a) " "the deductibility of state, local, and foreign income, war profits, and excess profits taxes" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e414 : Quoted :=
  ⟨⟨"CA:17220@RTC17220.202523133/1", "ee5284aca2b110e14f6c1ebaee5be0a4df0f98052bfb3a03e7aaceb50c2c60fd"⟩,
   ⟨"US:164/b/5", "b0c2f4e8d35541fd49f5e34a5b4357e19af95077b453fa2b09e52bd06f16a6ab"⟩,
   "(b) Section 164(b)(5) of the Internal Revenue Code, relating to general sales taxes, shall not apply.",
   ⟨.inr "17220@RTC17220.202523133/1", ⟨"164", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩]⟩, .california "(b) " "general sales taxes" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e415 : Quoted :=
  ⟨⟨"CA:17220@RTC17220.202523133/2", "66b5c35ce7769b4e8ff6e71191d9e0e21eebc0ea3666cb454de9bfe038504f6a"⟩,
   ⟨"US:164/b/6", "afa5aba292eb580ec5a2f550871a7a581085cebb2acb37e4a2f9611f6ca01e64"⟩,
   "(c) Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17220@RTC17220.202523133/2", ⟨"164", [⟨"subsection", "b"⟩, ⟨"paragraph", "6"⟩]⟩, .california "(c) " "the limitation on individual deductions for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e416 : Quoted :=
  ⟨⟨"CA:17225@RTC17225.202623610/0", "3d469804998e5230c1ae245f06365ccf637acee7f8f03ddaf20dcef043236093"⟩,
   ⟨"US:163/h/3/E", "e884cd462b0e2b839211f57e0d30416956b5601042c7c21468107516d01a1860"⟩,
   "(a) Section 163(h)(3)(E) of the Internal Revenue Code, relating to mortgage insurance premiums treated as interest, shall not apply.",
   ⟨.inr "17225@RTC17225.202623610/0", ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(a) " "mortgage insurance premiums treated as interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e417 : Quoted :=
  ⟨⟨"CA:17225@RTC17225.202623610/1", "258d3c8f3e44e212b3fcdf797d9f2ae8fa1f6cf314ae08369c3c9ac9b35ac395"⟩,
   ⟨"US:163/h/3/F", "c04edf8b76438ef4ae68c1399246af73e1de247ee11007c6153434017b237c9d"⟩,
   "(b) Section 163(h)(3)(F) of the Internal Revenue Code, relating to special rules for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17225@RTC17225.202623610/1", ⟨"163", [⟨"subsection", "h"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "F"⟩]⟩, .california "(b) " "special rules for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e418 : Quoted :=
  ⟨⟨"CA:17225@RTC17225.202623610/2", "09b61bf59634e9436068b096ba9fefaed25e14d020f1f138b02d922f5add6472"⟩,
   ⟨"US:163/j", "f38c4cac5f98ec76af29d34aee929a6ecc3de321518e7f43b4d04f482e1a123d"⟩,
   "(c) Section 163(j) of the Internal Revenue Code, relating to limitation on business interest, shall not apply.",
   ⟨.inr "17225@RTC17225.202623610/2", ⟨"163", [⟨"subsection", "j"⟩]⟩, .california "(c) " "limitation on business interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e419 : Quoted :=
  ⟨⟨"CA:17250.1@RTC17250.1.202523137/0", "ff25c43f20cfb8214368f47d122786434cffa75a6850e2f2d29ac89732373994"⟩,
   ⟨"US:170/b/1/A/ix", "8b9a8fe69ddd26cb0b7656790dbf3afb86c42a0f38b6b01bc1c9f8897fdaa4f6"⟩,
   "(a) Section 170(b)(1)(A)(ix) of the Internal Revenue Code, relating to percentage limitations, shall not apply.",
   ⟨.inr "17250.1@RTC17250.1.202523137/0", ⟨"170", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ix"⟩]⟩, .california "(a) " "percentage limitations" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e420 : Quoted :=
  ⟨⟨"CA:17250.1@RTC17250.1.202523137/1", "2b3383a2350a96509e2d158ef8cb9f8ae07054de504a3635d2a26f9b0ffb14ec"⟩,
   ⟨"US:170/b/1/G", "58c9f48997f66c0f0bde8231dc4da065bfa07c15a656e33ae5c8d85a40466287"⟩,
   "(b) Section 170(b)(1)(G) of the Internal Revenue Code, relating to increased limitation for cash contributions, shall not apply.",
   ⟨.inr "17250.1@RTC17250.1.202523137/1", ⟨"170", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(b) " "increased limitation for cash contributions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e421 : Quoted :=
  ⟨⟨"CA:17250.2@RTC17250.2.202523138/0", "fa7b85bdda0c3b2793ecaa3a06500f99fbaac4c0c9deee9c78ca7bc40814551e"⟩,
   ⟨"US:170/p", "3986f2cf00318dc4e173f758751a6e9a62a40394c72c4b779be164289a2d0ddd"⟩,
   "Section 170(p) of the Internal Revenue Code, relating to special rule for taxpayers who do not elect to itemize deductions, shall not apply.",
   ⟨.inr "17250.2@RTC17250.2.202523138/0", ⟨"170", [⟨"subsection", "p"⟩]⟩, .california "" "special rule for taxpayers who do not elect to itemize deductions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e422 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/2", "1144b0fb874fd2d2684bfa6a265f56de19ea15dbdc40fbc5f29d1d60a1171ed2"⟩,
   ⟨"US:168/b/3/G", "d0746d3b8e07f6dcfcbddd21feb9d082d63a994047ccfc69297ce5bd04e595b0"⟩,
   "(2) Section 168(b)(3)(G) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/2", ⟨"168", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(2) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e423 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/6", "2c411bb78b25886dae4603a02be6e07675ce793ea396cd935db42da1339f16fc"⟩,
   ⟨"US:168/e/3/B/vii", "6acadd1f5cbe31e0d2a5d7c252c704fd3d036a8518862e17e4097d40b68cd414"⟩,
   "(4) Section 168(e)(3)(B)(vii) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/6", ⟨"168", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "vii"⟩]⟩, .california "(4) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e424 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/8", "dd80becd6d5fcab39b048a0d687513e17deda9fcb56340cab76b047ef7910254"⟩,
   ⟨"US:168/e/3/E/vii", "088892394fbaa7aaab47e32bbeeac1fac6101f2fd5f88820e13eb1531ebfc342"⟩,
   "(6) Section 168(e)(3)(E)(vii) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/8", ⟨"168", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩, ⟨"clause", "vii"⟩]⟩, .california "(6) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e425 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/9", "84c5832d6d1aa7cb3e66ae1ad105ba528a9717c538f14d6ac96932b3c79df181"⟩,
   ⟨"US:168/e/6", "785d9d22bff3583f6cbb90d37144eb8939a43a926ae7eb6faaf3f07699e263ce"⟩,
   "(7) Section 168(e)(6) of the Internal Revenue Code, relating to qualified improvement property, shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/9", ⟨"168", [⟨"subsection", "e"⟩, ⟨"paragraph", "6"⟩]⟩, .california "(7) " "qualified improvement property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e426 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/11", "bf18a1dd9fca1bd6d03ecb8b6a38413480f9be1c5d2ae67e7f1c8a418fc86f65"⟩,
   ⟨"US:168/g/1/F", "9858f0bd69d078cd521d3c1f22a664a3a4333d39f4a4253d2e7a215d57c1c6ef"⟩,
   "(A) Section 168(g)(1)(F) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/11", ⟨"168", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "F"⟩]⟩, .california "(A) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e427 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/12", "979b1697a7e2f608b8207bc77e348a9ce9a971d0f6c7edc4d645c300d43b7c7d"⟩,
   ⟨"US:168/g/1/G", "1ae7e710706dcd657aa2094470a7efc9adca1e9f9e953222ee77a10ecba7683e"⟩,
   "(B) Section 168(g)(1)(G) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/12", ⟨"168", [⟨"subsection", "g"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(B) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e428 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/14", "5217e16bf049191181d98ddab12cca0c26ff66f57263ea4b71b31336f4e49518"⟩,
   ⟨"US:168/g/8", "8c95d14cfeacc100176a445a326653458019f0516eab544198937587883aaeb8"⟩,
   "(D) Section 168(g)(8) of the Internal Revenue Code, relating to electing real property trade or business, shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/14", ⟨"168", [⟨"subsection", "g"⟩, ⟨"paragraph", "8"⟩]⟩, .california "(D) " "electing real property trade or business" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e429 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/16", "646f4a94542e1b36f131767cc31c2a9f830691646d081e266a60353c2c2f1509"⟩,
   ⟨"US:168/j", "00ddeb9b4c6bb839748f360f10c9f1dc5390cbacbc44eef982141cfa9eda35c9"⟩,
   "(10) Section 168(j) of the Internal Revenue Code, relating to property on Indian reservations, shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/16", ⟨"168", [⟨"subsection", "j"⟩]⟩, .california "(10) " "property on Indian reservations" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e430 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/17", "286eb9d8cafb5f21360ccb4ba5a45b8ef1164d45bbd79d7f09067f07c6beca56"⟩,
   ⟨"US:168/k", "3367cff8f90da2a80aae70b34bdcca3d84b01eedf412786bb95dc5f2c039f412"⟩,
   "(11) Section 168(k) of the Internal Revenue Code, relating to special allowance for certain property, shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/17", ⟨"168", [⟨"subsection", "k"⟩]⟩, .california "(11) " "special allowance for certain property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e431 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/18", "a46cc6743219f97a35208db3247676cf1fd03fac39e809fd7b2fc6065987e39e"⟩,
   ⟨"US:168/l", "f7f751eea6744f664dd59609fd0dc1991d6ab8960e3cb7bc93856aefdc3817a4"⟩,
   "(12) Section 168(l) of the Internal Revenue Code, relating to qualified second-generation biofuel plant property, shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/18", ⟨"168", [⟨"subsection", "l"⟩]⟩, .california "(12) " "qualified second-generation biofuel plant property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e432 : Quoted :=
  ⟨⟨"CA:17250@RTC17250.202623612/19", "00bc45eab8c631947aab7e10640bdea677caf5b04f25ae15a7aecdd0fcddd996"⟩,
   ⟨"US:168/m", "3265f47dc535af16f344cc726c1cd49920f472622532eabbefa396c4bf523d15"⟩,
   "(13) Section 168(m) of the Internal Revenue Code, relating to special allowance for certain reuse and recycling property, shall not apply.",
   ⟨.inr "17250@RTC17250.202623612/19", ⟨"168", [⟨"subsection", "m"⟩]⟩, .california "(13) " "special allowance for certain reuse and recycling property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e433 : Quoted :=
  ⟨⟨"CA:17250.5@RTC17250.5.20101420/3", "e6b1dfff13b33fc065d254ca40c2827365fe0b44da54674a702948a3f390a39c"⟩,
   ⟨"US:167/g/5/E", "3245ef2b0eb59aea275d680d14c95023b2a8f7fe8dacc13dc0e550a34939198c"⟩,
   "(3) Section 167(g)(5)(E) of the Internal Revenue Code, relating to treatment of distribution costs, shall not apply.",
   ⟨.inr "17250.5@RTC17250.5.20101420/3", ⟨"167", [⟨"subsection", "g"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(3) " "treatment of distribution costs" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e434 : Quoted :=
  ⟨⟨"CA:17250.5@RTC17250.5.20101420/4", "bbf64d39876600c59815d679872f68e74e21f0051c54544c22dd0a1d247ba6fe"⟩,
   ⟨"US:167/g/7", "fcba7ac870e644f15fe5ebef86abde9f60eedd8b7dd514f5a5d13ee6c5a44b6b"⟩,
   "(4) Section 167(g)(7) of the Internal Revenue Code, relating to treatment of participations and residuals, shall not apply.",
   ⟨.inr "17250.5@RTC17250.5.20101420/4", ⟨"167", [⟨"subsection", "g"⟩, ⟨"paragraph", "7"⟩]⟩, .california "(4) " "treatment of participations and residuals" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e435 : Quoted :=
  ⟨⟨"CA:17250.5@RTC17250.5.20101420/5", "d086f9f99b8cbf3ac34eb5f5fd8e13dff7310d37a5a779a1a670f2e6eeec27c6"⟩,
   ⟨"US:167/h", "79c23713be528275f9d2e88e58e7e0ddbf8e44b41d2ffc2726ed350876d0ee03"⟩,
   "(b) Section 167(h) of the Internal Revenue Code, relating to amortization of geological and geophysical expenditures, shall not apply.",
   ⟨.inr "17250.5@RTC17250.5.20101420/5", ⟨"167", [⟨"subsection", "h"⟩]⟩, .california "(b) " "amortization of geological and geophysical expenditures" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e436 : Quoted :=
  ⟨⟨"CA:17255@RTC17255.202523139/3", "60b9b0935703f6908a3cf73f42293415c03e1b8f063094bdf3c2d8a92f75ecb4"⟩,
   ⟨"US:179/c/2", "123b9a64ba5fe1f52bc449ef128fda2128a4379e06e10fc939f73446b84a3a12"⟩,
   "(d) Section 179(c)(2) of the Internal Revenue Code, relating to elections, shall not apply.",
   ⟨.inr "17255@RTC17255.202523139/3", ⟨"179", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(d) " "elections" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e437 : Quoted :=
  ⟨⟨"CA:17255@RTC17255.202523139/4", "55201189a8c0b8ebe784e00d2daf1964ed95beb8a51ea29624a27edd3e6e4acd"⟩,
   ⟨"US:179/d/1/A/ii", "6744322211f39705fbb2895faea93285c56f93442406bca22c3f3d66a426e00f"⟩,
   "(e) Section 179(d)(1)(A)(ii) of the Internal Revenue Code does not apply.",
   ⟨.inr "17255@RTC17255.202523139/4", ⟨"179", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .california "(e) " "" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e438 : Quoted :=
  ⟨⟨"CA:17255@RTC17255.202523139/5", "5259894ce741c16ca29c69f5b85449f57ab897ec045f56beb8868af54cd7a95c"⟩,
   ⟨"US:179/e", "e44098d4fe47f202148ab8b05688f3f98fdf063c7783b12840a8e4ab16a93e2f"⟩,
   "(f) Section 179(e) of the Internal Revenue Code, relating to special rules for qualified disaster assistance property, shall not apply.",
   ⟨.inr "17255@RTC17255.202523139/5", ⟨"179", [⟨"subsection", "e"⟩]⟩, .california "(f) " "special rules for qualified disaster assistance property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e439 : Quoted :=
  ⟨⟨"CA:17257.2@RTC17257.2.20101423/0", "988781a734ac7bb46cd56d99489da20227b8bdf445bf311a4814cc8657fe0172"⟩,
   ⟨"US:179D", "59239876e09e7b4952ca7bca844e282ecee38c6680c2cea3d76cf3090f54a301"⟩,
   "Section 179D of the Internal Revenue Code, relating to energy efficient commercial buildings deduction, shall not apply.",
   ⟨.inr "17257.2@RTC17257.2.20101423/0", ⟨"179D", []⟩, .california "" "energy efficient commercial buildings deduction" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e440 : Quoted :=
  ⟨⟨"CA:17257@RTC17257.20101422/0", "8906cd01f472ec8620015e08a3e56dc61f28912ec3b4aca5d8f4e6918a66c1b9"⟩,
   ⟨"US:179C", "ddf026eb3f1889a4222d3e582f819d996075c36c8978a66a8e2bdbff3e707f5a"⟩,
   "Section 179C of the Internal Revenue Code, relating to election to expense certain refineries, shall not apply.",
   ⟨.inr "17257@RTC17257.20101422/0", ⟨"179C", []⟩, .california "" "election to expense certain refineries" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e441 : Quoted :=
  ⟨⟨"CA:17257.4@RTC17257.4.20101424/0", "2285f75b4393f3f442a44a2fcfab7d794f34e53637ba9d9fac8f8ff6b8f3cd62"⟩,
   ⟨"US:179E", "893081487d93960e1ef83e2e6559af7ec9d701c7fc39807760e4562a2309acef"⟩,
   "Section 179E of the Internal Revenue Code, relating to election to expense advanced mine safety equipment, shall not apply.",
   ⟨.inr "17257.4@RTC17257.4.20101424/0", ⟨"179E", []⟩, .california "" "election to expense advanced mine safety equipment" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e442 : Quoted :=
  ⟨⟨"CA:17271@RTC17271.202523141/1", "622e7f04e0187835e3d889ac773aaf7c936db01ef005a3782aa4d2c6750a4b96"⟩,
   ⟨"US:162/m/3/C", "8475c86a48da9785a2cbe5cea5cea5d5b70040927fa0da8ffef1a568c5d0e691"⟩,
   "(b) Section 162(m)(3)(C) of the Internal Revenue Code, relating to covered employee, shall not apply.",
   ⟨.inr "17271@RTC17271.202523141/1", ⟨"162", [⟨"subsection", "m"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "(b) " "covered employee" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e443 : Quoted :=
  ⟨⟨"CA:17275.2@RTC17275.2.20101425/0", "e7ad54a20361ed979fcad7aa62dd1665e89411c413abab3358580038d28406b4"⟩,
   ⟨"US:170/e/3/C", "ea914a6519c21c8da9d17843a228a3d4d8069271903e8ee1065fb5058ff51f0c"⟩,
   "Section 170(e)(3)(C) of the Internal Revenue Code, relating to special rule for contributions of food inventory, shall not apply.",
   ⟨.inr "17275.2@RTC17275.2.20101425/0", ⟨"170", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "" "special rule for contributions of food inventory" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e444 : Quoted :=
  ⟨⟨"CA:17275.5@RTC17275.5.20243421/1", "1699915d00004b04e24e9800864ceb55a05af209346601512d7f86a806bb30ce"⟩,
   ⟨"US:170/f/10/F", "78a5aca1ee79d444ee4ec109c16b5f4206f9fa3915c951f0778851d7e8911a1a"⟩,
   "(b) Section 170(f)(10)(F) of the Internal Revenue Code, relating to excise tax on premiums paid, shall not apply.",
   ⟨.inr "17275.5@RTC17275.5.20243421/1", ⟨"170", [⟨"subsection", "f"⟩, ⟨"paragraph", "10"⟩, ⟨"subparagraph", "F"⟩]⟩, .california "(b) " "excise tax on premiums paid" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e445 : Quoted :=
  ⟨⟨"CA:17275.5@RTC17275.5.20243421/3", "a1e7f18bb5bec6cbea3f9617a756e88470cd526fe9901f6c81e8ae01a1ad102a"⟩,
   ⟨"US:170/f/13", "7281bbf951a9b297d3331418a03b6a45fbda9ae7d0b4db6652896f2eb255e536"⟩,
   "(d) Section 170(f)(13) of the Internal Revenue Code, relating to contributions of certain interests in buildings located in registered historic districts, shall not apply.",
   ⟨.inr "17275.5@RTC17275.5.20243421/3", ⟨"170", [⟨"subsection", "f"⟩, ⟨"paragraph", "13"⟩]⟩, .california "(d) " "contributions of certain interests in buildings located in registered historic districts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e446 : Quoted :=
  ⟨⟨"CA:17275.5@RTC17275.5.20243421/4", "21a1e2ab52a050b3582935bb713b7b98a69f82210a17a75377baa89c82c0710c"⟩,
   ⟨"US:170/f/18", "ab7b94aff6d14829b2869af58f8fe0c4166f6dbfdcf907bdaa9e08be9ea3547b"⟩,
   "(e) Section 170(f)(18) of the Internal Revenue Code, relating to contributions to donor advised funds, shall not apply.",
   ⟨.inr "17275.5@RTC17275.5.20243421/4", ⟨"170", [⟨"subsection", "f"⟩, ⟨"paragraph", "18"⟩]⟩, .california "(e) " "contributions to donor advised funds" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e447 : Quoted :=
  ⟨⟨"CA:17275.6@RTC17275.6.20243422/1", "58c0270e5cb047547558f51099e6bc1f9456579bf937c91f6d732411843d05b3"⟩,
   ⟨"US:170/h/7/G", "413fa4365f49f0f815c9ac7bad63e63004bdf5be38bf09c9d62729cbe55fca8c"⟩,
   "(b) Section 170(h)(7)(G) of the Internal Revenue Code, relating to regulations, as added by Section 605(a)(1) of Public Law 117-328, shall not apply.",
   ⟨.inr "17275.6@RTC17275.6.20243422/1", ⟨"170", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(b) " "regulations, as added by Section 605(a)(1) of Public Law 117-328" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e448 : Quoted :=
  ⟨⟨"CA:17276@RTC17276.202623614/9", "e4dd046ec82b99bf0bcff8052c05a6df69ebe04bcc2e2f7d52aa4bec1a52e2a5"⟩,
   ⟨"US:172/b/2/C", "bee0f2e3b81dbdc44b908b4bf5eeed7527c0fcdabff07d76ee5c0598b4f11eec"⟩,
   "(2) Section 172(b)(2)(C) of the Internal Revenue Code shall not apply.",
   ⟨.inr "17276@RTC17276.202623614/9", ⟨"172", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "(2) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e449 : Quoted :=
  ⟨⟨"CA:17276@RTC17276.202623614/34", "4e3385b4928bef81bda56d6be732a8d6c1d6c547d21cac444a14efcf34b69df1"⟩,
   ⟨"US:172/b/1/A", "d47d1a2ed35655f37528e6ff449f6f3b447c0c3520425ecb17b560c46497f9cc"⟩,
   "(C) Section 172(b)(1)(A) of the Internal Revenue Code, relating to years to which loss may be carried, shall not apply.",
   ⟨.inr "17276@RTC17276.202623614/34", ⟨"172", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(C) " "years to which loss may be carried" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e450 : Quoted :=
  ⟨⟨"CA:17276@RTC17276.202623614/35", "25b0dc07a3b2470a807ad5606741620b88b71a4956424509371c365cf735485e"⟩,
   ⟨"US:172/b/1/D", "3ffb0e15b298851b0d41737a8bf61b6a726c553f3b84b8d5d00ef6349e97ff5c"⟩,
   "(D) Section 172(b)(1)(D) of the Internal Revenue Code, relating to special rule for losses arising in 2018, 2019, and 2020, shall not apply.",
   ⟨.inr "17276@RTC17276.202623614/35", ⟨"172", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(D) " "special rule for losses arising in 2018, 2019, and 2020" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e451 : Quoted :=
  ⟨⟨"CA:17279.4@RTC17279.4.200569133/5", "d60803c6cde5ebd692072b36cd759ac195d63e84c3055be4c88cb364c83dad0c"⟩,
   ⟨"US:198/h", "df9658040974011d6422080e0aa9a7b3470ea90b0f79f6bdf0a5cc0aaee83cab"⟩,
   "(c) Section 198(h) of the Internal Revenue Code, relating to termination, shall not apply.",
   ⟨.inr "17279.4@RTC17279.4.200569133/5", ⟨"198", [⟨"subsection", "h"⟩]⟩, .california "(c) " "termination" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e452 : Quoted :=
  ⟨⟨"CA:17322.5@RTC17322.5.202523147/0", "ca8eb972eec84f43f3384b0ba54e8f5b685fd8115ca6b052ef1bff0a35d4f04b"⟩,
   ⟨"US:381/c/20", "6ba775200ce16652adf0e5d24d48028b7e4af9cf5951d05b864b4f50d0279b7a"⟩,
   "Section 381(c)(20) of the Internal Revenue Code, relating to carryforward of disallowed business interest, shall not apply.",
   ⟨.inr "17322.5@RTC17322.5.202523147/0", ⟨"381", [⟨"subsection", "c"⟩, ⟨"paragraph", "20"⟩]⟩, .california "" "carryforward of disallowed business interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e453 : Quoted :=
  ⟨⟨"CA:17323@RTC17323.202523148/0", "696de81f8ce15fd0d13ac5f84b00618c97c60922599badd9b678ff9c152375da"⟩,
   ⟨"US:382/n", "19b2963deafb21b0fbe34191a85575363f0a623dfd7aa65644b368b1157f75ec"⟩,
   "(a) Section 382(n) of the Internal Revenue Code, relating to special rule for certain ownership changes, shall not apply.",
   ⟨.inr "17323@RTC17323.202523148/0", ⟨"382", [⟨"subsection", "n"⟩]⟩, .california "(a) " "special rule for certain ownership changes" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e454 : Quoted :=
  ⟨⟨"CA:17323@RTC17323.202523148/1", "4cb653f3dd3759792381e3d1fd3e5588d0a7a81be149b849269ed19d1a1a0047"⟩,
   ⟨"US:382/d/3", "742df74a881f6f677a9804e33073341cd9e179937585ad4ac346398eaf8d5602"⟩,
   "(b) Section 382(d)(3) of the Internal Revenue Code, relating to application to carryforward of disallowed interest, shall not apply.",
   ⟨.inr "17323@RTC17323.202523148/1", ⟨"382", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(b) " "application to carryforward of disallowed interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e455 : Quoted :=
  ⟨⟨"CA:17324@RTC17324.202523149/0", "d0d80840f782289d7ad39cb5a5bf7f49053bfd9e5145c64c5707a60ca1d7e828"⟩,
   ⟨"US:312/k/3/B/ii", "829fe682d07b0083bd645004248cd37afc471dc67c1e8e97f211d96c91ac0d06"⟩,
   "Section 312(k)(3)(B)(ii) of the Internal Revenue Code, relating to special rule for real estate investment trusts, shall not apply.",
   ⟨.inr "17324@RTC17324.202523149/0", ⟨"312", [⟨"subsection", "k"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, .california "" "special rule for real estate investment trusts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e456 : Quoted :=
  ⟨⟨"CA:17501@RTC17501.202523150/6", "c7afe978b7fb77278be424ca867c0f5ea9dde717a674a2c1615a60dcca62558c"⟩,
   ⟨"US:408A/e/1/C", "771aa6864c079700440964aae06c3503d3f79a8620e6edc7a2c04f753d3b09c8"⟩,
   "(f) (1) Section 408A(e)(1)(C) of the Internal Revenue Code, relating to qualified rollover contribution, shall not apply.",
   ⟨.inr "17501@RTC17501.202523150/6", ⟨"408A", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "(f) (1) " "qualified rollover contribution" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e457 : Quoted :=
  ⟨⟨"CA:17509.5@RTC17509.5.2026856/2", "f409126f7514d09d5dfec4ea85bdb8eafe5d1f1acb1d4bb04426c8c46388a2e4"⟩,
   ⟨"US:530A/d/5/C", "2bfc3ffa287ce1cd3a6f5b078c28adeb33dffc8816d02fa830778936f647a86c"⟩,
   "(c) Section 530A(d)(5)(C) of the Internal Revenue Code, relating to distributions of excess contributions, shall not apply.",
   ⟨.inr "17509.5@RTC17509.5.2026856/2", ⟨"530A", [⟨"subsection", "d"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "(c) " "distributions of excess contributions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e458 : Quoted :=
  ⟨⟨"CA:17509.5@RTC17509.5.2026856/3", "0dd24aad4ccdfa26159b2191d92aa5ed1b4965812f3cd706c463b3f3d62a2dc3"⟩,
   ⟨"US:530A/g", "bec29030c6ad8413039312800dba155baf8be44fbb9e1ad5432e6d3ef7bd3672"⟩,
   "(d) Section 530A(g) of the Internal Revenue Code, relating to trustee selection, shall not apply.",
   ⟨.inr "17509.5@RTC17509.5.2026856/3", ⟨"530A", [⟨"subsection", "g"⟩]⟩, .california "(d) " "trustee selection" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e459 : Quoted :=
  ⟨⟨"CA:17551@RTC17551.202623624/1", "e70052a0fd70d883f9848f28e3cc9ce8a1b88cff09bf562ab614f3c62c65c7c1"⟩,
   ⟨"US:444/c/1", "fc1c64ba864d6c9432198d7225885692604f1c9212aa0f478ae5faf2a4d15fa2"⟩,
   "(b) Section 444(c)(1) of the Internal Revenue Code, relating to effect of election, shall not apply.",
   ⟨.inr "17551@RTC17551.202623624/1", ⟨"444", [⟨"subsection", "c"⟩, ⟨"paragraph", "1"⟩]⟩, .california "(b) " "effect of election" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e460 : Quoted :=
  ⟨⟨"CA:17551@RTC17551.202623624/8", "5488c60f10ebc34dee238cb43ba6ed9abac50012c26462512f64b71d7260c057"⟩,
   ⟨"US:451/k", "c7d74406b54daeb52a8667fa8be5de1b54278a112cf65145c3f21d7a425d9329"⟩,
   "(g) Section 451(k) of the Internal Revenue Code, relating to special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy, shall not apply.",
   ⟨.inr "17551@RTC17551.202623624/8", ⟨"451", [⟨"subsection", "k"⟩]⟩, .california "(g) " "special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e461 : Quoted :=
  ⟨⟨"CA:17551@RTC17551.202623624/9", "8acacdecb90f0ecdd9de2b8ded4e0735185b4a31599b7b27c3a877a1b466aed9"⟩,
   ⟨"US:457A", "1af64e060da944989a7ea28b556769ab704fa92cd3d486c46cc26ed227c96ad7"⟩,
   "(h) Section 457A of the Internal Revenue Code, relating to nonqualified deferred compensation from certain tax indifferent parties, shall not apply.",
   ⟨.inr "17551@RTC17551.202623624/9", ⟨"457A", []⟩, .california "(h) " "nonqualified deferred compensation from certain tax indifferent parties" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e462 : Quoted :=
  ⟨⟨"CA:17553@RTC17553.199998740/0", "ce1a3f3a9589ffc34c0c3887737f438c86476836ca0b3624e22e74912d0e76b2"⟩,
   ⟨"US:454/c", "8958c169398df0216e1b04b28da4ce6db5ee9b2ab0e5b08c2df33e7ea4b0e02a"⟩,
   "Section 454(c) of the Internal Revenue Code, relating to matured United States Savings Bonds, shall not apply.",
   ⟨.inr "17553@RTC17553.199998740/0", ⟨"454", [⟨"subsection", "c"⟩]⟩, .california "" "matured United States Savings Bonds" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e463 : Quoted :=
  ⟨⟨"CA:17560.5@RTC17560.5.202623625/0", "58051f9cee6aeb694b150d34895327297fe5394c85a7b2cb8261e770b8ccb2ef"⟩,
   ⟨"US:461/j", "af3520f8aa3c9b1ad368c45c027a59cec2780ac5682b460e9908bcf5b69ec84e"⟩,
   "(a) Section 461(j) of the Internal Revenue Code, relating to limitation on excess farm losses of certain taxpayers, shall not apply.",
   ⟨.inr "17560.5@RTC17560.5.202623625/0", ⟨"461", [⟨"subsection", "j"⟩]⟩, .california "(a) " "limitation on excess farm losses of certain taxpayers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e464 : Quoted :=
  ⟨⟨"CA:17561@RTC17561.201915925/0", "beecd2353253ab96cb7ae301133ddffa662d22e2dab883c66f26c2bf6773a9b4"⟩,
   ⟨"US:469/c/7", "4509394870d935a96d3205e988d60e8094f76d34086bb48a86119c7a0c331dae"⟩,
   "(a) Section 469(c)(7) of the Internal Revenue Code, relating to special rules for taxpayers in real property business, shall not apply.",
   ⟨.inr "17561@RTC17561.201915925/0", ⟨"469", [⟨"subsection", "c"⟩, ⟨"paragraph", "7"⟩]⟩, .california "(a) " "special rules for taxpayers in real property business" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e465 : Quoted :=
  ⟨⟨"CA:17731@RTC17731.200569137/1", "01fce8192b6e7360cb72b80078bd8d81cc11dda408eaa3cdf642c5f1f6813d23"⟩,
   ⟨"US:692/d/2", "c07ba7b6b0a50485046328e3539c5f2d8fd6677a3970e306eb951b873b5368e8"⟩,
   "(b) Section 692(d)(2) of the Internal Revenue Code, relating to the ten thousand-dollar ($10,000) minimum benefit, does not apply.",
   ⟨.inr "17731@RTC17731.200569137/1", ⟨"692", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(b) " "the ten thousand-dollar ($10,000) minimum benefit" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e466 : Quoted :=
  ⟨⟨"CA:17732@RTC17732.199998746/0", "a0934b561adf71dd256b80377c96d8b3942c7c03226846edceac8d68ec6f1399"⟩,
   ⟨"US:642/b", "3fe3b810999182326d8feef8985cf40721da2c611682d5a4bf8ae73147da3282"⟩,
   "Section 642(b) of the Internal Revenue Code, relating to deduction for personal exemption, shall not apply.",
   ⟨.inr "17732@RTC17732.199998746/0", ⟨"642", [⟨"subsection", "b"⟩]⟩, .california "" "deduction for personal exemption" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e467 : Quoted :=
  ⟨⟨"CA:17734.6@RTC17734.6.200569137.6/0", "678930dacb8dc647954690ecca4af016fc404ee088a46c69566c6722d5c2fc94"⟩,
   ⟨"US:646", "862fb2f8f4c0fc021b8b641bc1cec6c5318cd108583d57f2dfb68026f5156e4a"⟩,
   "Section 646 of the Internal Revenue Code, relating to tax treatment of electing Alaska Native Settlement Trusts, shall not apply.",
   ⟨.inr "17734.6@RTC17734.6.200569137.6/0", ⟨"646", []⟩, .california "" "tax treatment of electing Alaska Native Settlement Trusts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e468 : Quoted :=
  ⟨⟨"CA:17760@RTC17760.200569138/0", "f5fc374e7f4fadbadf92be757b94cb338a943cbc8ec8f4b7c152f9694dec619c"⟩,
   ⟨"US:684", "0f6f99691d451d9eec62edd486822e210cce652e81d1913e8ddbf5389d93a140"⟩,
   "Section 684 of the Internal Revenue Code, relating to recognition of gain on certain transfers to certain foreign trusts and estates, shall not apply.",
   ⟨.inr "17760@RTC17760.200569138/0", ⟨"684", []⟩, .california "" "recognition of gain on certain transfers to certain foreign trusts and estates" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e469 : Quoted :=
  ⟨⟨"CA:17856@RTC17856.200318514/0", "ac95d7194653870906d4a384a6858f8bd9a3d4de682ef5f34cce97a8ff89686d"⟩,
   ⟨"US:751/d/3", "c06c9d03f8d0a3058e6a8bb5ea471ae0ff8dc81dbae242486d448a5fedcaa45a"⟩,
   "Section 751(d)(3) of the Internal Revenue Code, relating to appreciated inventory items subject to tax as a gain on foreign investment company stock, does not apply.",
   ⟨.inr "17856@RTC17856.200318514/0", ⟨"751", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, .california "" "appreciated inventory items subject to tax as a gain on foreign investment company stock" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e470 : Quoted :=
  ⟨⟨"CA:17857@RTC17857.199998750/0", "725443371819dc051fc48526dffd4653b3053741a80c3333b7ea4d3fc4c9fd68"⟩,
   ⟨"US:751/e", "0b7f844199884b4325c6be384cb8ca377c8b02bbe2035642d2a795032fb4d050"⟩,
   "Section 751(e) of the Internal Revenue Code, relating to the limitation on tax attributable to deemed sales of Section 1248 stock, shall not apply.",
   ⟨.inr "17857@RTC17857.199998750/0", ⟨"751", [⟨"subsection", "e"⟩]⟩, .california "" "the limitation on tax attributable to deemed sales of Section 1248 stock" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e471 : Quoted :=
  ⟨⟨"CA:18038@RTC18038.200318520/0", "6570552b05bf2ae8f0b06377f373469d7b3a3c3290f0cf9fed5155e9d357a471"⟩,
   ⟨"US:1040", "b3ec5a08047110fc49a3c8fcdc1ab60c822c8c9f33bbabde2923b16e9dec79db"⟩,
   "Section 1040 of the Internal Revenue Code, relating to transfer of certain real property, does not apply.",
   ⟨.inr "18038@RTC18038.200318520/0", ⟨"1040", []⟩, .california "" "transfer of certain real property" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e472 : Quoted :=
  ⟨⟨"CA:18038.4@RTC18038.4.199832240/0", "55196b9454cc0ebe561a95a4ed1a603af0e6e91a60e666354dcce10796b6fc79"⟩,
   ⟨"US:1045", "52363a39d4c2e97cf81d33df4fdbdd02d7d1e04d4b9f6ccf76ed269773557853"⟩,
   "Section 1045 of the Internal Revenue Code, relating to rollover of gain from qualified small business stock to another qualified small business stock, shall not apply.",
   ⟨.inr "18038.4@RTC18038.4.199832240/0", ⟨"1045", []⟩, .california "" "rollover of gain from qualified small business stock to another qualified small business stock" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e473 : Quoted :=
  ⟨⟨"CA:18039@RTC18039.200318521/1", "b2d719b97b2ad56a70f61b5361a030664f53e8c9725737311ceadc16ddae9ff7"⟩,
   ⟨"US:1052/c", "2572d9793472c41e4a73a4256d47dde6ee793c5452d5a51f140fca8d00da1e5d"⟩,
   "(a) Section 1052(c) of the Internal Revenue Code does not apply.",
   ⟨.inr "18039@RTC18039.200318521/1", ⟨"1052", [⟨"subsection", "c"⟩]⟩, .california "(a) " "" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e474 : Quoted :=
  ⟨⟨"CA:18042@RTC18042.202523160/3", "3bc3ca54a9d7c7305e7be6b3932bbd87274b80ee62058f4125c5e979d7b9eab0"⟩,
   ⟨"US:1042/g", "2440c1d0f0159ffb0e9f4ae0129cb4d20cce0b6821627c45e3806b511d765036"⟩,
   "(d) Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply.",
   ⟨.inr "18042@RTC18042.202523160/3", ⟨"1042", [⟨"subsection", "g"⟩]⟩, .california "(d) " "application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e475 : Quoted :=
  ⟨⟨"CA:18045@RTC18045.202523161/0", "8e45298912767f62d225b6ad5b9c4d0ba46dddba3ed463c03c305be00907f22a"⟩,
   ⟨"US:1061", "f38c140416de8c42245216e66d64e32dcc581d80e3e6cb8f97f80ded72510923"⟩,
   "Section 1061 of the Internal Revenue Code, relating to partnership interests held in connection with performance of services, shall not apply.",
   ⟨.inr "18045@RTC18045.202523161/0", ⟨"1061", []⟩, .california "" "partnership interests held in connection with performance of services" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e476 : Quoted :=
  ⟨⟨"CA:18152@RTC18152.201892197/0", "c0076403e60af93377e2f9513d981a28c9c93c823efb000cb72d521d4f272aa3"⟩,
   ⟨"US:1202", "9c78cfc3ea637f374f1e1756e0e5163c3f1a3fbfaa4d5e1412c2d9889eab8e0f"⟩,
   "Section 1202 of the Internal Revenue Code, relating to 50-percent exclusion for gain from certain small business stock, does not apply.",
   ⟨.inr "18152@RTC18152.201892197/0", ⟨"1202", []⟩, .california "" "50-percent exclusion for gain from certain small business stock" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e477 : Quoted :=
  ⟨⟨"CA:18407@RTC18407.2004183327/11", "303fbc2d420097fa71188b5477ac7c5cc465a56afaccecbfe134b89dead09994"⟩,
   ⟨"US:6011/d", "76d843b28670a6b22f8f9056823cb4122c7ad31d03737d183200ea66fbb1560e"⟩,
   "(d) Section 6011(d) of the Internal Revenue Code, relating to authority to require information concerning Section 912 allowances, does not apply.",
   ⟨.inr "18407@RTC18407.2004183327/11", ⟨"6011", [⟨"subsection", "d"⟩]⟩, .california "(d) " "authority to require information concerning Section 912 allowances" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e478 : Quoted :=
  ⟨⟨"CA:18407@RTC18407.2004183327/13", "2f64b0ec13be669a3f797f74b1ca8883d2ec5a015eefa1973d5cc0eef7492163"⟩,
   ⟨"US:6011/f/2", "9122f26281d33c3e5e1bef46cfa2e0339bf0c06d35d57f83df0b72bcd77288f7"⟩,
   "(f) Section 6011(f)(2) of the Internal Revenue Code, relating to incentives, does not apply.",
   ⟨.inr "18407@RTC18407.2004183327/13", ⟨"6011", [⟨"subsection", "f"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(f) " "incentives" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e479 : Quoted :=
  ⟨⟨"CA:18624@RTC18624.202623630/2", "df8237919513cc6ca355a4dbec2cc0dca5aba2f7162c2af6d04985f961ac04a6"⟩,
   ⟨"US:6109/h", "e27a086185331980aff9664605ff1766d37c251541a1e5bcd7a4db3e0ef9f679"⟩,
   "(c) Section 6109(h) of the Internal Revenue Code, relating to identifying information required with respect to certain seller-provided financing, shall not apply.",
   ⟨.inr "18624@RTC18624.202623630/2", ⟨"6109", [⟨"subsection", "h"⟩]⟩, .california "(c) " "identifying information required with respect to certain seller-provided financing" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e480 : Quoted :=
  ⟨⟨"CA:18666@RTC18666.202623631/3", "08d2542ceac45c6796d3307db3a849383c60ac9a4579fc62c032078744f90724"⟩,
   ⟨"US:1446/f", "246f16279abcaff43095661777fd7c43a184358263745062159e4b98ce117c8b"⟩,
   "(3) Section 1446(f) of the Internal Revenue Code, relating to special rules for withholding on dispositions of partnership interests, shall not apply.",
   ⟨.inr "18666@RTC18666.202623631/3", ⟨"1446", [⟨"subsection", "f"⟩]⟩, .california "(3) " "special rules for withholding on dispositions of partnership interests" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e481 : Quoted :=
  ⟨⟨"CA:19131.5@RTC19131.5.20193919/4", "22ac041cf214fd27ee0b68e3919865b00bae1d8612f67de1a7b3d923e776e181"⟩,
   ⟨"US:6164/d/2", "85d9f83590e5a9ac7b1a64f9bb68789aa6573d46ae11161b94a21764b87b8322"⟩,
   "(4) Section 6164(d)(2) of the Internal Revenue Code shall not apply.",
   ⟨.inr "19131.5@RTC19131.5.20193919/4", ⟨"6164", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(4) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e482 : Quoted :=
  ⟨⟨"CA:19136@RTC19136.2025737/2", "ab3289304df9c3364f7f1d6e9d891f4a2d6672003c41423703905d8d4421ccc1"⟩,
   ⟨"US:6654/e/1", "093acb1a776db3d184f31e84441ad287bd2d77b5daa467c3dcc17209d17545c1"⟩,
   "(c) (1) Section 6654(e)(1) of the Internal Revenue Code, relating to exceptions where the tax is a small amount, does not apply.",
   ⟨.inr "19136@RTC19136.2025737/2", ⟨"6654", [⟨"subsection", "e"⟩, ⟨"paragraph", "1"⟩]⟩, .california "(c) (1) " "exceptions where the tax is a small amount" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e483 : Quoted :=
  ⟨⟨"CA:19167@RTC19167.202523170/13", "b1827da55baf0b58ea6e1c2f9c0f253157c5d7780d7fdcdd9f09985c2bece78c"⟩,
   ⟨"US:6695/h", "2208ff759ca4bfe10f7cc2bbfcc1f6a0f223b0fe68b82d116c9cf4b386ec7095"⟩,
   "(b) Section 6695(h) of the Internal Revenue Code, relating to adjustment for inflation, shall not apply.",
   ⟨.inr "19167@RTC19167.202523170/13", ⟨"6695", [⟨"subsection", "h"⟩]⟩, .california "(b) " "adjustment for inflation" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e484 : Quoted :=
  ⟨⟨"CA:19183@RTC19183.202523171/1", "7789bccb10a0f941abf38374509eed46cebf9c6c8cadec7ab245db5444a18f13"⟩,
   ⟨"US:6721/e", "2a57f6823c29beba0cd0c6ed0ea7a6b093e341b866ec69862081e773c173052a"⟩,
   "(2) Section 6721(e) of the Internal Revenue Code, relating to penalty in case of intentional disregard, is modified to the extent that the reference to Section 6041A(b) of the Internal Revenue Code, relating to direct sales of five thousand dollars ($5,000) or more, does not apply.",
   ⟨.inr "19183@RTC19183.202523171/1", ⟨"6721", [⟨"subsection", "e"⟩]⟩, .california "(2) " "penalty in case of intentional disregard, is modified to the extent that the reference to Section 6041A(b) of the Internal Revenue Code, relating to direct sales of five thousand dollars ($5,000) or more" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e485 : Quoted :=
  ⟨⟨"CA:19183@RTC19183.202523171/3", "e9bdcb700a05ace9c490313ee183917d189198b88c6fc634a49b9b4a33965db0"⟩,
   ⟨"US:6722/c", "50d4b01835b6a7c0d8eaf26a835c02ff233f48e7cb850cbbb85e8fdae0773c96"⟩,
   "(2) Section 6722(c) of the Internal Revenue Code, relating to exception for de minimis failures, is modified to the extent that the references to Sections 6041A(b) and 6041A(e) of the Internal Revenue Code, relating to direct sales of five thousand dollars ($5,000) or more, and statements to be furnished to persons with respect to whom information is required to be furnished, does not apply.",
   ⟨.inr "19183@RTC19183.202523171/3", ⟨"6722", [⟨"subsection", "c"⟩]⟩, .california "(2) " "exception for de minimis failures, is modified to the extent that the references to Sections 6041A(b) and 6041A(e) of the Internal Revenue Code, relating to direct sales of five thousand dollars ($5,000) or more, and statements to be furnished to persons with respect to whom information is required to be furnished" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e486 : Quoted :=
  ⟨⟨"CA:19521@RTC19521.20193839/17", "9201b56c64e18f42ed8ea8e7f6b35b155c79e49ce3802a11b40ddd0118d52fc3"⟩,
   ⟨"US:6621/d", "27e4134cbeeb4348998b38fe790f3dbfdd1664e1b30af9b3fd01e119c412e235"⟩,
   "(d) Section 6621(d) of the Internal Revenue Code, relating to the elimination of interest on overlapping periods of tax overpayments and underpayments, shall not apply.",
   ⟨.inr "19521@RTC19521.20193839/17", ⟨"6621", [⟨"subsection", "d"⟩]⟩, .california "(d) " "the elimination of interest on overlapping periods of tax overpayments and underpayments" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e487 : Quoted :=
  ⟨⟨"CA:19772@RTC19772.201686288/8", "fa099a36deea7b1eda8c73efb40f52853626c6813682c45d08fc7328e8f0e7bb"⟩,
   ⟨"US:6707A/e", "c83211d8942c088c435e6cf41dce7401059fcbc86ab5370c2ae30ea12bdc5e8f"⟩,
   "(e) Section 6707A(e) of the Internal Revenue Code, relating to a penalty reported to the Securities and Exchange Commission, does not apply.",
   ⟨.inr "19772@RTC19772.201686288/8", ⟨"6707A", [⟨"subsection", "e"⟩]⟩, .california "(e) " "a penalty reported to the Securities and Exchange Commission" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e488 : Quoted :=
  ⟨⟨"CA:23453@RTC23453.202523177/3", "2fa5d95ffb02ee51a5eeea8afd38d9deeeafbc7b9ffb67d8d177b4e4e283901c"⟩,
   ⟨"US:53/e", "4d7cf78ecaa9bd78a3c7fdab4bc25a72586e86ef69485ce11634c8fc7f064eea"⟩,
   "(d) Section 53(e) of the Internal Revenue Code, relating to the application to applicable corporations, shall not apply.",
   ⟨.inr "23453@RTC23453.202523177/3", ⟨"53", [⟨"subsection", "e"⟩]⟩, .california "(d) " "the application to applicable corporations" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e489 : Quoted :=
  ⟨⟨"CA:23456.5@RTC23456.5.202523182/0", "60d267e7a9d378921e81c8fd819d208d9c3d27b503b87ad043410e130d45f254"⟩,
   ⟨"US:56A", "dd08bf77514b9991dc3980c6a97101cb7c53910a89db89be6ae9988deb2c3780"⟩,
   "Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply.",
   ⟨.inr "23456.5@RTC23456.5.202523182/0", ⟨"56A", []⟩, .california "" "adjusted financial statement income" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e490 : Quoted :=
  ⟨⟨"CA:23609@RTC23609.202623634/38", "baafdfed3db9d950cf219a443fc14610a85f9a8e58595561d1a7b1813b7da879"⟩,
   ⟨"US:41/h", "28e3a93a3a9496e7cb81008d8a4c0ab361fa348a7e4b6aa505054894fd9193b2"⟩,
   "(j) Section 41(h) of the Internal Revenue Code, relating to treatment of credit for qualified small businesses, shall not apply.",
   ⟨.inr "23609@RTC23609.202623634/38", ⟨"41", [⟨"subsection", "h"⟩]⟩, .california "(j) " "treatment of credit for qualified small businesses" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e491 : Quoted :=
  ⟨⟨"CA:23609@RTC23609.202623634/42", "74053b5ff3d8daf23cd07d8fe7849cf19f2653ffbf5bedd0f1d1d4ae8778ac29"⟩,
   ⟨"US:41/a/3", "3d7e62a9b789356a0387384f52963db398fd4060346c86c09e3c8853557091d5"⟩,
   "(l) Section 41(a)(3) of the Internal Revenue Code shall not apply.",
   ⟨.inr "23609@RTC23609.202623634/42", ⟨"41", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(l) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e492 : Quoted :=
  ⟨⟨"CA:23609@RTC23609.202623634/43", "879388062da373335cd44e2603bc96f9917b4f745e0260677107a1de606ed3f8"⟩,
   ⟨"US:41/b/3/D", "81a8ad57e49e1c1ce75b2c2ae567bebe6e1e10966d89db453e74dcd413fa9dd6"⟩,
   "(m) Section 41(b)(3)(D) of the Internal Revenue Code, relating to amounts paid to eligible small businesses, universities, and federal laboratories, shall not apply.",
   ⟨.inr "23609@RTC23609.202623634/43", ⟨"41", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(m) " "amounts paid to eligible small businesses, universities, and federal laboratories" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e493 : Quoted :=
  ⟨⟨"CA:23609@RTC23609.202623634/44", "cc069e19d622f61717530aa9d12552f9e0037f8760bf27390fb944fdb888bad7"⟩,
   ⟨"US:41/f/6", "5a98efe61f4a24aed995e7a503b23ed7eb2950ddecca294fd5bf59773a9f16c1"⟩,
   "(n) Section 41(f)(6) of the Internal Revenue Code, relating to energy research consortium, shall not apply.",
   ⟨.inr "23609@RTC23609.202623634/44", ⟨"41", [⟨"subsection", "f"⟩, ⟨"paragraph", "6"⟩]⟩, .california "(n) " "energy research consortium" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e494 : Quoted :=
  ⟨⟨"CA:23711@RTC23711.202523185/13", "4875c92cdb879b00a24fc0f6048d02d5c60a73a29d24115319a9fe1073f96a0a"⟩,
   ⟨"US:529/c/3/E", "5a51e021919383a37111705bfdf0469eba591968c074747ce29f88990540fc09"⟩,
   "(e) (1) Section 529(c)(3)(E) of the Internal Revenue Code, relating to special rollovers to Roth IRAs from long-term qualified tuition programs, shall not apply.",
   ⟨.inr "23711@RTC23711.202523185/13", ⟨"529", [⟨"subsection", "c"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(e) (1) " "special rollovers to Roth IRAs from long-term qualified tuition programs" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e495 : Quoted :=
  ⟨⟨"CA:23732@RTC23732.2015303490/1", "954e0770560f000aa4366af2b6c59424bc7cc84b296f06088f618d0d81226dd6"⟩,
   ⟨"US:512/a/2", "ddabdc4db15b12080379f071fdc6d664a5263d5e44bbbca422ef5dfb185570f9"⟩,
   "(a) Section 512(a)(2) of the Internal Revenue Code, relating to special rule for foreign organizations, does not apply.",
   ⟨.inr "23732@RTC23732.2015303490/1", ⟨"512", [⟨"subsection", "a"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(a) " "special rule for foreign organizations" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e496 : Quoted :=
  ⟨⟨"CA:23734@RTC23734.199387739/1", "ac604e802fd862e1855157b3a6be326f7e5006eb1c24b1c5ae3abcd93c9d792e"⟩,
   ⟨"US:513/g", "9ef14399a2dc8c7f2c47349f792c768a3fdbae94890be2ff813ea7fff96e39e0"⟩,
   "(b) Section 513(g) of the Internal Revenue Code, relating to certain pole rentals, shall not apply.",
   ⟨.inr "23734@RTC23734.199387739/1", ⟨"513", [⟨"subsection", "g"⟩]⟩, .california "(b) " "certain pole rentals" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e497 : Quoted :=
  ⟨⟨"CA:23740@RTC23740.200025234/1", "797a68bcc595a06b6217476fc7b8f9f6d59106e1bbae050024c06713600ab624"⟩,
   ⟨"US:4911/a/1", "d144a4d7cb21a098d30bd74df7a16785f6b33d81d0ee11cc59f869ece15b35fd"⟩,
   "(a) Section 4911(a)(1) of the Internal Revenue Code shall not apply.",
   ⟨.inr "23740@RTC23740.200025234/1", ⟨"4911", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩]⟩, .california "(a) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e498 : Quoted :=
  ⟨⟨"CA:23806@RTC23806.202523186/2", "be8b2c85ec97f599fec658bbea6b25d4066e0e47121313155b5d320353543cd9"⟩,
   ⟨"US:1371/d", "4b217c08c88adc76994229b9027ff1fc55245e6776f83c9253d696c2158301e2"⟩,
   "(c) Section 1371(d) of the Internal Revenue Code shall not apply.",
   ⟨.inr "23806@RTC23806.202523186/2", ⟨"1371", [⟨"subsection", "d"⟩]⟩, .california "(c) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e499 : Quoted :=
  ⟨⟨"CA:23806@RTC23806.202523186/5", "4085df6f27df4d8bff70183b82e1b3e3ac9012cdacdaf29cc471928740d13ac7"⟩,
   ⟨"US:1371/f", "d9de1e29f0e4db1adaa8493dc56170b952382bfa52cfc1b327cee86a5f7fce67"⟩,
   "(e) Section 1371(f) of the Internal Revenue Code, relating to cash distributions following post-termination transition period, shall not apply.",
   ⟨.inr "23806@RTC23806.202523186/5", ⟨"1371", [⟨"subsection", "f"⟩]⟩, .california "(e) " "cash distributions following post-termination transition period" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e500 : Quoted :=
  ⟨⟨"CA:24307@RTC24307.201535930/2", "df20da849bcedac9ae52eb6ab9973a2442586de304c177f3923183b8769f02cf"⟩,
   ⟨"US:108/b/2/G", "ccf353c56fcca7ef3dd4f14d9fb39ac152f5b0624c3b1bb519ba7be0380df191"⟩,
   "(c) Section 108(b)(2)(G) of the Internal Revenue Code, relating to foreign tax credit carryovers, shall not apply.",
   ⟨.inr "24307@RTC24307.201535930/2", ⟨"108", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(c) " "foreign tax credit carryovers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e501 : Quoted :=
  ⟨⟨"CA:24307@RTC24307.201535930/10", "cdce930e0606c45d6a207d969a98ceeb699daaee5f46978b9504e7925c10fff5"⟩,
   ⟨"US:108/i", "bd4284ed044991576e596ce6aa9298dd6c26afbe954ab63e1236d786fbc801b2"⟩,
   "(i) Section 108(i) of the Internal Revenue Code, relating to deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument, shall not apply.",
   ⟨.inr "24307@RTC24307.201535930/10", ⟨"108", [⟨"subsection", "i"⟩]⟩, .california "(i) " "deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e502 : Quoted :=
  ⟨⟨"CA:24343.7@RTC24343.7.20023548/0", "ada4b007f68aa6c96451b73809aaa47678303e94c30c83ba8181c9139ca094a0"⟩,
   ⟨"US:162/k/2/A/ii", "42fff6db888c1cc12f419a134d7e7612487bbcdb975c44b5fd2cfa44d4f59414"⟩,
   "Section 162(k)(2)(A)(ii) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24343.7@RTC24343.7.20023548/0", ⟨"162", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .california "" "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e503 : Quoted :=
  ⟨⟨"CA:24344@RTC24344.202523189/5", "5122d88b21025d0154ba1724ecec4fff5d2bd196bc15a79a094c173ad6f9f6a0"⟩,
   ⟨"US:163/j", "f38c4cac5f98ec76af29d34aee929a6ecc3de321518e7f43b4d04f482e1a123d"⟩,
   "(e) Section 163(j) of the Internal Revenue Code, relating to the limitation on business interest, shall not apply.",
   ⟨.inr "24344@RTC24344.202523189/5", ⟨"163", [⟨"subsection", "j"⟩]⟩, .california "(e) " "the limitation on business interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e504 : Quoted :=
  ⟨⟨"CA:24349@RTC24349.200569160/23", "7a1c01decceeb4afecdc337834a28045aaee882ef53d1123c5a6d7dc2ecb2875"⟩,
   ⟨"US:167/g/5/E", "3245ef2b0eb59aea275d680d14c95023b2a8f7fe8dacc13dc0e550a34939198c"⟩,
   "(4) Section 167(g)(5)(E) of the Internal Revenue Code, relating to treatment of distribution costs, shall not apply.",
   ⟨.inr "24349@RTC24349.200569160/23", ⟨"167", [⟨"subsection", "g"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(4) " "treatment of distribution costs" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e505 : Quoted :=
  ⟨⟨"CA:24349@RTC24349.200569160/24", "92cdb04095e23ed237b0c48091d0b3ac5d325372d5d7c7078a111a31d407ba51"⟩,
   ⟨"US:167/g/7", "fcba7ac870e644f15fe5ebef86abde9f60eedd8b7dd514f5a5d13ee6c5a44b6b"⟩,
   "(5) Section 167(g)(7) of the Internal Revenue Code, relating to treatment of participations and residuals, shall not apply.",
   ⟨.inr "24349@RTC24349.200569160/24", ⟨"167", [⟨"subsection", "g"⟩, ⟨"paragraph", "7"⟩]⟩, .california "(5) " "treatment of participations and residuals" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e506 : Quoted :=
  ⟨⟨"CA:24356@RTC24356.202523193/6", "8bde05f24589f90c9004e0f94a3e37df23402680a481631e57798b214a0ef2b2"⟩,
   ⟨"US:179/c/2", "123b9a64ba5fe1f52bc449ef128fda2128a4379e06e10fc939f73446b84a3a12"⟩,
   "(5) Section 179(c)(2) of the Internal Revenue Code, relating to elections, shall not apply.",
   ⟨.inr "24356@RTC24356.202523193/6", ⟨"179", [⟨"subsection", "c"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(5) " "elections" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e507 : Quoted :=
  ⟨⟨"CA:24356@RTC24356.202523193/7", "7caa8e047807a1612ea241672f87665f9630f98e7bf32095e8486ffb04e2b476"⟩,
   ⟨"US:179/d/1/A/ii", "6744322211f39705fbb2895faea93285c56f93442406bca22c3f3d66a426e00f"⟩,
   "(6) Section 179(d)(1)(A)(ii) of the Internal Revenue Code, relating to computer software, shall not apply.",
   ⟨.inr "24356@RTC24356.202523193/7", ⟨"179", [⟨"subsection", "d"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .california "(6) " "computer software" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e508 : Quoted :=
  ⟨⟨"CA:24356@RTC24356.202523193/8", "b458900306429f50b625bdd559c8fb6ca13475baf9546e32091e84124572ae64"⟩,
   ⟨"US:179/e", "e44098d4fe47f202148ab8b05688f3f98fdf063c7783b12840a8e4ab16a93e2f"⟩,
   "(7) Section 179(e) of the Internal Revenue Code, relating to special rules for qualified disaster assistance property, shall not apply.",
   ⟨.inr "24356@RTC24356.202523193/8", ⟨"179", [⟨"subsection", "e"⟩]⟩, .california "(7) " "special rules for qualified disaster assistance property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e509 : Quoted :=
  ⟨⟨"CA:24357@RTC24357.202523195/21", "bbd314b37cad4a5cd9b1bf93e128f6b33b78a304bee62c17c88c115ae25ce947"⟩,
   ⟨"US:170/h/7/G", "413fa4365f49f0f815c9ac7bad63e63004bdf5be38bf09c9d62729cbe55fca8c"⟩,
   "(B) Section 170(h)(7)(G) of the Internal Revenue Code, relating to regulations, as added by Section 605(a)(1) of Public Law 117-328, shall not apply.",
   ⟨.inr "24357@RTC24357.202523195/21", ⟨"170", [⟨"subsection", "h"⟩, ⟨"paragraph", "7"⟩, ⟨"subparagraph", "G"⟩]⟩, .california "(B) " "regulations, as added by Section 605(a)(1) of Public Law 117-328" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e510 : Quoted :=
  ⟨⟨"CA:24369.4@RTC24369.4.200569164/7", "aba99bbf79e3c7491731551b4e0d82e7194d3c067edb8bb8196da4a6cb6686ff"⟩,
   ⟨"US:198/h", "df9658040974011d6422080e0aa9a7b3470ea90b0f79f6bdf0a5cc0aaee83cab"⟩,
   "(f) Section 198(h) of the Internal Revenue Code, relating to termination, shall not apply.",
   ⟨.inr "24369.4@RTC24369.4.200569164/7", ⟨"198", [⟨"subsection", "h"⟩]⟩, .california "(f) " "termination" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e511 : Quoted :=
  ⟨⟨"CA:24402@RTC24402.2000862154/16", "19e391a2146d9889142850dd431f8063246bd9d0548e8711971276ecb05bae7e"⟩,
   ⟨"US:1223/4", "6986450a3021840ca2011d02502ce9973bcb8343972c82b9061ccb422e433a00"⟩,
   "(B) Section 1223(4) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24402@RTC24402.2000862154/16", ⟨"1223", [⟨"paragraph", "4"⟩]⟩, .california "(B) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e512 : Quoted :=
  ⟨⟨"CA:24416@RTC24416.202623636/9", "e82848a2391511d8697d51e5160043e7100ba8ee2363e38de4354227ca90cdda"⟩,
   ⟨"US:172/b/2/C", "bee0f2e3b81dbdc44b908b4bf5eeed7527c0fcdabff07d76ee5c0598b4f11eec"⟩,
   "(2) Section 172(b)(2)(C) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24416@RTC24416.202623636/9", ⟨"172", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "(2) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e513 : Quoted :=
  ⟨⟨"CA:24416@RTC24416.202623636/35", "16d6dea70a36539ddf06c12d68b6475a10a08517ecad52ea13cc0d0a87ed54da"⟩,
   ⟨"US:172/b/1/A", "d47d1a2ed35655f37528e6ff449f6f3b447c0c3520425ecb17b560c46497f9cc"⟩,
   "(C) Section 172(b)(1)(A) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24416@RTC24416.202623636/35", ⟨"172", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(C) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e514 : Quoted :=
  ⟨⟨"CA:24416@RTC24416.202623636/36", "907351914981f587c98839f767110f0273321b714c2ff5bf8976617928773634"⟩,
   ⟨"US:172/b/1/D", "3ffb0e15b298851b0d41737a8bf61b6a726c553f3b84b8d5d00ef6349e97ff5c"⟩,
   "(D) Section 172(b)(1)(D) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24416@RTC24416.202623636/36", ⟨"172", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(D) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e515 : Quoted :=
  ⟨⟨"CA:24456@RTC24456.199111782/0", "f3e17e713a0a5680eb742ef30a8388b29fd0e7fc7df22df740697d6dbeeb49ea"⟩,
   ⟨"US:306/f", "c31d200b8eb6b7b5e7b5bce3c36b010bad5a5910df874c11e6d7a83505be8a53"⟩,
   "Section 306(f) of the Internal Revenue Code, relating to source of gain, shall not apply.",
   ⟨.inr "24456@RTC24456.199111782/0", ⟨"306", [⟨"subsection", "f"⟩]⟩, .california "" "source of gain" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e516 : Quoted :=
  ⟨⟨"CA:24457@RTC24457.2025231104/0", "247098ccf98ad2dccb9b4977c072c374a47f932421c033b23df23afb2c84ffa1"⟩,
   ⟨"US:312/k/3/B/ii", "829fe682d07b0083bd645004248cd37afc471dc67c1e8e97f211d96c91ac0d06"⟩,
   "Section 312(k)(3)(B)(ii) of the Internal Revenue Code, relating to special rule for real estate investment trusts, shall not apply.",
   ⟨.inr "24457@RTC24457.2025231104/0", ⟨"312", [⟨"subsection", "k"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "B"⟩, ⟨"clause", "ii"⟩]⟩, .california "" "special rule for real estate investment trusts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e517 : Quoted :=
  ⟨⟨"CA:24459@RTC24459.2025231105/0", "ed2b13637a8f8483cffe6a332b12078d3c1007a62cdf553600fceb637b8897c1"⟩,
   ⟨"US:382/n", "19b2963deafb21b0fbe34191a85575363f0a623dfd7aa65644b368b1157f75ec"⟩,
   "(a) Section 382(n) of the Internal Revenue Code, relating to special rule for certain ownership changes, shall not apply.",
   ⟨.inr "24459@RTC24459.2025231105/0", ⟨"382", [⟨"subsection", "n"⟩]⟩, .california "(a) " "special rule for certain ownership changes" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e518 : Quoted :=
  ⟨⟨"CA:24459@RTC24459.2025231105/1", "0266cd8ad98aea8d25d9a8c68592707bc83321769cd3434bda3155d967fc0182"⟩,
   ⟨"US:382/d/3", "742df74a881f6f677a9804e33073341cd9e179937585ad4ac346398eaf8d5602"⟩,
   "(b) Section 382(d)(3) of the Internal Revenue Code, relating to application to carryforward of disallowed interest, shall not apply.",
   ⟨.inr "24459@RTC24459.2025231105/1", ⟨"382", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(b) " "application to carryforward of disallowed interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e519 : Quoted :=
  ⟨⟨"CA:24471.5@RTC24471.5.2025231108/0", "95ef735644e7d3f7174ac1c6732d7b7bc0c56becc24697b6dc756a8953bf58a8"⟩,
   ⟨"US:381/c/20", "6ba775200ce16652adf0e5d24d48028b7e4af9cf5951d05b864b4f50d0279b7a"⟩,
   "Section 381(c)(20) of the Internal Revenue Code, relating to carryforward of disallowed business interest, shall not apply.",
   ⟨.inr "24471.5@RTC24471.5.2025231108/0", ⟨"381", [⟨"subsection", "c"⟩, ⟨"paragraph", "20"⟩]⟩, .california "" "carryforward of disallowed business interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e520 : Quoted :=
  ⟨⟨"CA:24661.6@RTC24661.6.2025231112/0", "9e92a9b69f9aa3d5fc7d951054f6464f26243379465d9aee78d2b8d2e1823490"⟩,
   ⟨"US:451/k", "c7d74406b54daeb52a8667fa8be5de1b54278a112cf65145c3f21d7a425d9329"⟩,
   "Section 451(k) of the Internal Revenue Code, relating to special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy, shall not apply.",
   ⟨.inr "24661.6@RTC24661.6.2025231112/0", ⟨"451", [⟨"subsection", "k"⟩]⟩, .california "" "special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e521 : Quoted :=
  ⟨⟨"CA:24692@RTC24692.201915927/1", "81da6c905d726e4a0d5a1ede38c4a174ec46bf5cb51a0fce69e35aeb8c3f6ca7"⟩,
   ⟨"US:469/c/7", "4509394870d935a96d3205e988d60e8094f76d34086bb48a86119c7a0c331dae"⟩,
   "(b) Section 469(c)(7) of the Internal Revenue Code, relating to special rules for taxpayers in real property business, shall not apply.",
   ⟨.inr "24692@RTC24692.201915927/1", ⟨"469", [⟨"subsection", "c"⟩, ⟨"paragraph", "7"⟩]⟩, .california "(b) " "special rules for taxpayers in real property business" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e522 : Quoted :=
  ⟨⟨"CA:24721@RTC24721.2025231115/1", "6c8f0c746b6beb1358f2bf6df952c0b8492a6acc3cb872a4ed9ee89e127e13f9"⟩,
   ⟨"US:481/d", "ccd5b68c153db270e0b2524aa4a0dbf9411b1997d57a68d824e817053b477af0"⟩,
   "(b) Section 481(d) of the Internal Revenue Code, relating to adjustments attributable to conversion from “S” corporation to “C” corporation, shall not apply.",
   ⟨.inr "24721@RTC24721.2025231115/1", ⟨"481", [⟨"subsection", "d"⟩]⟩, .california "(b) " "adjustments attributable to conversion from “S” corporation to “C” corporation" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e523 : Quoted :=
  ⟨⟨"CA:24871@RTC24871.201535938/0", "157e7708a0445c1143f5af0f4a0196b5a9e8e75f9bf3ebe11ff7b539cc010406"⟩,
   ⟨"US:852/b/1", "61f7f0e5ae2f5749616f7d296fc7afff4c15f8ccd6d97f372476dcfc5e088819"⟩,
   "(a) (1) Section 852(b)(1) of the Internal Revenue Code, relating to imposition of tax on regulated investment companies, shall not apply.",
   ⟨.inr "24871@RTC24871.201535938/0", ⟨"852", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .california "(a) (1) " "imposition of tax on regulated investment companies" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e524 : Quoted :=
  ⟨⟨"CA:24871@RTC24871.201535938/5", "beec8340b9d0bc20f42caf46cab342f9318ee1f582fb733696e39f61ec8bf298"⟩,
   ⟨"US:851/i/2", "a5d291396a7f22c4d8350158315ff46c014c1e530ef784619a95cb7b0678bd62"⟩,
   "(D) Section 851(i)(2) of the Internal Revenue Code, relating to imposition of tax on failures, shall not apply.",
   ⟨.inr "24871@RTC24871.201535938/5", ⟨"851", [⟨"subsection", "i"⟩, ⟨"paragraph", "2"⟩]⟩, .california "(D) " "imposition of tax on failures" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e525 : Quoted :=
  ⟨⟨"CA:24871@RTC24871.201535938/7", "c007c35fe08627d513fd833d13c49a8bb12d0790e26920df05c89241a8619a40"⟩,
   ⟨"US:852/b/2/A", "cc425c28fa6c27f2e3aee823e1e02c16bdf267fdab6583b6f1518592105faab1"⟩,
   "(1) Section 852(b)(2)(A) of the Internal Revenue Code, relating to an exclusion for net capital gain, does not apply.",
   ⟨.inr "24871@RTC24871.201535938/7", ⟨"852", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(1) " "an exclusion for net capital gain" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e526 : Quoted :=
  ⟨⟨"CA:24871@RTC24871.201535938/11", "35109947a4dc517652a35d1772bf9460be2aea6dbae67471f5a71eb1ed326e2c"⟩,
   ⟨"US:852/b/3/A", "9546b1257342fdeb6c3f1697fafe6dc64fd3969b7f9c5e2f811899acc2d07f76"⟩,
   "(c) Section 852(b)(3)(A) of the Internal Revenue Code, relating to imposition of tax, shall not apply.",
   ⟨.inr "24871@RTC24871.201535938/11", ⟨"852", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(c) " "imposition of tax" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e527 : Quoted :=
  ⟨⟨"CA:24871@RTC24871.201535938/14", "f73b43895a540a935ab9541f8cc53110509be918b2b80ae01f69cb9ee2a187c6"⟩,
   ⟨"US:852/b/5/B", "79043ce4d881c9a56668f3d36b6e6ac2db90ad5eedb5aa867d90e7d5210c0f0f"⟩,
   "(3) Section 852(b)(5)(B) of the Internal Revenue Code, relating to treatment of exempt-interest dividends by shareholders, shall not apply.",
   ⟨.inr "24871@RTC24871.201535938/14", ⟨"852", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "B"⟩]⟩, .california "(3) " "treatment of exempt-interest dividends by shareholders" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e528 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/1", "c45ddb960790efdf94d0c4e536d04602bf9cb75ba611527446010fbdb7318b5b"⟩,
   ⟨"US:857/b/1", "6a363524bc45201135b512f1c4eb2d50bffa8d73a5c16ee85339d2e318553123"⟩,
   "(b) (1) Section 857(b)(1) of the Internal Revenue Code, relating to imposition of tax on real estate investment trusts, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/1", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "1"⟩]⟩, .california "(b) (1) " "imposition of tax on real estate investment trusts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e529 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/5", "bce2d16d193d1ceac177af4f6e15b64fbb5623f1311a53cc5f0d8d98a3a1b7e3"⟩,
   ⟨"US:857/b/2/D", "8c5cb70ccdcd7d435f181057a92a83446cf7d257878225ea482c7aacd65e320d"⟩,
   "(2) Section 857(b)(2)(D) of the Internal Revenue Code, relating to an exclusion for an amount equal to the net income from foreclosure property, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/5", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "(2) " "an exclusion for an amount equal to the net income from foreclosure property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e530 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/6", "5628da3f6f0adfad06ce473527f5ed662ffafe77b53167a5b489cd8bd5fabc2c"⟩,
   ⟨"US:857/b/2/E", "a826abab0dfb0b333f19d70389a345d892912e89303d9b8082a02ea8ae50d989"⟩,
   "(3) Section 857(b)(2)(E) of the Internal Revenue Code, relating to a deduction for an amount equal to the tax imposed in the case of failure to meet certain requirements for the taxable year, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/6", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "E"⟩]⟩, .california "(3) " "a deduction for an amount equal to the tax imposed in the case of failure to meet certain requirements for the taxable year" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e531 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/7", "fdead284f7086f2da1184031f4ec7cbe81baf0a1f65cd63368c28d6a9115395d"⟩,
   ⟨"US:857/b/2/F", "16ffba52ea380f38f65339e658f5d8f5e46728f446275c0d6336e32ebed20449"⟩,
   "(4) Section 857(b)(2)(F) of the Internal Revenue Code, relating to an exclusion for an amount equal to any net income derived from prohibited transactions, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/7", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "F"⟩]⟩, .california "(4) " "an exclusion for an amount equal to any net income derived from prohibited transactions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e532 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/8", "8b1570e9bf2056bebd81298102ec5f689b375d038160a3e51147395b9ef7ae6d"⟩,
   ⟨"US:857/b/3", "903f4986b2d65a2069be309d3c67bbc0916c203ad0e7ce6f969057632e993f5e"⟩,
   "(d) Section 857(b)(3) of the Internal Revenue Code, relating to an alternative tax in case of capital gains, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/8", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(d) " "an alternative tax in case of capital gains" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e533 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/9", "dc7fa2e8cccd57f9b9e4cf09a6f9136404d1c38180d4b8ed0b1a97682fea1761"⟩,
   ⟨"US:857/b/4/A", "1b8d5be4c572b5a435d0156cbd40f87c682c55e8d1d06f71dc89fd295a463193"⟩,
   "(e) Section 857(b)(4)(A) of the Internal Revenue Code, relating to the imposition of tax on income from foreclosure property, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/9", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "4"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(e) " "the imposition of tax on income from foreclosure property" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e534 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/10", "d677e501ae42e37a94630151bde62cc603213514a8cb97ccf8a44aaec7bb96a5"⟩,
   ⟨"US:857/b/5", "c2d0b149c5f93c55dbb82c356fa186020948d63684ee6523da561070a4726feb"⟩,
   "(f) Section 857(b)(5) of the Internal Revenue Code, relating to the imposition of tax in case of failure to meet certain requirements, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/10", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "5"⟩]⟩, .california "(f) " "the imposition of tax in case of failure to meet certain requirements" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e535 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/11", "7e0aa18f35defcd4350bc5deabd62199ba18d9007ca1636672c0c95869a2d1f9"⟩,
   ⟨"US:857/b/6/A", "09f5da06b0e72ac70ba0b3a91aac039d7b899daed3c57d42894749041710315f"⟩,
   "(g) Section 857(b)(6)(A) of the Internal Revenue Code, relating to the imposition of tax on income from prohibited transactions, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/11", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "6"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(g) " "the imposition of tax on income from prohibited transactions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e536 : Quoted :=
  ⟨⟨"CA:24872@RTC24872.200569173/12", "76def7ef3f8fd5362d8d32efc953ccd3937cbf16fbbc9b2d6a4123157c92d70b"⟩,
   ⟨"US:857/b/7", "83df9bd214e527437e98d81ed39bb04823e121c79c2cb5129cc72175831966eb"⟩,
   "(h) Section 857(b)(7) of the Internal Revenue Code, relating to income from redetermined rents, redetermined deductions, and excess interest, shall not apply.",
   ⟨.inr "24872@RTC24872.200569173/12", ⟨"857", [⟨"subsection", "b"⟩, ⟨"paragraph", "7"⟩]⟩, .california "(h) " "income from redetermined rents, redetermined deductions, and excess interest" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e537 : Quoted :=
  ⟨⟨"CA:24872.6@RTC24872.6.20171764/4", "01514b9efa12b45fee73a24328dcd5009213106fe726289fea0f6030d8d5b87b"⟩,
   ⟨"US:856/g/5/C", "555f1efc67ae2b9cae476aad0f5f6c002555806f76145bbf1afc42c52034bb3b"⟩,
   "(B) Section 856(g)(5)(C) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24872.6@RTC24872.6.20171764/4", ⟨"856", [⟨"subsection", "g"⟩, ⟨"paragraph", "5"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "(B) " "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e538 : Quoted :=
  ⟨⟨"CA:24873@RTC24873.199269826/0", "994249337aa957da30efc93472c4d7e8e0033448f595bade039486526a83d455"⟩,
   ⟨"US:860F/a", "1aaaffc331f2b31c3c2dcfa90000121c8cfb45d993532e3298c9179903c38aff"⟩,
   "Section 860F(a) of the Internal Revenue Code, relating to the 100 percent tax on prohibited transactions, shall not apply.",
   ⟨.inr "24873@RTC24873.199269826/0", ⟨"860F", [⟨"subsection", "a"⟩]⟩, .california "" "the 100 percent tax on prohibited transactions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e539 : Quoted :=
  ⟨⟨"CA:24905@RTC24905.199387779/1", "354c28312bf5ad3287bab65e638b223d14e4323c3e79cca2e3dd2897e7c032fc"⟩,
   ⟨"US:988/a/3", "2e93e1dbea4b55ae1468405e6d0255c42986d1a987277a4febd3e9231dc2bc02"⟩,
   "(b) Section 988(a)(3) of the Internal Revenue Code, relating to source, shall not apply.",
   ⟨.inr "24905@RTC24905.199387779/1", ⟨"988", [⟨"subsection", "a"⟩, ⟨"paragraph", "3"⟩]⟩, .california "(b) " "source" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e540 : Quoted :=
  ⟨⟨"CA:24954.1@RTC24954.1.1998322101/0", "190ab7e060ff1e29343aa95c58acb91a7fa511c696c883b5777470f4a9410a18"⟩,
   ⟨"US:1042/g", "2440c1d0f0159ffb0e9f4ae0129cb4d20cce0b6821627c45e3806b511d765036"⟩,
   "Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply.",
   ⟨.inr "24954.1@RTC24954.1.1998322101/0", ⟨"1042", [⟨"subsection", "g"⟩]⟩, .california "" "application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e541 : Quoted :=
  ⟨⟨"CA:24990.5@RTC24990.5.2025231118/1", "ee54977be511fa2e7fb8df0b5cffa8aaa659d3a4bb5d6d5c4feba1a9a543fdfb"⟩,
   ⟨"US:1212/a/1/A", "e20a53d5918dfe03664ca6008b58a0e78835ab811ee945bb7b5ef0ef555724bd"⟩,
   "(a) Section 1212(a)(1)(A) of the Internal Revenue Code, relating to capital loss carrybacks, shall not apply.",
   ⟨.inr "24990.5@RTC24990.5.2025231118/1", ⟨"1212", [⟨"subsection", "a"⟩, ⟨"paragraph", "1"⟩, ⟨"subparagraph", "A"⟩]⟩, .california "(a) " "capital loss carrybacks" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def e542 : Quoted :=
  ⟨⟨"CA:24990.5@RTC24990.5.2025231118/2", "8204e5b511831415fb4f79cd6dc693e8c2852b165a6fd229dcef593e7e4ce574"⟩,
   ⟨"US:1212/a/4", "0c6624fdc32ef983838759b17d8ca3d4b8c810d4309002f01a094289fef1e28b"⟩,
   "(b) Section 1212(a)(4) of the Internal Revenue Code, relating to special rules on carrybacks, shall not apply.",
   ⟨.inr "24990.5@RTC24990.5.2025231118/2", ⟨"1212", [⟨"subsection", "a"⟩, ⟨"paragraph", "4"⟩]⟩, .california "(b) " "special rules on carrybacks" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def rows : List Quoted := [Negatives.e0,Negatives.e1,Negatives.e2,Negatives.e3,Negatives.e4,Negatives.e5,Negatives.e6,Negatives.e7,Negatives.e8,Negatives.e9,Negatives.e10,Negatives.e11,Negatives.e12,Negatives.e13,Negatives.e14,Negatives.e15,Negatives.e16,Negatives.e17,Negatives.e18,Negatives.e19,Negatives.e20,Negatives.e21,Negatives.e22,Negatives.e23,Negatives.e24,Negatives.e25,Negatives.e26,Negatives.e27,Negatives.e28,Negatives.e29,Negatives.e30,Negatives.e31,Negatives.e32,Negatives.e33,Negatives.e34,Negatives.e35,Negatives.e36,Negatives.e37,Negatives.e38,Negatives.e39,Negatives.e40,Negatives.e41,Negatives.e42,Negatives.e43,Negatives.e44,Negatives.e45,Negatives.e46,Negatives.e47,Negatives.e48,Negatives.e49,Negatives.e50,Negatives.e51,Negatives.e52,Negatives.e53,Negatives.e54,Negatives.e55,Negatives.e56,Negatives.e57,Negatives.e58,Negatives.e59,Negatives.e60,Negatives.e61,Negatives.e62,Negatives.e63,Negatives.e64,Negatives.e65,Negatives.e66,Negatives.e67,Negatives.e68,Negatives.e69,Negatives.e70,Negatives.e71,Negatives.e72,Negatives.e73,Negatives.e74,Negatives.e75,Negatives.e76,Negatives.e77,Negatives.e78,Negatives.e79,Negatives.e80,Negatives.e81,Negatives.e82,Negatives.e83,Negatives.e84,Negatives.e85,Negatives.e86,Negatives.e87,Negatives.e88,Negatives.e89,Negatives.e90,Negatives.e91,Negatives.e92,Negatives.e93,Negatives.e94,Negatives.e95,Negatives.e96,Negatives.e97,Negatives.e98,Negatives.e99,Negatives.e100,Negatives.e101,Negatives.e102,Negatives.e103,Negatives.e104,Negatives.e105,Negatives.e106,Negatives.e107,Negatives.e108,Negatives.e109,Negatives.e110,Negatives.e111,Negatives.e112,Negatives.e113,Negatives.e114,Negatives.e115,Negatives.e116,Negatives.e117,Negatives.e118,Negatives.e119,Negatives.e120,Negatives.e121,Negatives.e122,Negatives.e123,Negatives.e124,Negatives.e125,Negatives.e126,Negatives.e127,Negatives.e128,Negatives.e129,Negatives.e130,Negatives.e131,Negatives.e132,Negatives.e133,Negatives.e134,Negatives.e135,Negatives.e136,Negatives.e137,Negatives.e138,Negatives.e139,Negatives.e140,Negatives.e141,Negatives.e142,Negatives.e143,Negatives.e144,Negatives.e145,Negatives.e146,Negatives.e147,Negatives.e148,Negatives.e149,Negatives.e150,Negatives.e151,Negatives.e152,Negatives.e153,Negatives.e154,Negatives.e155,Negatives.e156,Negatives.e157,Negatives.e158,Negatives.e159,Negatives.e160,Negatives.e161,Negatives.e162,Negatives.e163,Negatives.e164,Negatives.e165,Negatives.e166,Negatives.e167,Negatives.e168,Negatives.e169,Negatives.e170,Negatives.e171,Negatives.e172,Negatives.e173,Negatives.e174,Negatives.e175,Negatives.e176,Negatives.e177,Negatives.e178,Negatives.e179,Negatives.e180,Negatives.e181,Negatives.e182,Negatives.e183,Negatives.e184,Negatives.e185,Negatives.e186,Negatives.e187,Negatives.e188,Negatives.e189,Negatives.e190,Negatives.e191,Negatives.e192,Negatives.e193,Negatives.e194,Negatives.e195,Negatives.e196,Negatives.e197,Negatives.e198,Negatives.e199,Negatives.e200,Negatives.e201,Negatives.e202,Negatives.e203,Negatives.e204,Negatives.e205,Negatives.e206,Negatives.e207,Negatives.e208,Negatives.e209,Negatives.e210,Negatives.e211,Negatives.e212,Negatives.e213,Negatives.e214,Negatives.e215,Negatives.e216,Negatives.e217,Negatives.e218,Negatives.e219,Negatives.e220,Negatives.e221,Negatives.e222,Negatives.e223,Negatives.e224,Negatives.e225,Negatives.e226,Negatives.e227,Negatives.e228,Negatives.e229,Negatives.e230,Negatives.e231,Negatives.e232,Negatives.e233,Negatives.e234,Negatives.e235,Negatives.e236,Negatives.e237,Negatives.e238,Negatives.e239,Negatives.e240,Negatives.e241,Negatives.e242,Negatives.e243,Negatives.e244,Negatives.e245,Negatives.e246,Negatives.e247,Negatives.e248,Negatives.e249,Negatives.e250,Negatives.e251,Negatives.e252,Negatives.e253,Negatives.e254,Negatives.e255,Negatives.e256,Negatives.e257,Negatives.e258,Negatives.e259,Negatives.e260,Negatives.e261,Negatives.e262,Negatives.e263,Negatives.e264,Negatives.e265,Negatives.e266,Negatives.e267,Negatives.e268,Negatives.e269,Negatives.e270,Negatives.e271,Negatives.e272,Negatives.e273,Negatives.e274,Negatives.e275,Negatives.e276,Negatives.e277,Negatives.e278,Negatives.e279,Negatives.e280,Negatives.e281,Negatives.e282,Negatives.e283,Negatives.e284,Negatives.e285,Negatives.e286,Negatives.e287,Negatives.e288,Negatives.e289,Negatives.e290,Negatives.e291,Negatives.e292,Negatives.e293,Negatives.e294,Negatives.e295,Negatives.e296,Negatives.e297,Negatives.e298,Negatives.e299,Negatives.e300,Negatives.e301,Negatives.e302,Negatives.e303,Negatives.e304,Negatives.e305,Negatives.e306,Negatives.e307,Negatives.e308,Negatives.e309,Negatives.e310,Negatives.e311,Negatives.e312,Negatives.e313,Negatives.e314,Negatives.e315,Negatives.e316,Negatives.e317,Negatives.e318,Negatives.e319,Negatives.e320,Negatives.e321,Negatives.e322,Negatives.e323,Negatives.e324,Negatives.e325,Negatives.e326,Negatives.e327,Negatives.e328,Negatives.e329,Negatives.e330,Negatives.e331,Negatives.e332,Negatives.e333,Negatives.e334,Negatives.e335,Negatives.e336,Negatives.e337,Negatives.e338,Negatives.e339,Negatives.e340,Negatives.e341,Negatives.e342,Negatives.e343,Negatives.e344,Negatives.e345,Negatives.e346,Negatives.e347,Negatives.e348,Negatives.e349,Negatives.e350,Negatives.e351,Negatives.e352,Negatives.e353,Negatives.e354,Negatives.e355,Negatives.e356,Negatives.e357,Negatives.e358,Negatives.e359,Negatives.e360,Negatives.e361,Negatives.e362,Negatives.e363,Negatives.e364,Negatives.e365,Negatives.e366,Negatives.e367,Negatives.e368,Negatives.e369,Negatives.e370,Negatives.e371,Negatives.e372,Negatives.e373,Negatives.e374,Negatives.e375,Negatives.e376,Negatives.e377,Negatives.e378,Negatives.e379,Negatives.e380,Negatives.e381,Negatives.e382,Negatives.e383,Negatives.e384,Negatives.e385,Negatives.e386,Negatives.e387,Negatives.e388,Negatives.e389,Negatives.e390,Negatives.e391,Negatives.e392,Negatives.e393,Negatives.e394,Negatives.e395,Negatives.e396,Negatives.e397,Negatives.e398,Negatives.e399,Negatives.e400,Negatives.e401,Negatives.e402,Negatives.e403,Negatives.e404,Negatives.e405,Negatives.e406,Negatives.e407,Negatives.e408,Negatives.e409,Negatives.e410,Negatives.e411,Negatives.e412,Negatives.e413,Negatives.e414,Negatives.e415,Negatives.e416,Negatives.e417,Negatives.e418,Negatives.e419,Negatives.e420,Negatives.e421,Negatives.e422,Negatives.e423,Negatives.e424,Negatives.e425,Negatives.e426,Negatives.e427,Negatives.e428,Negatives.e429,Negatives.e430,Negatives.e431,Negatives.e432,Negatives.e433,Negatives.e434,Negatives.e435,Negatives.e436,Negatives.e437,Negatives.e438,Negatives.e439,Negatives.e440,Negatives.e441,Negatives.e442,Negatives.e443,Negatives.e444,Negatives.e445,Negatives.e446,Negatives.e447,Negatives.e448,Negatives.e449,Negatives.e450,Negatives.e451,Negatives.e452,Negatives.e453,Negatives.e454,Negatives.e455,Negatives.e456,Negatives.e457,Negatives.e458,Negatives.e459,Negatives.e460,Negatives.e461,Negatives.e462,Negatives.e463,Negatives.e464,Negatives.e465,Negatives.e466,Negatives.e467,Negatives.e468,Negatives.e469,Negatives.e470,Negatives.e471,Negatives.e472,Negatives.e473,Negatives.e474,Negatives.e475,Negatives.e476,Negatives.e477,Negatives.e478,Negatives.e479,Negatives.e480,Negatives.e481,Negatives.e482,Negatives.e483,Negatives.e484,Negatives.e485,Negatives.e486,Negatives.e487,Negatives.e488,Negatives.e489,Negatives.e490,Negatives.e491,Negatives.e492,Negatives.e493,Negatives.e494,Negatives.e495,Negatives.e496,Negatives.e497,Negatives.e498,Negatives.e499,Negatives.e500,Negatives.e501,Negatives.e502,Negatives.e503,Negatives.e504,Negatives.e505,Negatives.e506,Negatives.e507,Negatives.e508,Negatives.e509,Negatives.e510,Negatives.e511,Negatives.e512,Negatives.e513,Negatives.e514,Negatives.e515,Negatives.e516,Negatives.e517,Negatives.e518,Negatives.e519,Negatives.e520,Negatives.e521,Negatives.e522,Negatives.e523,Negatives.e524,Negatives.e525,Negatives.e526,Negatives.e527,Negatives.e528,Negatives.e529,Negatives.e530,Negatives.e531,Negatives.e532,Negatives.e533,Negatives.e534,Negatives.e535,Negatives.e536,Negatives.e537,Negatives.e538,Negatives.e539,Negatives.e540,Negatives.e541,Negatives.e542]
end Negatives
