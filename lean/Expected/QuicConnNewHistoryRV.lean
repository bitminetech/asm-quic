import LeanRV64D.InstsEnd

noncomputable section
namespace Quic.ConnNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev RAMMachine := SequentialState RegisterType trivialChoiceSource

abbrev r : BitVec 5 → regidx := .Regidx

inductive Encoding
  | compressed (bits : BitVec 16)
  | base (bits : BitVec 32)

def Encoding.decode : Encoding → SailM instruction
  | .compressed bits => encdec_compressed_backwards bits
  | .base bits => encdec_backwards bits

/-- Begins after C_SENT_CAP is stored and ends before TLS allocation setup. -/
def descriptorSites : List (Encoding × instruction) :=
  [⟨.base 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨.base 0x091fb283, .LOAD (145, r 31, r 5, false, 8)⟩,
   ⟨.compressed 0x92e6, .C_ADD (r 5, r 25)⟩,
   ⟨.compressed 0x051e, .C_SLLI (7, r 10)⟩,
   ⟨.compressed 0x92aa, .C_ADD (r 5, r 10)⟩,
   ⟨.base 0x0002b023, .STORE (0, r 0, r 5, 8)⟩,
   ⟨.base 0x0002b423, .STORE (8, r 0, r 5, 8)⟩,
   ⟨.base 0x0002b823, .STORE (16, r 0, r 5, 8)⟩]

def DecodeExpected : Prop :=
  ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    ∀ i : Fin descriptorSites.length,
      descriptorSites[i.val].1.decode.run s = .ok descriptorSites[i.val].2 s

end Quic.ConnNew.RISCV64
