import Expected.QuicHpCoreX86Entry
import Models.AsmCrypto.AES128CTRX86

namespace Quic.HpCore.X86_64
open X86 Crypto.X86_64
open Quic.HkdfExtract (atByte)
open Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Baseline (Authority)
def spot (s : Cpu) (k : Nat) := atByte (bottom s) k
def staging (s : Cpu) := s.regs.rsp-184

structure Grants (os : OS) (base : Val) (s : Cpu) (a : Authority) : Prop where
  address : canonical (childPC os base) = true
  image : canonicalSpan (childPC os base) (literalsOffset + literals.size)
  code : CtrCodeLoaded (childPC os base) s
  codeRights : CtrCodeAuthority (childPC os base) a
  immutable : ∀ p, codeBytes (childPC os base) p → stackFree s p
  literals : CtrLiteralsLoaded (childPC os base) s.mem
  table : ∀ i : Fin Crypto.AES128CTR.X86_64.literals.size, stackFree s
    ((literalRegion (childPC os base)).base + BitVec.ofNat 64 i.val)
  access : ∀ c : Cpu, c.regs.rsp = spot s 1424 → c.regs.rdi = s.regs.rdi →
    c.regs.rsi = staging s+112 → c.regs.rdx = staging s+32 → c.regs.rcx = staging s+72 →
    c.mem.readSize .q (c.regs.rdx+8) = 24 → wrapperInputCount c = 16 → wrapperOutputCapacity c = 40 →
    WrapperCallRegions (childPC os base) a c 40 40 ∧ ScopedAuthority (wrapperScope (childPC os base) c 40 40) a

end Quic.HpCore.X86_64
