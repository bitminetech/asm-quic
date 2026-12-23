import Expected.QuicHpCoreRISCV64Entry
import Models.AsmCrypto.AES128CTRRISCV64
import Expected.QuicHpCoreRISCV64Observation

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
def slot (s : RAMMachine) (i : Nat) := offset (stack s) (8 * i)

def cpu (p : Placement) (base : Address) (t : Machine) (perm : Native.Rights) : CPU :=
  ⟨childPC base, Vector.ofFn fun i => (readGpr t (BitVec.ofNat 5 i.val)).getD 0,
    Arm64.Memory.ofFn (view p t).byteAt perm⟩

def scope (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) : Native.Scope :=
  let rights := (cpu p base t perm).mem.perm
  ⟨p,t,fun a => (rights a).r = true,
    fun a => ((rights a).w && !(rights a).x) = true,childPC base,fun i => ¬writes p s i⟩

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  platform : ∀ t, Frame s t (writes p s) → Native.Platform (scope p base s t perm)
  fetch : ∀ t, Frame s t (writes p s) → Linux.CodeFetch (scope p base s t perm) (childPC base)
  code : CtrCodeLoaded (childPC base) (cpu p base s perm).mem
  immutable : ∀ a, codeBytes (childPC base) a → ¬ writes p s (p.physical a).toNat
  literals : CtrLiteralsLoaded (childPC base) (cpu p base s perm).mem
  table : ∀ i : Fin 10, ¬writes p s (p.physical (literalAddress (childPC base) i)).toNat
  access : ∀ t, Frame s t (writes p s) →
    let c := cpu p base t perm
    c.reg 2#5 = stack s → c.reg 10#5 = key s →
    c.reg 11#5 = slot s 24 → c.reg 12#5 = slot s 14 → c.reg 13#5 = slot s 19 →
    c.mem.read64 (c.reg 12#5+8) = 24 → wrapperInputCount c = 16 → wrapperOutputCapacity c = 40 →
    WrapperCallRegions (childPC base) c 40 40 ∧ CodeExecutable (childPC base) c ∧
      ScopedPermissions (wrapperScope (childPC base) c 40 40) c.mem

end Quic.HpCore.RISCV64
