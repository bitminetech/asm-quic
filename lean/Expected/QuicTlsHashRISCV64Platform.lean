import Models.AsmCrypto.RISCV64SHA256Image
import Expected.QuicTlsHashRISCV64Trace
import Models.AsmCrypto.RISCV64SailStep

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

def patchBytes (p : Placement) (m : Machine) (xs : List (Nat × BitVec 8)) : Machine :=
  xs.foldl (fun state (a,v) => patchRAM state (p.physical (BitVec.ofNat 64 a)) v) m

structure Grant (p : Placement) (m : Machine) (a : Addr) (n : Nat) : Prop where
  trans : (Quic.RVPlatform.translateAddr (.Virtaddr a) (.Store .Data)).run m =
    .ok (.Ok (.Physaddr (p.physical a),.PBMT_PMA,())) m
  contiguous : ∀ i < n, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  fits : (p.physical a).toNat + n ≤ 2^64
  permit : (mem_write_ea (.Physaddr (p.physical a)) n (.Store .Data) .PBMT_PMA false false false).run m =
    .ok (.Ok ()) m
  data : ∀ v : BitVec (8*n), (Quic.RVPlatform.mem_write_value (.Physaddr (p.physical a)) n v
    (.Store .Data) .PBMT_PMA false false false).run m = .ok (.Ok true) (patchBytes p m (storeBytes a v))

structure Profile (m : Machine) : Prop where
  misa : m.regs.get? .misa = some 0x800000000014112d
  user : m.regs.get? .cur_privilege = some .User
  mask : m.regs.get? .mseccfg = some 0
  status : ∃ st, m.regs.get? .mstatus = some st ∧ _get_Mstatus_MPRV st = 0#1
  translation : ∃ mode, (translationMode .User).run m = .ok mode m
  noLandingPads : (Quic.RVPlatform.currentlyEnabled .Ext_Zicfilp).run m = .ok false m

structure Scope where
  mapping : Placement
  initial : Machine
  read : Addr → Prop
  write : Addr → Prop
  code : Addr
  outside : Nat → Prop

/-- A store may replace a resident byte or allocate a new one. Sail raises
OutOfMemoryRange on missing bytes, so access grants range over states
that retain every byte backed at entry. -/
structure Resident (m u : Machine) : Prop extends IntegerFrame m u where
  retains : RetainsRAM m u

def Scope.live (q : Scope) (m : Machine) : Prop :=
  Resident q.initial m ∧ ∀ i, q.outside i → m.mem[i]? = q.initial.mem[i]?

def Span (f : Addr → Prop) (a : Addr) (n : Nat) : Prop :=
  ∀ i < n, f (a + BitVec.ofNat 64 i)

/-- A stable ordinary-RAM transaction for this Linux invocation. The grants
apply to aligned virtual addresses in the specified regions and arbitrary
values stored there. The Sail handlers compute the operands and effects. -/
structure Platform (q : Scope) : Prop where
  noLandingPads : ∀ t, SystemRegistersAgree q.initial t →
    (Quic.RVPlatform.currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  injective : ∀ a b, q.write a → q.mapping.physical a = q.mapping.physical b → a = b
  writable : ∀ a, q.write a → ¬ q.outside (q.mapping.physical a).toNat
  profile : ∀ m, q.live m → Profile m
  fetch : ∀ m, q.live m → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ Crypto.RISCV64.image.size →
    (q.code + BitVec.ofNat 64 i).toNat % n = 0 →
    OrdinaryRead (view q.mapping m) m (q.code + BitVec.ofNat 64 i) n (.InstructionFetch ())
  load : ∀ m, q.live m → ∀ a (w : Width), a.toNat % w.bytes = 0 → Span q.read a w.bytes →
    OrdinaryRead (view q.mapping m) m a w.bytes (.Load .Data) ∧
    (Quic.RVPlatform.transform_effective_address (.Virtaddr a) (.Load .Data)).run m =
      .ok (.Virtaddr a) m
  store : ∀ m, q.live m → ∀ a (w : Width), a.toNat % w.bytes = 0 → Span q.write a w.bytes →
    Grant q.mapping m a w.bytes ∧
    (Quic.RVPlatform.transform_effective_address (.Virtaddr a) (.Store .Data)).run m =
      .ok (.Virtaddr a) m

def GrantAt (q : Scope) : Access → Prop
  | .fetch .. => True
  | .read a w => Span q.read a w.bytes
  | .write a w => Span q.write a w.bytes

end Quic.TlsHash.RISCV64.Native
