import Models.AsmCrypto.RISCV64HMACSHA256
import Models.AsmCrypto.HKDFSHA256Image
import Models.AsmCrypto.AES128CTRCommon
import Models.AsmCrypto.AES128CTRImage

namespace Crypto.HMACSHA256.RISCV64
open Crypto.RISCV64

def Op.accesses (op : Op) (s : CPU) : List Access :=
  let data := match op with
    | .scalar i => i.op.accesses s
    | _ => []
  .fetch s.pc op.width :: data

end Crypto.HMACSHA256.RISCV64

namespace Crypto.HMACSHA256.RISCV64
open Crypto.RISCV64
open Crypto.Baseline (BorrowScope)

structure ScopedPermissions (scope : BorrowScope) (m : Memory) : Prop where
  read : ∀ p, (m.perm p).r = true → scope.protected p
  exec : ∀ p, (m.perm p).x = true → scope.protected p
  write : ∀ p, ((m.perm p).w && !(m.perm p).x) = true → scope.exclusive p

end Crypto.HMACSHA256.RISCV64

namespace Crypto.ChaCha20.RISCV64
open Crypto.HMACSHA256
open Crypto.RISCV64 (Reg)

inductive Op where
  | core (instruction : HMACSHA256.RISCV64.Op)
  | addImmediateWord (dst src : Reg) (imm : BitVec 32) (width : Nat)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .addImmediateWord _ _ _ width => width

end Crypto.ChaCha20.RISCV64

namespace Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (Reg)

inductive Op where
  | core (op : Crypto.ChaCha20.RISCV64.Op)
  | mul (high : Bool) (dst lhs rhs : Reg)
  | sltu (dst lhs rhs : Reg)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .mul .. | .sltu .. => 4

end Crypto.Poly1305.RISCV64

namespace Crypto.ChaCha20.RISCV64
open Crypto.RISCV64 (CPU Access)

def Op.accesses (op : Op) (s : CPU) : List Access :=
  match op with
  | .core instruction => instruction.accesses s
  | .addImmediateWord .. => [.fetch s.pc op.width]

end Crypto.ChaCha20.RISCV64

namespace Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Access)

def Op.accesses (op : Op) (s : CPU) : List Access :=
  match op with
  | .core instruction => instruction.accesses s
  | .mul .. | .sltu .. => [.fetch s.pc op.width]

end Crypto.Poly1305.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (Addr Reg CPU Access)

inductive Op where
  | core (op : Crypto.Poly1305.RISCV64.Op)
  | loadUnsignedWord (dst base : Reg) (offset : Addr)
  | setIfZero (dst src : Reg)
  | xorImmediate (dst src : Reg) (imm : Addr)
  | branchNonnegative (src : Reg) (displacement : Addr)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | _ => 4

def Op.accesses : Op → CPU → List Access
  | .core op, s => op.accesses s
  | .loadUnsignedWord _ b off, s => [.fetch s.pc 4, .read (s.reg b + off) .word]
  | _, s => [.fetch s.pc 4]

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.Keccak256 (CodeLoaded byteLength)

inductive CtrRoutine
  | wrapper | expand | xor | encrypt | bitslice | sbox | mix
  deriving DecidableEq

def CtrRoutine.offset : CtrRoutine → Nat
  | .wrapper => ctrOffset
  | .expand => expandOffset
  | .xor => ctrXorOffset
  | .encrypt => encrypt4Offset
  | .bitslice => bitsliceOffset
  | .sbox => sboxOffset
  | .mix => mixOffset

def CtrRoutine.bytes : CtrRoutine → List (Array UInt8)
  | .wrapper => ctrInstructions
  | .expand => expandInstructions
  | .xor => ctrXorInstructions
  | .encrypt => encrypt4Instructions
  | .bitslice => bitsliceInstructions
  | .sbox => sboxInstructions
  | .mix => mixInstructions

def CtrRoutine.address (r : CtrRoutine) (base : Addr) : Addr := base + BitVec.ofNat 64 r.offset

def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

structure CtrCodeLoaded (base : Addr) (m : Crypto.RISCV64.Memory) : Prop where
  bytes : ∀ r : CtrRoutine, CodeLoaded (readCode m) (r.address base) r.bytes
  readOnly : ∀ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes →
    let p := m.perm (r.address base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.Baseline
open Crypto.Keccak256 (byteLength)

def codeBytes (base : BitVec 64) (p : BitVec 64) : Prop :=
  ∃ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes + 2 ∧ p = r.address base + BitVec.ofNat 64 i

end Crypto.AES128CTR.RISCV64

namespace Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Keccak256 (byteLength)

structure CodeGrants (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Prop where
  align : base.toNat % 2 = 0
  executable : s.mem.canExec base (byteLength bytes) = true

end Crypto.Poly1305.RISCV64

namespace Crypto.AES128CTR.RISCV64

def literalAddress (base : BitVec 64) (i : Fin 10) : BitVec 64 :=
  base + BitVec.ofNat 64 literalsOffset + BitVec.ofNat 64 i.val

structure CtrLiteralsLoaded (base : BitVec 64) (mem : Arm64.Memory) : Prop where
  bytes : ∀ i : Fin 10, mem.read8 (literalAddress base i) = literals[i.val].toBitVec
  immutable : ∀ i : Fin 10, ((mem.perm (literalAddress base i)).w && !(mem.perm (literalAddress base i)).x) = false

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)

def wrapperInputCount (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 12#5 + 16#64)

def wrapperOutputCapacity (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 13#5)

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (CodeGrants)

abbrev CodeExecutable (base : Addr) (s : CPU) : Prop :=
  ∀ r : CtrRoutine, CodeGrants r.bytes (r.address base) s

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)

def wrapperInputRegion (s : CPU) (bytes : Nat) : Region := ⟨s.reg 12#5, bytes⟩

def wrapperOutputRegion (s : CPU) (bytes : Nat) : Region := ⟨s.reg 13#5, bytes⟩

def wrapperFrameRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 816

structure WrapperEntryRegions (s : CPU) (inputExtent outputExtent : Nat) : Prop where
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  inputHeader : 24 ≤ inputExtent
  outputHeader : 8 ≤ outputExtent
  inputAligned : (s.reg 12#5).toNat % 8 = 0
  outputAligned : (s.reg 13#5).toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackAvailable : 816 ≤ (s.reg 2#5).toNat
  inputApart : (wrapperFrameRegion s).Disjoint (wrapperInputRegion s inputExtent)
  outputApart : (wrapperFrameRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (wrapperFrameRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperFrameRegion s).Contains p → s.mem.canWrite p 1 = true

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)

def wrapperSource (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 12#5 + 8#64) + s.reg 12#5

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)

def expandInputRegion (s : CPU) : Region := ⟨s.reg 10#5, 16⟩

def constantRegion (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 literalsOffset, 10⟩

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)

def ctrCounterRegion (s : CPU) : Region := ⟨s.reg 11#5, 16⟩

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)

def wrapperAllocation (s : CPU) : Region := stackRegion (s.reg 2#5) 1488

structure WrapperExpandRegions (base : BitVec 64) (s : CPU) : Prop where
  available : 1488 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  stackRead : ∀ p, (wrapperAllocation s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperAllocation s).Contains p → s.mem.canWrite p 1 = true
  keyValid : (expandInputRegion s).Valid
  keyAligned : (s.reg 10#5).toNat % 8 = 0
  keyRead : ∀ p, (expandInputRegion s).Contains p → s.mem.canRead p 1 = true
  constValid : (constantRegion base).Valid
  constRead : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true

structure WrapperXorRegions (s : CPU) (inputExtent : Nat) : Prop where
  counterValid : (ctrCounterRegion s).Valid
  counterRead : ∀ p, (ctrCounterRegion s).Contains p → s.mem.canRead p 1 = true
  sourceAligned : (wrapperSource s).toNat % 8 = 0
  inputPayload : (s.mem.read64 (s.reg 12#5 + 8#64)).toNat + (wrapperInputCount s).toNat ≤ inputExtent

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.RISCV64 (CPU)

structure WrapperCallRegions (base : BitVec 64) (s : CPU) (inputExtent outputExtent : Nat) : Prop where
  entry : WrapperEntryRegions s inputExtent outputExtent
  expand : WrapperExpandRegions base s
  xor : WrapperXorRegions s inputExtent
  capacity : (wrapperOutputCapacity s).toNat ≤ outputExtent
  outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canWrite p 1 = true
  stackInput : (wrapperAllocation s).Disjoint (wrapperInputRegion s inputExtent)
  stackOutput : (wrapperAllocation s).Disjoint (wrapperOutputRegion s outputExtent)
  stackKey : (wrapperAllocation s).Disjoint (expandInputRegion s)
  stackCounter : (wrapperAllocation s).Disjoint (ctrCounterRegion s)
  stackConstants : (wrapperAllocation s).Disjoint (constantRegion base)
  inputOutput : (wrapperInputRegion s inputExtent).Disjoint (wrapperOutputRegion s outputExtent)
  counterOutput : (ctrCounterRegion s).Disjoint (wrapperOutputRegion s outputExtent)

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU)

def wrapperScope (base : BitVec 64) (s : CPU) (m n : Nat) : BorrowScope where
  shared p := (expandInputRegion s).Contains p ∨ (ctrCounterRegion s).Contains p ∨ (wrapperInputRegion s m).Contains p ∨
    codeBytes base p ∨ (constantRegion base).Contains p
  exclusive p := (wrapperAllocation s).Contains p ∨ (wrapperOutputRegion s n).Contains p

end Crypto.AES128CTR.RISCV64
