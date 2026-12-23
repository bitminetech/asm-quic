import Models.AsmCrypto.X86HMACSHA256
import Models.AsmCrypto.AES128CTRCommon
import Models.AsmCrypto.AES128CTRImage

namespace Crypto.Keccak256.X86_64
open X86 Crypto.HMACSHA256
open Crypto.X86_64 (ByteReader byte fields immediate)

private def extra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let hasRex := first ≥ 0x40 && first ≤ 0x4f
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  if opcode == 0x0f then
    guard ((← byte bytes) == 0x85)
    return .jcc .ne (← immediate bytes 4)
  let f ← fields bytes rex
  match opcode with
  | 0x33 =>
    guard (rex ≥ 8)
    return .bin .xor .q (.reg f.r) f.rm
  | 0x80 =>
    guard (f.ext = 6 ∧ f.rm.isMem)
    return .bin .xor .b f.rm (.imm (← immediate bytes 1))
  | 0xf7 =>
    guard (rex ≥ 8 ∧ f.ext = 2)
    return .un .not .q f.rm
  | 0xc1 | 0xd1 =>
    guard (rex ≥ 8 ∧ f.ext = 0)
    let count ← if opcode == 0xd1 then pure 1 else byte bytes
    return .rot .rol .q f.rm (.imm8 (BitVec.ofNat 8 count))
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  let instr ← match HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ 0 with
    | some instr => some instr
    | none => do
      let (op, stop) ← (extra bytes).run 0
      return ⟨op, stop⟩
  return instr

end Crypto.Keccak256.X86_64

namespace Crypto.ChaCha20.X86_64
open X86 Crypto.HMACSHA256
open Crypto.X86_64 (ByteReader byte fields)

private def xmm (i : Nat) : XmmReg := XmmReg.all[i]!

private def vectorOp (bytes : Array UInt8) : ByteReader Op := do
  let mandatory ← byte bytes
  guard (mandatory = 0x66 ∨ mandatory = 0xf3)
  guard ((← byte bytes) = 0x0f)
  let opcode ← byte bytes
  let f ← fields bytes 0
  let dst := xmm f.ext
  match mandatory, opcode, f.rm with
  | 0xf3, 0x6f, .mem ea => return .vload .dqu dst ea
  | 0xf3, 0x7f, .mem ea => return .vstore .dqu ea dst
  | 0xf3, 0x7e, .mem ea => return .vmovgld .q dst ea
  | 0x66, 0x6e, .mem ea => return .vmovgld .d dst ea
  | 0x66, 0x6e, .reg src => return .vmovg true .d dst src
  | 0x66, 0x6f, .reg src => return .vmov .dqa dst (xmm src.index.val)
  | 0x66, 0xfe, .reg src => return .vbin .addd dst (xmm src.index.val)
  | 0x66, 0xef, .reg src => return .vbin .xor dst (xmm src.index.val)
  | 0x66, 0xeb, .reg src => return .vbin .or dst (xmm src.index.val)
  | 0x66, 0x70, .reg src => return .vshuf .d dst (xmm src.index.val) (BitVec.ofNat 8 (← byte bytes))
  | 0x66, 0x72, .reg r =>
    guard (f.ext = 2 ∨ f.ext = 6)
    return .vshifti (if f.ext = 6 then .sll else .srl) .w32 (xmm r.index.val)
      (BitVec.ofNat 8 (← byte bytes))
  | 0x66, 0x73, .reg r =>
    guard (f.ext = 7)
    return .vshiftdq true (xmm r.index.val) (BitVec.ofNat 8 (← byte bytes))
  | _, _, _ => failure

private def scalarOp (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let rex := if first ≥ 0x40 && first ≤ 0x4f then first - 0x40 else 0
  let opcode ← if first ≥ 0x40 && first ≤ 0x4f then byte bytes else pure first
  let f ← fields bytes rex
  match opcode with
  | 0x85 => return .bin .test (if rex ≥ 8 then .q else .d) f.rm (.reg f.r)
  | 0x32 =>
    guard (f.r == .rax && f.rm.isMem)
    return .bin .xor .b (.reg .rax) f.rm
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.Keccak256.X86_64.decodeChunk bytes then return i
  let (op, len) ← (vectorOp bytes <|> scalarOp bytes).run 0
  return ⟨op, len⟩

end Crypto.ChaCha20.X86_64

namespace Crypto.Poly1305.X86_64
open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def arithmetic (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  guard (first ≥ 0x48 ∧ first ≤ 0x4f)
  let rex := first - 0x40
  let opcode ← byte bytes
  if opcode = 0x0f then
    let second ← byte bytes
    let f ← fields bytes rex
    match second with
    | 0x45 => return .cmov .ne .q f.r f.rm
    | 0xaf => return .imulr .q f.r f.rm none
    | _ => failure
  else
    let f ← fields bytes rex
    match opcode with
    | 0x11 => return .bin .adc .q f.rm (.reg f.r)
    | 0x13 => return .bin .adc .q (.reg f.r) f.rm
    | 0x19 => return .bin .sbb .q f.rm (.reg f.r)
    | 0x6b => return .imulr .q f.r f.rm (some (← immediate bytes 1))
    | 0x83 =>
      guard (f.ext = 2)
      return .bin .adc .q f.rm (.imm (← immediate bytes 1))
    | 0xf7 =>
      if f.ext = 0 then return .bin .test .q f.rm (.imm (← immediate bytes 4))
      guard (f.ext = 4)
      return .muldiv .mul .q f.rm
    | 0xc7 =>
      guard (f.ext = 0)
      return .mov .q f.rm (.imm (← immediate bytes 4))
    | 0xc1 =>
      guard (f.ext = 5)
      return .shift .shr .q f.rm (.imm8 (BitVec.ofNat 8 (← byte bytes)))
    | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.ChaCha20.X86_64.decodeChunk bytes then return i
  if bytes[0]? = some 0x0f ∧ bytes[1]? = some 0x82 then
    let (d, len) ← (immediate bytes 4).run 2
    return ⟨.jcc .b d, len⟩
  let (op, len) ← (arithmetic bytes).run 0
  return ⟨op, len⟩

end Crypto.Poly1305.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeExtra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let rex := if 0x40 ≤ first && first ≤ 0x4f then first - 0x40 else 0
  let opcode ← if 0x40 ≤ first && first ≤ 0x4f then byte bytes else pure first
  let size : Size := if rex.testBit 3 then .q else .d
  if opcode = 0x76 then
    return .jcc .be (← immediate bytes 1)
  if opcode = 0x0f then
    let second ← byte bytes
    if second = 0x89 then return .jcc .ns (← immediate bytes 4)
    let f ← fields bytes rex
    match second with
    | 0x42 => return .cmov .b size f.r f.rm
    | 0x95 =>
      -- In the AES image the byte result is in a legacy low-byte register.
      guard (rex = 0)
      match f.rm with
      | .reg .rdx => return .setcc .ne (.reg .rdx)
      | _ => failure
    | _ => failure
  else
    let f ← fields bytes rex
    match opcode with
    | 0x23 => return .bin .and size (.reg f.r) f.rm
    | 0x29 => return .bin .sub size f.rm (.reg f.r)
    | 0x33 => return .bin .xor size (.reg f.r) f.rm
    | 0xd1 =>
      guard (f.ext = 5)
      return .shift .shr size f.rm (.imm8 1)
    | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some instruction := Crypto.Poly1305.X86_64.decodeChunk bytes then
    return instruction
  let (op, size) ← (decodeExtra bytes).run 0
  return ⟨op, size⟩

end Crypto.AES128CTR.X86_64

namespace Crypto.X86_64
open X86
open Crypto.ARM64.Imported (DataAccess)

def DataByte (access : DataAccess) (p : Val) : Prop :=
  ∃ j < access.bytes, p = access.address + BitVec.ofNat 64 j

end Crypto.X86_64

namespace Crypto.HMACSHA256.X86_64
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Baseline (Authority)

def PermittedAccesses (authority : Authority) (s : Cpu) (i : Instr) (accesses : List DataAccess) : Prop :=
  (∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ authority.executable p) ∧
  (∀ a ∈ accesses, ∀ p, DataByte a p → canonical p = true ∧
    if a.write then authority.writable p else authority.readable p)

end Crypto.HMACSHA256.X86_64

namespace Crypto.HMACSHA256.X86_64
open X86 Crypto.X86_64 Crypto.Baseline

structure ScopedAuthority (scope : BorrowScope) (a : Authority) : Prop where
  read : ∀ p, a.readable p → scope.protected p
  write : ∀ p, a.writable p → scope.exclusive p
  exec : ∀ p, a.executable p → scope.protected p

end Crypto.HMACSHA256.X86_64

namespace Crypto.Poly1305.X86_64
open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)

structure CodeAuthority (bytes : List (Array UInt8)) (base : Val) (access : Authority) : Prop where
  code : ∀ i < byteLength bytes,
    canonical (base + BitVec.ofNat 64 i) = true ∧ access.executable (base + BitVec.ofNat 64 i)
  separate : ∀ p, access.executable p → ¬access.writable p

end Crypto.Poly1305.X86_64

namespace Crypto.Poly1305.X86_64
open X86

def callerStack (s : Cpu) (bytes : Word) : Word := s.regs.get .rsp - 48#64 - bytes

end Crypto.Poly1305.X86_64

namespace Crypto.Poly1305.X86_64
open X86 Crypto.Baseline

def Readable (rights : Authority) (p : Word) : Prop := canonical p = true ∧ rights.readable p

def Writable (rights : Authority) (p : Word) : Prop := canonical p = true ∧ rights.writable p

end Crypto.Poly1305.X86_64

namespace Crypto.AES128CTR.X86_64
open X86

def canonicalSpan (base : Val) (length : Nat) : Prop :=
  ∀ offset ≤ length, canonical (base + BitVec.ofNat 64 offset) = true

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt)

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

def CtrRoutine.address (r : CtrRoutine) (base : Val) : Val := base + BitVec.ofNat 64 r.offset

def CtrRoutine.decode (r : CtrRoutine) (off : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength r.bytes) 0 r.bytes) off

def readCode (m : Mem) (p : Val) : UInt8 := UInt8.ofBitVec (m.read p)

def CtrRoutine.fetch (r : CtrRoutine) (base : Val) (s : Cpu) : Option Instr := do
  let i ← r.decode (s.rip - r.address base).toNat
  decodeChunk (fetchBytes (readCode s.mem) s.rip i.len)

def CtrCodeLoaded (base : Val) (s : Cpu) : Prop :=
  ∀ r : CtrRoutine, CodeLoaded (readCode s.mem) (r.address base) r.bytes

abbrev CtrCodeAuthority (base : Val) (authority : Authority) : Prop :=
  ∀ r : CtrRoutine, CodeAuthority r.bytes (r.address base) authority

inductive CtrLocalForm (i : Instr) : Prop where
  | scalar (shape : ScalarLeaf i)
  | call (d : Val) (shape : i = ⟨.call (.rel d), 5⟩)
  | select (shape : i = ⟨.cmov .b .q .rcx (.reg .r13), 4⟩)
  | lastRound (shape : i = ⟨.setcc .ne (.reg .rdx), 3⟩)
  | complement (r : GPR) (shape : i = ⟨.un .not .q (.reg r), 3⟩)

def ctrAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .setcc .ne (.reg .rdx false) | .un .not .q (.reg _ false) => some []
  | _ => Crypto.HMACSHA256.X86_64.localAccesses s i

inductive CtrNativeRun (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : CtrNativeRun base authority s [] s
  | step {s t : Cpu} {r : CtrRoutine} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : r.fetch base s = some i) (form : CtrLocalForm i)
      (seen : ctrAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (rest : CtrNativeRun base authority (X86.step i s) events t) :
      CtrNativeRun base authority s ((s.rip, i, data) :: events) t

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)

def codeBytes (base : Val) (p : Val) : Prop :=
  ∃ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes ∧ p = r.address base + BitVec.ofNat 64 i

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Baseline (Authority Region)
open Crypto.Poly1305.X86_64 (Readable)

def literalRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 literalsOffset, literals.size⟩

def CtrLiteralsLoaded (base : Val) (mem : Mem) : Prop :=
  ∀ i : Fin literals.size, mem.read ((literalRegion base).base + BitVec.ofNat 64 i.val) = literals[i.val].toBitVec

structure CtrLiteralsAuthority (base : Val) (a : Authority) : Prop where
  valid : (literalRegion base).Valid
  read : ∀ p, (literalRegion base).Contains p → Readable a p
  immutable : ∀ p, (literalRegion base).Contains p → ¬a.writable p

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Poly1305.X86_64 (callerStack)

def wrapperStack (s : Cpu) : Val := callerStack s 712#64

def wrapperInputCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdx + 16#64)

def wrapperOutputCapacity (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rcx)

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Baseline (Authority Region)
open Crypto.Poly1305.X86_64 (Readable Writable)

def wrapperInputRegion (s : Cpu) (bytes : Nat) : Region := ⟨s.regs.get .rdx, bytes⟩

def wrapperOutputRegion (s : Cpu) (bytes : Nat) : Region := ⟨s.regs.get .rcx, bytes⟩

def wrapperFrameRegion (s : Cpu) : Region := ⟨wrapperStack s, 768⟩

structure WrapperEntryRegions (authority : Authority) (s : Cpu) (inputExtent outputExtent : Nat) : Prop where
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  frameValid : (wrapperFrameRegion s).Valid
  inputHeader : 24 ≤ inputExtent
  outputHeader : 8 ≤ outputExtent
  inputApart : (wrapperFrameRegion s).Disjoint (wrapperInputRegion s inputExtent)
  outputApart : (wrapperFrameRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → Readable authority p
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → Readable authority p
  stackRead : ∀ p, (wrapperFrameRegion s).Contains p → Readable authority p
  stackWrite : ∀ p, (wrapperFrameRegion s).Contains p → Writable authority p

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Baseline (Region)

def expandKeyRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 16⟩

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Baseline (Region)

def ctrCounterRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 16⟩

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Baseline (Authority Region)
open Crypto.Poly1305.X86_64 (Readable Writable)

def wrapperAllocation (s : Cpu) : Region := ⟨wrapperStack s - 664#64, 1432⟩

structure WrapperSuccessRegions (base : Val) (a : Authority) (s : Cpu) (inputExtent outputExtent : Nat) : Prop where
  entry : WrapperEntryRegions a s inputExtent outputExtent
  stackValid : (wrapperAllocation s).Valid
  stackRead : ∀ p, (wrapperAllocation s).Contains p → Readable a p
  stackWrite : ∀ p, (wrapperAllocation s).Contains p → Writable a p
  keyValid : (expandKeyRegion s).Valid
  keyRead : ∀ p, (expandKeyRegion s).Contains p → Readable a p
  ctrCounterValid : (ctrCounterRegion s).Valid
  ctrCounterRead : ∀ p, (ctrCounterRegion s).Contains p → Readable a p
  inputPayload : (s.mem.readSize .q (s.regs.get .rdx + 8#64)).toNat + (wrapperInputCount s).toNat ≤ inputExtent
  outputCapacity : (wrapperOutputCapacity s).toNat ≤ outputExtent
  outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → Writable a p
  literals : CtrLiteralsAuthority base a

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86
open Crypto.Baseline (Authority)

structure WrapperCallRegions (base : Val) (a : Authority) (s : Cpu) (m n : Nat) : Prop where
  grants : WrapperSuccessRegions base a s m n
  stackInput : (wrapperAllocation s).Disjoint (wrapperInputRegion s m)
  stackOutput : (wrapperAllocation s).Disjoint (wrapperOutputRegion s n)
  stackKey : (wrapperAllocation s).Disjoint (expandKeyRegion s)
  stackCounter : (wrapperAllocation s).Disjoint (ctrCounterRegion s)
  stackLiterals : (wrapperAllocation s).Disjoint (literalRegion base)
  inputOutput : (wrapperInputRegion s m).Disjoint (wrapperOutputRegion s n)
  counterOutput : (ctrCounterRegion s).Disjoint (wrapperOutputRegion s n)
  outputLiterals : (wrapperOutputRegion s n).Disjoint (literalRegion base)

end Crypto.AES128CTR.X86_64

namespace Crypto.AES128CTR.X86_64
open X86 Crypto.Baseline

def wrapperScope (base : Val) (s : Cpu) (m n : Nat) : BorrowScope where
  shared p := (expandKeyRegion s).Contains p ∨ (ctrCounterRegion s).Contains p ∨ (wrapperInputRegion s m).Contains p ∨
    codeBytes base p ∨ (literalRegion base).Contains p
  exclusive p := (wrapperAllocation s).Contains p ∨ (wrapperOutputRegion s n).Contains p

end Crypto.AES128CTR.X86_64
