import Models.AsmCrypto.ARM64HMACSHA256
import Models.AsmCrypto.AES128CTRCommon
import Models.AsmCrypto.AES128CTRImage

namespace Crypto.ARM64.Imported

def permittedInstruction : Arm64.Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield ..
  | .extr .. | .b .. | .bCond .. | .cbz .. | .ret .. | .logicalShift ..
  | .addSubShift .. | .addSubExt .. | .dataProc1 .. | .ldr .. | .str ..
  | .ldp .. | .stp .. => true
  | _ => false

end Crypto.ARM64.Imported

namespace Crypto.ChaCha20.ARM64
open Crypto.ARM64.Imported

def execute (instruction : Arm64.Instr) (cpu : Arm64.State) : Arm64.State :=
  Arm64.execInstWithSvc Arm64.noSyscalls instruction cpu

end Crypto.ChaCha20.ARM64

namespace Crypto.Poly1305.ARM64
open Crypto.ARM64.Imported Crypto.Baseline

def extraScalar : Arm64.Instr → Bool
  | .addSubCarry .. | .dataProc3 .. | .condSelect .. => true
  | _ => false

def localInstruction (i : Arm64.Instr) : Bool := permittedInstruction i || extraScalar i

end Crypto.Poly1305.ARM64

namespace Crypto.Poly1305.ARM64
open Crypto.ARM64.Imported

def routineImage (bytes : List (Array UInt8)) (base : Word) : Arm64.Program :=
  Crypto.HMACSHA256.ARM64.programAt ⟨0, bytes.foldl (· ++ ·) #[]⟩ base

end Crypto.Poly1305.ARM64

namespace Crypto.AES128CTR.ARM64

def inputCount (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2 + 16#64)

def outputCapacity (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x3)

end Crypto.AES128CTR.ARM64

namespace Crypto.HMACSHA256.ARM64
open Crypto.ARM64.Imported Crypto.Baseline

structure ScopedPermissions (scope : BorrowScope) (m : Arm64.Memory) : Prop where
  read : ∀ p, (m.perm p).r = true → scope.protected p
  execute : ∀ p, (m.perm p).x = true → scope.protected p
  write : ∀ p, ((m.perm p).w && !(m.perm p).x) = true → scope.exclusive p

end Crypto.HMACSHA256.ARM64

namespace Crypto.Poly1305.ARM64
open Crypto.ARM64.Imported

inductive LinkedOperation : Arm64.Instr → Prop where
  | localStep {op : Arm64.Instr} (allowed : localInstruction op = true) : LinkedOperation op
  | call (displacement : Word) : LinkedOperation (.bl displacement)

end Crypto.Poly1305.ARM64

namespace Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage LinkedOperation)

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

def CtrRoutine.address (r : CtrRoutine) (base : BitVec 64) := base + BitVec.ofNat 64 r.offset

def CtrRoutine.program (r : CtrRoutine) (base : BitVec 64) := routineImage r.bytes (r.address base)

def CtrCodeLoaded (base : BitVec 64) (m : Arm64.Memory) : Prop := ∀ r : CtrRoutine, (r.program base).CodeLoaded m

inductive CtrNativeRun (base : BitVec 64) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : CtrNativeRun base s [] s
  | step {s t : Arm64.State} {op : Arm64.Instr} {routine : CtrRoutine} {events : List InstructionObservation}
      (allowed : LinkedOperation op) (running : s.status = .Running)
      (expected : (routine.program base).fetch s.pc = some op)
      (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
      (rest : CtrNativeRun base (execute op s) events t) :
      CtrNativeRun base s (instructionObservation op s :: events) t

end Crypto.AES128CTR.ARM64

namespace Crypto.AES128CTR.ARM64
open Crypto.HMACSHA256.ARM64 (programAt)

def literalAddress (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 literalsOffset

def literalProgram (base : BitVec 64) : Arm64.Program := programAt ⟨literalsOffset, literals⟩ (literalAddress base)

def CtrLiteralsLoaded (base : BitVec 64) (mem : Arm64.Memory) : Prop := (literalProgram base).CodeLoaded mem

end Crypto.AES128CTR.ARM64

namespace Crypto.AES128CTR.ARM64
open Crypto.Baseline (Region)

def wrapperInputRegion (s : Arm64.State) (bytes : Nat) : Region := ⟨s.readReg64 .x2, bytes⟩

def wrapperOutputRegion (s : Arm64.State) (bytes : Nat) : Region := ⟨s.readReg64 .x3, bytes⟩

end Crypto.AES128CTR.ARM64

namespace Crypto.AES128CTR.ARM64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)

def wrapperStackRegion (s : Arm64.State) : Region := stackRegion s.sp 1424

def wrapperKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 16⟩

def wrapperCounterRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 16⟩

def wrapperPayloadOffset (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2 + 8#64)

structure WrapperSuccessRegions (s : Arm64.State) (inputExtent outputExtent : Nat) : Prop where
  available : 1424 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  keyValid : (wrapperKeyRegion s).Valid
  counterValid : (wrapperCounterRegion s).Valid
  inputHeader : 24 ≤ (wrapperPayloadOffset s).toNat
  inputLength : (wrapperPayloadOffset s).toNat + (inputCount s).toNat ≤ inputExtent
  capacity : (outputCapacity s).toNat ≤ outputExtent
  stackInput : (wrapperStackRegion s).Disjoint (wrapperInputRegion s inputExtent)
  stackOutput : (wrapperStackRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  stackKey : (wrapperStackRegion s).Disjoint (wrapperKeyRegion s)
  stackCounter : (wrapperStackRegion s).Disjoint (wrapperCounterRegion s)
  outputInput : (wrapperOutputRegion s outputExtent).Disjoint (wrapperInputRegion s inputExtent)
  outputCounter : (wrapperOutputRegion s outputExtent).Disjoint (wrapperCounterRegion s)
  outputKey : (wrapperOutputRegion s outputExtent).Disjoint (wrapperKeyRegion s)
  stackRead : ∀ p, (wrapperStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperStackRegion s).Contains p → s.mem.canWrite p 1 = true
  keyRead : ∀ p, (wrapperKeyRegion s).Contains p → s.mem.canRead p 1 = true
  counterRead : ∀ p, (wrapperCounterRegion s).Contains p → s.mem.canRead p 1 = true
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canWrite p 1 = true

end Crypto.AES128CTR.ARM64
