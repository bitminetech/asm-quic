import Proofs.QuicInitialDeriveRISCV64ExtractResources
import Proofs.QuicInitialDeriveReference

namespace Quic.InitialDerive.RISCV64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.RISCV64
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : CPU}
variable {salt ikm : List UInt8}

structure Prepared (base low dst : BitVec 64) (s : CPU) (salt ikm : List UInt8) : Prop where
  area : Area base low dst
  access : AccessOK low dst s.mem
  code : RoutineGrant base extract s.mem
  entryCode : RoutineGrant base entry s.mem
  keyCode : RoutineGrant base Crypto.HMACSHA256.RISCV64.key s.mem
  finishCode : RoutineGrant base finish s.mem
  hashCode : ShaCode (shaAddress base) s.mem
  link : (s.reg 1#5).toNat % 2 = 0
  pc : s.pc = routineAddress base extract
  sp : (s.reg 2#5) = atByte low 912
  key : (s.reg 10#5) = atByte low 1024
  message : (s.reg 11#5) = atByte low 1072
  scratch : (s.reg 12#5) = atByte low 1184
  output : (s.reg 13#5) = dst
  first : salt.length ≤ 20
  second : ikm.length ≤ 20
  saltAt : EncodedByteList s.mem (atByte low 1024) (block salt)
  ikmAt : EncodedByteList s.mem (atByte low 1072) (block ikm)
  size : s.mem.read64 (atByte low 1184) = 128

namespace Prepared

variable (p : Prepared base low dst s salt ikm)
include p

theorem push : extractStack s = atByte low 896 := by
  rw [extractStack,p.sp,atByte,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem frame : extractFrame s = slice low 896 16 := by
  rw [extractFrame,p.push]; rfl

theorem args : HmacArgs low dst (extractCallee base s) := by
  exact ⟨(extractCallee_sp base s).trans p.push,
    (extractCallee_reg base s 10#5 (by decide) (by decide) (by decide)).trans p.key,
    (extractCallee_reg base s 11#5 (by decide) (by decide) (by decide)).trans p.message,
    (extractCallee_reg base s 12#5 (by decide) (by decide) (by decide)).trans p.scratch,
    (extractCallee_reg base s 13#5 (by decide) (by decide) (by decide)).trans p.output⟩

theorem unchanged (a : BitVec 64) (off : ¬ (slice low 896 16).Contains a) :
    (extractCallee base s).mem.cells a = s.mem.cells a := by
  apply extractSaved_frame (base:=base) (s:=s)
  · rw [p.frame]; exact p.area.stack.valid (by decide) (by decide)
  · rw [p.frame]; exact off

theorem preserved {j : Nat} (start : 912 ≤ j) (bound : j+48 ≤ 1328)
    {x : List UInt8} (ok : x.length ≤ 20) (stored : EncodedByteList s.mem (atByte low j) (block x)) :
    EncodedByteList (extractCallee base s).mem (atByte low j) (block x) := by
  have away : (slice low 896 16).Disjoint (slice low j 48) :=
    p.area.stack.disjoint (by decide) (by omega) (by omega)
  exact stored.preserved (layout ok) (extent:=48) (Nat.le_refl _)
    (p.area.stack.valid (i:=j) (by omega) bound)
    (fun a h => p.unchanged a fun hit => away a ⟨hit,h⟩)

theorem capacity : (extractCallee base s).mem.read64 (atByte low 1184) = 128 := by
  rw [← p.size]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  apply p.unchanged
  have away : (slice low 896 16).Disjoint (slice low 1184 8) :=
    p.area.stack.disjoint (by decide) (by decide) (by decide)
  exact fun hit => away _ ⟨hit,caller_region_contains_offset _ (p.area.stack.valid
    (i:=1184) (j:=8) (by decide) (by decide)) _ i.isLt⟩

theorem slot (i : Nat) (fits : i+8 ≤ 16) :
    s.mem.canRead (extractStack s + BitVec.ofNat 64 i) 8 = true ∧
    s.mem.canWrite (extractStack s + BitVec.ofNat 64 i) 8 = true := by
  have g := p.area.stack
  have v : (extractFrame s).Valid := by rw [p.frame];exact g.valid (by decide) (by decide)
  have hit (a) (h : (extractFrame s).Contains a) : within low 1312 a := by
    rw [p.frame] at h
    exact g.sub (by decide) (by decide) a h
  exact ⟨caller_region_read _ _ v (fun a h => p.access.read a (hit a h)) i 8 fits,
    caller_region_write _ _ v (fun a h => p.access.write a (hit a h)) i 8 fits⟩

theorem firstWord :
    s.mem.canRead (extractStack s) 8 = true ∧ s.mem.canWrite (extractStack s) 8 = true := by
  simpa using p.slot 0 (by decide)

theorem enter : ProgramExecution base s (runOpsEvents extractEntryCode s) (extractCallee base s) := by
  apply extract_prefix_fetched base s p.pc p.code _ p.firstWord.2
  rw [p.push]; exact p.area.stack.mod8 (by decide) (by decide)

theorem childAccess : AccessOK low dst (extractCallee base s).mem :=
  ⟨fun a ha => (p.enter.permissions a 1).2 (p.access.read a ha),
   fun a ha => (p.enter.permissions a 1).1.trans (p.access.write a ha),
   fun a ha => (p.enter.permissions a 1).1.trans (p.access.output a ha)⟩

end Prepared

end Quic.InitialDerive.RISCV64.Extract
