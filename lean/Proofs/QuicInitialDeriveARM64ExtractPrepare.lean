import Proofs.QuicInitialDeriveARM64ExtractResources
import Proofs.QuicInitialDeriveReference

namespace Quic.InitialDerive.ARM64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : Arm64.State}
variable {salt ikm : List UInt8}

structure Prepared (base low dst : BitVec 64) (s : Arm64.State) (salt ikm : List UInt8) : Prop where
  area : Area base low dst
  access : AccessOK low dst s.mem
  live : s.status = .Running
  code : (extractProgram base).CodeLoaded s.mem
  bodies : EntryCode base s
  pc : s.pc = routineAddress base extract
  sp : s.sp = atByte low 816
  key : (s.readReg64 .x0) = atByte low 816
  message : (s.readReg64 .x1) = atByte low 864
  scratch : (s.readReg64 .x2) = atByte low 976
  output : (s.readReg64 .x3) = dst
  first : salt.length ≤ 20
  second : ikm.length ≤ 20
  saltAt : EncodedByteList s.mem (atByte low 816) (block salt)
  ikmAt : EncodedByteList s.mem (atByte low 864) (block ikm)
  size : s.mem.read64 (atByte low 976) = 128

namespace Prepared

variable (p : Prepared base low dst s salt ikm)
include p

theorem push : extractStack s = atByte low 800 := by
  rw [extractStack,p.sp,atByte,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem frame : extractFrame s = slice low 800 16 := by
  rw [extractFrame,p.push]; rfl

theorem args : HmacArgs low dst (extractCallee base s) := by
  exact ⟨p.push,
    (extractCallee_reg base s 0#5 (by decide) (by decide)).trans p.key,
    (extractCallee_reg base s 1#5 (by decide) (by decide)).trans p.message,
    (extractCallee_reg base s 2#5 (by decide) (by decide)).trans p.scratch,
    (extractCallee_reg base s 3#5 (by decide) (by decide)).trans p.output⟩

theorem unchanged (a : BitVec 64) (off : ¬ (slice low 800 16).Contains a) :
    (extractCallee base s).mem.cells a = s.mem.cells a := by
  apply extractSaved_frame (s:=s)
  · rw [p.frame]; exact p.area.stack.valid (by decide) (by decide)
  · rw [p.frame]; exact off

theorem preserved {j : Nat} (start : 816 ≤ j) (bound : j+48 ≤ 1216)
    {x : List UInt8} (ok : x.length ≤ 20) (stored : EncodedByteList s.mem (atByte low j) (block x)) :
    EncodedByteList (extractCallee base s).mem (atByte low j) (block x) := by
  have away : (slice low 800 16).Disjoint (slice low j 48) :=
    p.area.stack.disjoint (by decide) (by omega) (by omega)
  exact stored.preserved (layout ok) (extent:=48) (Nat.le_refl _)
    (p.area.stack.valid (i:=j) (by omega) bound)
    (fun a h => p.unchanged a fun hit => away a ⟨hit,h⟩)

theorem capacity : (extractCallee base s).mem.read64 (atByte low 976) = 128 := by
  rw [← p.size]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  apply p.unchanged
  have away : (slice low 800 16).Disjoint (slice low 976 8) :=
    p.area.stack.disjoint (by decide) (by decide) (by decide)
  exact fun hit => away _ ⟨hit,caller_region_contains_offset _ (p.area.stack.valid
    (i:=976) (j:=8) (by decide) (by decide)) _ i.isLt⟩

theorem slot (i : Nat) (fits : i+8 ≤ 16) :
    s.mem.canRead (extractStack s + BitVec.ofNat 64 i) 8 = true ∧
    s.mem.canWrite (extractStack s + BitVec.ofNat 64 i) 8 = true := by
  have g := p.area.stack
  have v : (extractFrame s).Valid := by rw [p.frame];exact g.valid (by decide) (by decide)
  have hit (a) (h : (extractFrame s).Contains a) : within low 1104 a := by
    rw [p.frame] at h
    exact g.sub (by decide) (by decide) a h
  exact ⟨caller_region_read _ _ v (fun a h => p.access.read a (hit a h)) i 8 fits,
    caller_region_write _ _ v (fun a h => p.access.write a (hit a h)) i 8 fits⟩

theorem firstWord :
    s.mem.canRead (extractStack s) 8 = true ∧ s.mem.canWrite (extractStack s) 8 = true := by
  simpa using p.slot 0 (by decide)

theorem childCode : EntryCode base (extractCallee base s) := by
  have keep (prog : Arm64.Program) (h : prog.CodeLoaded s.mem) :
      prog.CodeLoaded (extractCallee base s).mem := by
    apply codeLoaded_writeSized (codeLoaded_writeSized h .X64 _ _ p.firstWord.2) .X64
    rw [canWrite_writeSized]
    exact (p.slot 8 (by decide)).2
  exact ⟨keep _ p.bodies.entry,keep _ p.bodies.key,keep _ p.bodies.finish,keep _ p.bodies.sha⟩

theorem childAccess : AccessOK low dst (extractCallee base s).mem := by
  change AccessOK low dst (extractSaved s)
  unfold extractSaved
  refine ⟨fun a ha => canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (p.access.read a ha)),
    fun a ha => ?_,fun a ha => ?_⟩
  · rw [canWrite_write64,canWrite_write64]; exact p.access.write a ha
  · rw [canWrite_write64,canWrite_write64]; exact p.access.output a ha

end Prepared

end Quic.InitialDerive.ARM64.Extract
