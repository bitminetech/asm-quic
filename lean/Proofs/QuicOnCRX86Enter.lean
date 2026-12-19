import Proofs.QuicOnCRCells
import Proofs.QuicOnCRX86Apply
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.StreamFree.Registered (wordAt written wordPreserved subvalid)
open Quic.HeapAlloc.Registered (offset_in)
theorem stackSize (os : OS) : os.profile.stack = 8 := by cases os <;> rfl

theorem savedSpace (e : Loaded load a) :
    inside (a.b.scratch os.profile) (a.b.sp - 8) 8 ∧
    inside (a.b.scratch os.profile) (a.b.sp - 16) 8 ∧
    inside (a.b.stack os.profile) a.b.sp 8 ∧
    (a.b.sp - 16).toNat + 8 ≤ (a.b.sp - 8).toNat ∧
    (a.b.sp - 8).toNat + 8 ≤ a.b.sp.toNat := by
  have lo := e.geometry.below
  have eq := e.geometry.stack_nat
  simp only [writable,stackSize] at lo eq
  have s8 : (a.b.sp - 8).toNat = a.b.sp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 8 ≤ _; omega)]
    rfl
  have s16 : (a.b.sp - 16).toNat = a.b.sp.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 16 ≤ _; omega)]
    rfl
  simp only [inside,Buffers.scratch,Buffers.stack,eq,writable,stackSize,s8,s16]
  omega

theorem savedStack (_e : Loaded load a) {v : Address} (h : inside (a.b.scratch os.profile) v 8) :
    inside (a.b.stack os.profile) v 8 :=
  Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) h

theorem frameSave (e : Loaded load a) (f : Framed a s) {v w}
    (h : inside (a.b.scratch os.profile) v 8) (store : t.mem = s.mem.writeSize .q v w) :
    Framed a t := by
  apply f.extend
  rw [store]
  exact MemoryFrame.word _ _ _ (fun _ hi => .inr (offset_in e.geometry.scratch h hi))

def saved (a : Invocation os) : Bytes :=
  written (written (original a) (a.b.sp-8) a.initial.regs.rbx) (a.b.sp-16) a.initial.regs.rbp

theorem savedBytes (e : Loaded load a) : bytes (op55 (op53 a.initial)).mem = saved a := by
  obtain ⟨c8,c16,_⟩ := savedSpace e
  change bytes ((a.initial.mem.writeSize .q (a.initial.regs.rsp-8) a.initial.regs.rbx).writeSize .q
    (a.initial.regs.rsp-8-8) a.initial.regs.rbp) = _
  rw [e.stack,show a.b.sp-8-8 = a.b.sp-16 by rw [BitVec.sub_sub]; rfl,
    store8_bytes _ _ _ (subvalid e.geometry.scratch c16),
    store8_bytes _ _ _ (subvalid e.geometry.scratch c8)]
  rfl

theorem savedInput (e : Loaded load a) {v} (h : inside a.b.input v 8) :
    (op55 (op53 a.initial)).mem.readSize .q v = wordAt (original a) v := by
  obtain ⟨c8,c16,_⟩ := savedSpace e
  have sep := e.geometry.stackSep a.b.input (by simp)
  rw [read_word _ _ (subvalid e.geometry.input h), savedBytes e,saved,
    wordPreserved _ _ _ _ (apartWords sep (savedStack e c16) h),
    wordPreserved _ _ _ _ (apartWords sep (savedStack e c8) h)]

def front (b : Buffers) : List Event :=
  [⟨b.entry + 0,1,[(.write,b.sp-8,8)]⟩,⟨b.entry+1,1,[(.write,b.sp-16,8)]⟩,
   ⟨b.entry+2,4,[(.read,b.request+8,8)]⟩,⟨b.entry+6,3,[(.read,b.request,8)]⟩]

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (front a.b) a.initial t ∧ Here a .start t := by
  obtain ⟨c8,c16,_⟩ := savedSpace e
  have p0 := start e
  have r0 := site0 e p0
  let u1 := op53 a.initial
  have p1 : At a u1 1 := by
    refine ⟨?_,e.live,frameSave (w := a.initial.regs.rbx) e p0.frame c8 ?_⟩
    · change a.initial.rip + 1 = _
      rw [e.pc]; rfl
    · change a.initial.mem.writeSize .q (a.initial.regs.rsp-8) _ = _
      rw [e.stack]
  have r1 := site1 e p1
  let u2 := op55 u1
  have dec : u1.regs.rsp-8 = a.b.sp-16 := by
    change a.initial.regs.rsp-8-8 = _
    rw [e.stack,BitVec.sub_sub]; rfl
  have p2 : At a u2 2 := by
    refine ⟨?_,e.live,frameSave (w := u1.regs.rbp) e p1.frame c16 ?_⟩
    · change u1.rip + 1 = _
      rw [p1.pc,BitVec.add_assoc]; rfl
    · change u1.mem.writeSize .q (u1.regs.rsp-8) _ = _
      rw [dec]
  have r2 := site2 e p2
  let u3 := op4c8b4e08 u2
  have p3 : At a u3 6 := by
    refine ⟨?_,e.live,p2.frame⟩
    change u2.rip+4 = _
    rw [p2.pc,BitVec.add_assoc]; rfl
  have r3 := site3 e p3
  let u4 := op488b36 u3
  have p4 : At a u4 9 := by
    refine ⟨?_,e.live,p2.frame⟩
    change u3.rip+3 = _
    rw [p3.pc,BitVec.add_assoc]; rfl
  have a2 : u2.regs.rsi = a.b.request := e.request
  have a3 : u3.regs.rsi = a.b.request := e.request
  refine ⟨u4,?_,p4,⟨e.packet,e.output,rfl,dec,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · have run := r0.append (r1.append (r2.append r3))
    simpa [front,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,e.pc,p1.pc,p2.pc,p3.pc,
      e.stack,show u1.regs.rsp-8#64 = a.b.sp-16#64 from dec,a2,a3] using run
  · change u2.mem.readSize .q (u2.regs.rsi+8) = _
    rw [a2]
    exact (savedInput e e.geometry.upper).trans (a.input.stopValue e.geometry)
  · change u2.mem.readSize .q (u3.regs.rsi+0) = _
    rw [a3,show a.b.request+0 = a.b.request by simp]
    exact (savedInput e e.geometry.lo).trans a.input.firstValue

end Quic.OnCR.X86_64
