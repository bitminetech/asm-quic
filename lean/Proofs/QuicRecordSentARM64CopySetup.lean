import Proofs.QuicRecordSentARM64Length

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def copySetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, [(.write,frameBase p + 72,8)]⟩,
   ⟨p.entry + 140, 4, []⟩]

theorem copySetup (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.header) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 124)
    (ptr : reg s 10 = a.b.slot a.x)
    (flags : reg s 22 = BitVec.ofNat 64 a.x.flags)
    (count : reg s 11 = BitVec.ofNat 64 a.x.count) :
    ∃ t, Runs a (copySetupLog a.b) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 144 ∧
      reg t 22 = BitVec.ofNat 64 a.x.flags ∧
      reg t 0 = a.b.slot a.x + 24 ∧
      reg t 1 = a.b.request + 48 ∧
      reg t 2 = a.b.length os.profile ∧
      wordAt (bytes t.mem) (a.b.length os.profile) = BitVec.ofNat 64 a.x.refBytes := by
  have g := e.geometry
  have len := g.length
  have addr := lenPos a.b os
  have allow : s.mem.canWrite (s.sp+72) 8 = true := by
    rw [c.sp,lenPos _ os]
    exact Framed.write e c.frame _ _ (.inr len.1)
  have p31 := c.atPC (off := 124) pc
  let u32 := op91006140 s
  have r31 := site31 e p31
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 := op9100c281 u32
  have r32 := site32 e p32
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,c.frame⟩
    change u32.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  let u34 := opd37ced69 u33
  have r33 := site33 e p33
  have p34 : At a u34 136 := by
    refine ⟨?_,c.live,c.frame⟩
    change u33.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := opf90027e9 u34
  have r34 := site34 e p34 (aligned_sp e c.sp) allow
  have value : reg s 11 <<< 4 = BitVec.ofNat 64 a.x.refBytes := by
    rw [count,←refWord]
  have store : u35.mem = s.mem.write64 (a.b.length os.profile)
      (BitVec.ofNat 64 a.x.refBytes) := by
    change s.mem.write64 (s.sp+72) (reg s 11 <<< 4) = _
    rw [value,c.sp,lenPos _ os]
  have frame := Framed.word e c.frame (.inr len.1) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (subvalid g.scratch len.1))
  obtain ⟨view,spill,result⟩ := lengthEffects e c.view c.spill mem
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,frame⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := op910123e2 u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,frame⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have p : u34.sp = frameBase a.b := c.sp
  have ret : s.sp + 72 = a.b.length os.profile := by rw [c.sp,lenPos _ os]
  refine ⟨u36,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p36.pc,flags,
    congrArg (· + 24) ptr,congrArg (· + 48) c.request,ret,result⟩
  have run := ((((r31.append r32).append r33).append r34).append r35)
  simp only [observe,p,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
