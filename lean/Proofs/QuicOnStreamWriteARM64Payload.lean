import Proofs.QuicOnStreamWriteARM64Init

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def payloadLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 172, 4, []⟩,
   ⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 180, 4, [(.write,p.request os.profile,8)]⟩,
   ⟨p.entry + 184, 4, []⟩]

theorem payload_scope (e : Loaded load a) :
    Scoped os.profile a.b (payloadLog os a.b) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.request.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_payload (e : Loaded load a) (c : Control a (initArena a) s)
    (live : Active a s) (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 172)
    (chunk : reg s 21 = BitVec.ofNat 64 a.x.chunk) (ptr : reg s 22 = chunkPtr a.b a.x) :
    ∃ t, Runs a (payloadLog os a.b) s t ∧ Control a (initArena a) t ∧ Active a t ∧
      reg t 21 = BitVec.ofNat 64 a.x.chunk ∧ wordAt (bytes t.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count) ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 188 ∧
      reg t 0 = chunkPtr a.b a.x + 16 ∧ reg t 1 = a.b.event + 32 ∧ reg t 2 = a.b.request os.profile := by
  have cell := request_cell e
  have p43 := c.atPC (off := 172) pc
  let u44 := op910042c0 s
  have r43 := site43 e p43
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  let u45 := op910082e1 u44
  have r44 := site44 e p44
  have p45 : At a u45 180 := by
    refine ⟨?_,c.live,c.frame⟩
    change u44.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have val : reg u45 24 = BitVec.ofNat 64 a.x.count := live.count
  have addr : u45.sp+80 = a.b.request os.profile := by
    change s.sp+80 = _
    rw [c.sp,request_addr]
  let u46 := opf9002bf8 u45
  have r45 := site45 e p45 (aligned_sp e c.sp) (by rw [addr]; exact c.frame.write e _ _ (.inr cell.write))
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u46) (w := BitVec.ofNat 64 a.x.count)
    (.inr cell.write) (by rw [← addr,← val];rfl)
  have p46 : At a u46 184 := by
    refine ⟨?_,c.live,frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op910143e2 u46
  have r46 := site46 e p46
  have p47 : At a u47 188 := by
    refine ⟨?_,c.live,frame⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have localEq : a.b.request os.profile = localAt a.b 80 := request_addr a.b os
  have write := mem
  rw [localEq] at write
  obtain ⟨view,spill⟩ := temp_store e c (t := u47) (d := 80)
    (by decide) (by decide) (by decide) write
  have stored : wordAt (bytes u46.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count) := by rw [mem,wordWritten]
  refine ⟨u47,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,⟨live.ptr,live.count⟩,
    chunk,stored,p47.pc,congrArg (· + 16) ptr,congrArg (· + 32) c.event,addr⟩
  have run := (((r43.append r44).append r45).append r46)
  simp only [observe,List.cons_append,List.nil_append,addr] at run
  exact run

end Quic.OnStreamWrite.ARM64
