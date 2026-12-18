import Proofs.QuicOnStreamWriteX86Init

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def payloadLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, []⟩,
   ⟨p.entry + 192, 4, [(.read,frameBase p,8)]⟩,
   ⟨p.entry + 196, 4, []⟩,
   ⟨p.entry + 200, 5, [(.write,p.request os.profile,8)]⟩,
   ⟨p.entry + 205, 5, []⟩]

theorem payload_scope (e : Loaded load a) :
    Scoped os.profile a.b (payloadLog os a.b) := by
  have src := (temp_position e (d := 0) (by decide) (by decide)).1.read
  rw [localAt,show frameBase a.b + BitVec.ofNat 64 0 = frameBase a.b by bv_omega] at src
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr src)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.request.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 205) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_payload (e : Loaded load a) (c : Control a (initArena a) s)
    (live : Active a s) (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 188)
    (chunk : s.regs.r12 = BitVec.ofNat 64 a.x.chunk) (ptr : s.regs.rax = chunkPtr a.b a.x) :
    ∃ t, Runs a (payloadLog os a.b) s t ∧ Control a (initArena a) t ∧ Active a t ∧
      t.regs.r12 = BitVec.ofNat 64 a.x.chunk ∧ wordAt (bytes t.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count) ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 210 ∧
      t.regs.rdi = chunkPtr a.b a.x + 16 ∧ t.regs.rsi = a.b.event + 32 ∧ t.regs.rdx = a.b.request os.profile := by
  have cell := request_cell e
  have p45 := c.atPC (off := 188) pc
  let u46 := op488d7810 s
  have r45 := site45 e p45
  have p46 : At a u46 192 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op488b3424 u46
  have r46 := site46 e p46
  have p47 : At a u47 196 := by
    refine ⟨?_,c.live,c.frame⟩
    change u46.rip + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := op4883c620 u47
  have r47 := site47 e p47
  have p48 : At a u48 200 := by
    refine ⟨?_,c.live,c.frame⟩
    change u47.rip + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have val : u48.regs.rbx = BitVec.ofNat 64 a.x.count := live.count
  have addr : u48.regs.rsp+16 = a.b.request os.profile := by
    change s.regs.rsp+16 = _
    rw [c.sp,request_addr]
  let u49 := op48895c2410 u48
  have r48 := site48 e p48
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u49) (w := BitVec.ofNat 64 a.x.count)
    (.inr cell.write) (by rw [← addr,← val];rfl)
  have p49 : At a u49 205 := by
    refine ⟨?_,c.live,frame⟩
    change u48.rip + 5 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 := op488d542410 u49
  have r49 := site49 e p49
  have p50 : At a u50 210 := by
    refine ⟨?_,c.live,frame⟩
    change u49.rip + 5 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have sr : u46.regs.rsp = frameBase a.b := c.sp
  have src : u47.regs.rsi = a.b.event := by
    have fit := (temp_position e (d := 0) (by decide) (by decide)).1.fit
    rw [localAt,show frameBase a.b + BitVec.ofNat 64 0 = frameBase a.b by bv_omega] at fit
    change s.mem.readSize .q (u46.regs.rsp+0) = _
    rw [sr,show frameBase a.b + 0 = frameBase a.b by bv_omega,read_word _ _ fit]
    exact c.event
  have localEq : a.b.request os.profile = localAt a.b 16 := request_addr a.b os
  have write := mem
  rw [localEq] at write
  obtain ⟨view,spill,event⟩ := temp_store e c (t := u50) (d := 16)
    (by decide) (by decide) (by decide) write
  have stored : wordAt (bytes u49.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count) := by rw [mem,wordWritten]
  refine ⟨u50,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,event⟩,⟨live.ptr,live.count⟩,
    chunk,stored,p50.pc,congrArg (· + 16) ptr,congrArg (· + 32) src,addr⟩
  have run := ((((r45.append r46).append r47).append r48).append r49)
  simp only [observe,List.cons_append,List.nil_append,p45.pc,p46.pc,p47.pc,p48.pc,p49.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,sr,addr,show frameBase a.b + 0 = frameBase a.b by bv_omega,show u48.regs.rsp + 0 = u48.regs.rsp by bv_omega] at run
  exact run

end Quic.OnStreamWrite.X86_64
