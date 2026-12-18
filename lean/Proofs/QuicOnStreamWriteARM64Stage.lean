import Proofs.QuicOnStreamWriteARM64Temporary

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

structure Active (a : Invocation os) (s : State) : Prop where
  ptr : reg s 20 = streamPtr a.b a.x
  count : reg s 24 = BitVec.ofNat 64 a.x.count

theorem amount (n : Nat) : BitVec.ofNat 64 n + 16 = BitVec.ofNat 64 (16+n) := by
  rw [Nat.add_comm,BitVec.ofNat_add]
  rfl

def stageLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 128, 4, [(.write,p.request os.profile,8)]⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩]

theorem stage_scope (e : Loaded load a) :
    Scoped os.profile a.b (stageLog os a.b) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.request.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_request (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 124) (live : Live a s) (word : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog os a.b) s t ∧ Control a (original a) t ∧ Active a t ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
      wordAt (bytes t.mem) (a.b.request os.profile) = BitVec.ofNat 64 (16 + a.x.count) ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 144 ∧
      reg t 0 = a.b.state ∧ reg t 1 = a.b.request os.profile ∧ reg t 2 = a.b.output os.profile := by
  have cell := request_cell e
  have p31 := c.atPC (off := 124) pc
  let u32 := op91004300 s
  have r31 := site31 e p31
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have value : reg u32 0 = BitVec.ofNat 64 (16 + a.x.count) :=
    (congrArg (· + 16) live.count).trans (amount _)
  have addr : u32.sp+80 = a.b.request os.profile := by
    change s.sp+80 = _
    rw [c.sp,request_addr]
  let u33 := opf9002be0 u32
  have r32 := site32 e p32 (aligned_sp e c.sp) (by rw [addr]; exact c.frame.write e _ _ (.inr cell.write))
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u33) (w := BitVec.ofNat 64 (16 + a.x.count))
    (.inr cell.write) (by rw [← addr,← value];rfl)
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,frame⟩
    change u32.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  let u34 := opaa1303e0 u33
  have r33 := site33 e p33
  have p34 : At a u34 136 := by
    refine ⟨?_,c.live,frame⟩
    change u33.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := op910143e1 u34
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,frame⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := op910163e2 u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,frame⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view,spill,held,amt⟩ := request_store e c (t := u36) word mem
  refine ⟨u36,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,⟨live.ptr,live.count⟩,
    held,amt,p36.pc,c.state,addr,?_⟩
  case refine_2 =>
    change s.sp+88 = _
    rw [c.sp,output_addr]
  have run := ((((r31.append r32).append r33).append r34).append r35)
  simp only [observe,List.cons_append,List.nil_append,addr] at run
  exact run

end Quic.OnStreamWrite.ARM64
