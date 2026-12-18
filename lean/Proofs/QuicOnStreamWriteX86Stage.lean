import Proofs.QuicOnStreamWriteX86Temporary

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

structure Active (a : Invocation os) (s : Cpu) : Prop where
  ptr : s.regs.rbp = streamPtr a.b a.x
  count : s.regs.rbx = BitVec.ofNat 64 a.x.count

theorem amount (n : Nat) : BitVec.ofNat 64 n + 16 = BitVec.ofNat 64 (16+n) := by
  rw [Nat.add_comm,BitVec.ofNat_add]
  rfl

def stageLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 5, [(.write,p.request os.profile,8)]⟩,
   ⟨p.entry + 141, 3, []⟩,
   ⟨p.entry + 144, 5, []⟩,
   ⟨p.entry + 149, 5, []⟩]

theorem stage_scope (e : Loaded load a) :
    Scoped os.profile a.b (stageLog os a.b) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.request.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 141) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 149) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_request (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 132) (live : Live a s) (word : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog os a.b) s t ∧ Control a (original a) t ∧ Active a t ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
      wordAt (bytes t.mem) (a.b.request os.profile) = BitVec.ofNat 64 (16 + a.x.count) ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 154 ∧
      t.regs.rdi = a.b.state ∧ t.regs.rsi = a.b.request os.profile ∧ t.regs.rdx = a.b.output os.profile := by
  have cell := request_cell e
  have p32 := c.atPC (off := 132) pc
  let u33 := op488d7810 s
  have r32 := site32 e p32
  have p33 : At a u33 136 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have value : u33.regs.rdi = BitVec.ofNat 64 (16 + a.x.count) :=
    (congrArg (· + 16) live.arg).trans (amount _)
  have addr : u33.regs.rsp+16 = a.b.request os.profile := by
    change s.regs.rsp+16 = _
    rw [c.sp,request_addr]
  let u34 := op48897c2410 u33
  have r33 := site33 e p33
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u34) (w := BitVec.ofNat 64 (16 + a.x.count))
    (.inr cell.write) (by rw [← addr,← value];rfl)
  have p34 : At a u34 141 := by
    refine ⟨?_,c.live,frame⟩
    change u33.rip + 5 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := op4c89ef u34
  have r34 := site34 e p34
  have p35 : At a u35 144 := by
    refine ⟨?_,c.live,frame⟩
    change u34.rip + 3 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := op488d742410 u35
  have r35 := site35 e p35
  have p36 : At a u36 149 := by
    refine ⟨?_,c.live,frame⟩
    change u35.rip + 5 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := op488d542418 u36
  have r36 := site36 e p36
  have p37 : At a u37 154 := by
    refine ⟨?_,c.live,frame⟩
    change u36.rip + 5 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view,spill,event,held,amt⟩ := request_store e c (t := u37) word mem
  refine ⟨u37,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,event⟩,⟨live.ptr,live.count⟩,
    held,amt,p37.pc,c.state,addr,?_⟩
  case refine_2 =>
    change s.regs.rsp+24 = _
    rw [c.sp,output_addr]
  have run := ((((r32.append r33).append r34).append r35).append r36)
  simp only [observe,List.cons_append,List.nil_append,p32.pc,p33.pc,p34.pc,p35.pc,p36.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,addr,show u33.regs.rsp + 0 = u33.regs.rsp by bv_omega] at run
  exact run

end Quic.OnStreamWrite.X86_64
