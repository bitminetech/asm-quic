import Proofs.QuicOnStreamWriteX86ResetReady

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

def rejectLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 253, 8, [(.write,p.error os.profile,8)]⟩,
   ⟨p.entry + 261, 5, []⟩,
   ⟨p.entry + 266, 3, []⟩,
   ⟨p.entry + 269, 3, []⟩,
   ⟨p.entry + 272, 5, [(.write,frameBase p - 8,8)]⟩]

theorem reject_scope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog os a.b) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 253) (w := 8) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.error.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 261) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 266) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 269) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 272) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

theorem enter_reset (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 253) (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (rejectLog os a.b) s t ∧ ResetReady a t := by
  have cell := error_cell e
  have p62 := c.atPC (off := 253) pc
  have pointer : s.regs.rsp = a.b.error os.profile := by
    change s.regs.rsp = _
    rw [c.sp,error_addr]
  have addr : s.regs.rsp + 0 = a.b.error os.profile := by rw [pointer];bv_omega
  let u63 := op48c7042400000000 s
  have r62 := site62 e p62
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u63) (w := 0)
    (.inr cell.write) (by rw [← addr];rfl)
  have p63 : At a u63 261 := by
    refine ⟨?_,c.live,frame⟩
    change s.rip + 8 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  let u64 := op488d742408 u63
  have r63 := site63 e p63
  have p64 : At a u64 266 := by
    refine ⟨?_,c.live,frame⟩
    change u63.rip + 5 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  let u65 := op4889e2 u64
  have r64 := site64 e p64
  have p65 : At a u65 269 := by
    refine ⟨?_,c.live,frame⟩
    change u64.rip + 3 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  let u66 := op4c89ef u65
  have r65 := site65 e p65
  have p66 : At a u66 272 := by
    refine ⟨?_,c.live,frame⟩
    change u65.rip + 3 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view,spill,word,zero⟩ := error_store e c (t := u66) slot mem
  let out := ope89b000000 u66
  have dest : u66.rip+5+155 = a.b.reset := by rw [p66.pc];exact reset_target e
  have r66 := site66 e p66 (by rw [dest];exact reset_canonical e)
  have sp : u66.regs.rsp = frameBase a.b := c.sp
  obtain ⟨last,v,kept,loc,code,link⟩ := push_link e frame sp view spill word zero
    (u66.rip+5) (t := out) rfl
  refine ⟨out,?_,⟨last,v,kept,loc,code,dest,?_,c.state,?_,pointer,
    c.live,c.ambient,c.reserved,congrArg (· - 8) c.sp⟩⟩
  case refine_2 =>
    rw [link,p66.pc,BitVec.add_assoc];rfl
  case refine_3 =>
    change s.regs.rsp + 8 = _
    rw [c.sp,locator_addr]
  have run := ((((r62.append r63).append r64).append r65).append r66)
  simp only [observe,List.cons_append,List.nil_append,p62.pc,p63.pc,p64.pc,p65.pc,p66.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,addr,sp,show a.b.error os.profile + 0 = a.b.error os.profile by bv_omega] at run
  exact run

end Quic.OnStreamWrite.X86_64
