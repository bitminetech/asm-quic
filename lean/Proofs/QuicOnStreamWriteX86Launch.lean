import Proofs.QuicOnStreamWriteX86Stage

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

def allocCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 5, [(.write,frameBase p - 8,8)]⟩]

theorem allocCall_scope (e : Loaded load a) :
    Scoped os.profile a.b (allocCallLog a.b) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

structure AllocReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (original a) s
  active : Active a s
  slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset
  amount : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (16 + a.x.count)
  pc : s.rip = a.b.alloc
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 159
  state : s.regs.rdi = a.b.state
  request : s.regs.rsi = a.b.request os.profile
  output : s.regs.rdx = a.b.output os.profile
  sp : s.regs.rsp = frameBase a.b - 8

theorem enter_alloc (e : Loaded load a) (c : Control a (original a) s) (act : Active a s)
    (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) (amt : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (16 + a.x.count))
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 154)
    (state : s.regs.rdi = a.b.state) (request : s.regs.rsi = a.b.request os.profile)
    (output : s.regs.rdx = a.b.output os.profile) :
    ∃ t, Runs a (allocCallLog a.b) s t ∧ AllocReady a t := by
  let t := ope8b144ffff s
  have target : s.rip + 5 + (-47951) = a.b.alloc := by rw [pc]; exact alloc_target e
  have run := site37 e (c.atPC pc) (by rw [target]; exact alloc_canonical e)
  obtain ⟨frame,view,spill,event,link,mem⟩ := nested_return e c (s.rip+5) (t := t) rfl
  have below := (nested_cell e).2
  rw [frame_eq _ os] at below
  unfold buffers at below
  have loc := e.geometry.locator.2.1
  have req := e.geometry.request.2.1
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,event⟩,
    ⟨act.ptr,act.count⟩,?_,?_,target,?_,state,request,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [mem,wordPreserved _ _ _ _ (by rw [frame_eq _ os]; unfold buffers; omega)]
    exact slot
  · rw [mem,wordPreserved _ _ _ _ (by rw [frame_eq _ os]; unfold buffers; omega)]
    exact amt
  · rw [link,pc,BitVec.add_assoc]
    rfl

theorem launch (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 132) (live : Live a s) (word : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog os a.b ++ allocCallLog a.b) s t ∧ AllocReady a t := by
  obtain ⟨u,path,f,active,slot,amt,next,state,request,output⟩ := stage_request e c pc live word
  obtain ⟨t,call,ready⟩ := enter_alloc e f active slot amt next state request output
  exact ⟨t,path.append call,ready⟩

end Quic.OnStreamWrite.X86_64
