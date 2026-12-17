import Proofs.QuicOnOpenStreamX86Locator

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure AssignReady (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  held : Held a m s
  staged : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset
  pc : s.rip = a.b.assign
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 106
  state : s.regs.rdi = a.b.state
  request : s.regs.rsi = a.b.locator os.profile
  sp : s.regs.rsp = frameBase a.b - 8

def assignLog (p : Buffers) : List Event :=
  [⟨p.entry + 101, 5, [(.write,frameBase p - 8,8)]⟩]

theorem assign_scope (e : Loaded load a) : Scoped os.profile a.b (assignLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 101) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

theorem enter_assign {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (staged : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 101)
    (state : s.regs.rdi = a.b.state) (request : s.regs.rsi = a.b.locator os.profile) :
    ∃ t, Runs a (assignLog a.b) s t ∧ AssignReady a m t := by
  let t := ope826ffffff s
  have target : s.rip + 5 + (-218) = a.b.assign := by rw [pc]; exact assign_target e
  have run := site27 e (c.atPC pc) (by rw [target]; exact assign_canonical e)
  obtain ⟨frame,view,spill,event,link,mem⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.actions,event⟩,
    ?_,target,?_,state,request,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [mem,wordPreserved]; exact staged
    have below := (nested_cell e).2
    have pos := e.geometry.locator.2.1
    rw [← frame_eq a.b os] at pos
    unfold buffers at below ⊢
    omega
  · rw [link,pc,BitVec.add_assoc]
    rfl

end Quic.OnOpenStream.X86_64
