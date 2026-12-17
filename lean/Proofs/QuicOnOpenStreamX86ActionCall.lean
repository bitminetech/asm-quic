import Proofs.QuicOnOpenStreamX86Notice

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

structure ActionReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (original a) s
  staged : Notice os.profile a.b (bytes s.mem)
  pc : s.rip = a.b.action
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 146
  actions : s.regs.rdi = a.b.actions
  request : s.regs.rsi = a.b.appendArg os.profile
  output : s.regs.rdx = a.b.output os.profile
  sp : s.regs.rsp = frameBase a.b - 8

def actionLog (p : Buffers) : List Event :=
  [⟨p.entry + 141, 5, [(.write,frameBase p - 8,8)]⟩]

theorem action_scope (e : Loaded load a) : Scoped os.profile a.b (actionLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 141) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

theorem enter_action (e : Loaded load a) (c : Control a (original a) s)
    (staged : Notice os.profile a.b (bytes s.mem))
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 141)
    (actions : s.regs.rdi = a.b.actions) (request : s.regs.rsi = a.b.appendArg os.profile) (output : s.regs.rdx = a.b.output os.profile) :
    ∃ t, Runs a (actionLog a.b) s t ∧ ActionReady a t := by
  let t := ope81e49ffff s
  have target : s.rip + 5 + (-46818) = a.b.action := by rw [pc]; exact action_target e
  have run := site36 e (c.atPC pc) (by rw [target]; exact action_canonical e)
  obtain ⟨frame,view,spill,event,link,mem⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.actions,event⟩,
    ?_,target,?_,actions,request,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · have below := (nested_cell e).2
    have pos := e.geometry.arg.2.1
    rw [← frame_eq a.b os] at pos
    unfold buffers at below mem
    have fit := subvalid e.geometry.scratch e.geometry.arg.1
    have high : (a.b.appendArg os.profile + 8).toNat = (a.b.appendArg os.profile).toNat + 8 :=
      HeapAlloc.Registered.offset_nat (r := ⟨a.b.appendArg os.profile,16⟩) fit
        (d := 8) (w := 8) (Nat.le_refl 16) (by decide)
    rw [mem,Notice,wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega)]
    exact staged
  · rw [link,pc,BitVec.add_assoc]
    rfl

end Quic.OnOpenStream.X86_64
