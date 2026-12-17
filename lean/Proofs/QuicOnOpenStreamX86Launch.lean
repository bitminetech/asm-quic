import Proofs.QuicOnOpenStreamX86Stage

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

structure CreationReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (original a) s
  staged : Staged os.profile a.b a.x (bytes s.mem)
  pc : s.rip = a.b.create
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 89
  state : s.regs.rdi = a.b.state
  request : s.regs.rsi = a.b.request os.profile
  sp : s.regs.rsp = frameBase a.b - 8

def createLog (p : Buffers) : List Event :=
  [⟨p.entry + 84, 5, [(.write,frameBase p - 8,8)]⟩]

theorem create_scope (e : Loaded load a) : Scoped os.profile a.b (createLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

theorem enter_create (e : Loaded load a) (c : Control a (original a) s)
    (staged : Staged os.profile a.b a.x (bytes s.mem))
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 84)
    (state : s.regs.rdi = a.b.state) (request : s.regs.rsi = a.b.request os.profile) :
    ∃ t, Runs a (createLog a.b) s t ∧ CreationReady a t := by
  let t := ope8b7fcffff s
  have target : s.rip + 5 + (-841) = a.b.create := by rw [pc]; exact create_target e
  have run := site22 e (c.atPC pc) (by rw [target]; exact create_canonical e)
  obtain ⟨frame,view,spill,event,link,mem⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.actions,event⟩,
    staged.transfer ?_,target,?_,state,request,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · intro i hi
    have below := (nested_cell e).2
    have pos := e.geometry.request.2.1
    rw [← frame_eq a.b os] at pos
    unfold buffers at below mem
    unfold Registered.view
    rw [mem]
    unfold written Write.apply
    dsimp only
    rw [if_neg (by omega)]
  · rw [link,pc,BitVec.add_assoc]
    rfl

theorem creation_launch (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 51)
    (first : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b ++ createLog a.b) s t ∧ CreationReady a t := by
  obtain ⟨u,path,ctl,staged,atCall,state,request⟩ := stage_request e c pc first
  obtain ⟨t,run,ready⟩ := enter_create e ctl staged atCall state request
  exact ⟨t,path.append run,ready⟩

end Quic.OnOpenStream.X86_64
