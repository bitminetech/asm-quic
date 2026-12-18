import Proofs.QuicRecordSentSpaceDispatch
import Proofs.QuicRecordSentX86Charge

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def accountArena (a : Invocation os) := placed a.b (original a) a.x.accounted

structure SpaceReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (accountArena a) s
  pc : s.rip = a.b.space
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 211
  input : s.regs.rdi = a.b.request + 16
  output : s.regs.rsi = a.b.locator os.profile
  sp : s.regs.rsp = frameBase a.b - 8

def spaceLog (p : Buffers) : List Event :=
  [⟨p.entry + 206, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_space (e : Loaded load a) (c : Control a (accountArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 206)
    (state : s.regs.rdi = a.b.request + 16)
    (output : s.regs.rsi = a.b.locator os.profile) :
    ∃ t, Runs a (spaceLog a.b) s t ∧ SpaceReady a t := by
  let t := ope87df7ffff s
  have target : s.rip + 5 + (-2179) = a.b.space := by rw [pc]; exact space_target e
  have run := site48 e (c.atPC pc) (by rw [target]; exact space_canonical e)
  obtain ⟨frame,view,spill,link,_⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.request,c.conn⟩,
    target,?_,state,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [link,pc,BitVec.add_assoc]
    rfl

def spaceSetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 197, 4, []⟩,
   ⟨p.entry + 201, 5, []⟩]

theorem spaceSetup (e : Loaded load a) (c : Control a (accountArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 197) :
    ∃ t, Runs a (spaceSetupLog a.b) s t ∧ Control a (accountArena a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 206 ∧ t.regs.rdi = a.b.request + 16 ∧ t.regs.rsi = a.b.locator os.profile := by
  have p46 := c.atPC (off := 197) pc
  let u47 := op488d7d10 s
  have r46 := site46 e p46
  have p47 : At a u47 201 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := op488d742408 u47
  have r47 := site47 e p47
  have p48 : At a u48 206 := by
    refine ⟨?_,c.live,c.frame⟩
    change u47.rip + 5 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have pointer : s.regs.rsp + 8 = a.b.locator os.profile :=
    (congrArg (· + 8) c.sp).trans (locPos _ os)
  refine ⟨u48,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p48.pc,congrArg (· + 16) c.request,pointer⟩
  have run := (r46.append r47)
  simp only [observe,p46.pc,p47.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,pc,List.cons_append,List.nil_append] at run
  exact run

theorem spaceRead (e : Loaded load a) (h : SpaceReady a s) :
    wordAt (bytes s.mem) (a.b.request + 16) = BitVec.ofNat 64 a.x.space :=
  e.input.requestRead e.geometry (r := a.x.accounted) h.held.view (d := 16) (by decide) (by decide)

end Quic.RecordSent.X86_64
