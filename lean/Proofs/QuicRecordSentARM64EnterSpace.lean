import Proofs.QuicRecordSentSpaceDispatch
import Proofs.QuicRecordSentARM64Charge

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def accountArena (a : Invocation os) := placed a.b (original a) a.x.accounted

structure SpaceReady (a : Invocation os) (s : State) : Prop where
  held : Held a (accountArena a) s
  pc : s.pc = a.b.space
  link : reg s 30 = a.b.entry + 192
  input : reg s 0 = a.b.request + 16
  output : reg s 1 = a.b.locator os.profile

def spaceLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, []⟩]

theorem enter_space (e : Loaded load a) (c : Control a (accountArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 188)
    (state : reg s 0 = a.b.request + 16)
    (output : reg s 1 = a.b.locator os.profile) :
    ∃ t, Runs a (spaceLog a.b) s t ∧ SpaceReady a t := by
  let t := op97fffdb9 s
  refine ⟨t,site47 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.request,c.conn⟩,?_,?_,state,output⟩
  · change s.pc + (-2332) = _
    rw [pc]
    exact space_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def spaceSetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, []⟩]

theorem spaceSetup (e : Loaded load a) (c : Control a (accountArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 180) :
    ∃ t, Runs a (spaceSetupLog a.b) s t ∧ Control a (accountArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 188 ∧ reg t 0 = a.b.request + 16 ∧ reg t 1 = a.b.locator os.profile := by
  have p45 := c.atPC (off := 180) pc
  let u46 := op91004280 s
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op910103e1 u46
  have r46 := site46 e p46
  have p47 : At a u47 188 := by
    refine ⟨?_,c.live,c.frame⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have pointer : s.sp + 64 = a.b.locator os.profile :=
    (congrArg (· + 64) c.sp).trans (locPos _ os)
  refine ⟨u47,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p47.pc,congrArg (· + 16) c.request,pointer⟩
  have run := (r45.append r46)
  simp only [observe,pc,List.cons_append,List.nil_append] at run
  exact run

theorem spaceRead (e : Loaded load a) (h : SpaceReady a s) :
    wordAt (bytes s.mem) (a.b.request + 16) = BitVec.ofNat 64 a.x.space :=
  e.input.requestRead e.geometry (r := a.x.accounted) h.held.view (d := 16) (by decide) (by decide)

end Quic.RecordSent.ARM64
