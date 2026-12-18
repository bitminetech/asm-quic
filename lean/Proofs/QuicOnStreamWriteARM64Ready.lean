import Proofs.QuicOnStreamWriteARM64Call

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

abbrev Held := fun {os : OS} (a : Invocation os) => Control a

structure LookupReady (a : Invocation os) (s : State) : Prop where
  held : Held a (original a) s
  pc : s.pc = a.b.lookup
  link : reg s 30 = a.b.entry + 44
  state : reg s 0 = a.b.state
  handle : reg s 1 = a.b.event + 16
  output : reg s 2 = frameBase a.b + 64

def lookupLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, []⟩]

theorem enter_lookup (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 40)
    (state : reg s 0 = a.b.state) (handle : reg s 1 = a.b.event + 16)
    (output : reg s 2 = frameBase a.b + 64) :
    ∃ t, Runs a (lookupLog a.b) s t ∧ LookupReady a t := by
  let t := op97ffd32a s
  refine ⟨t,site10 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.event⟩,?_,?_,state,handle,output⟩
  · change s.pc + (-45912) = _
    rw [pc]
    exact lookup_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ lookupLog b

theorem to_lookup (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ LookupReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_lookup e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.OnStreamWrite.ARM64
