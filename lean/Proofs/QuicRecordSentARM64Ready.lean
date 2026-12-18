import Proofs.QuicRecordSentARM64Call

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

abbrev Held := fun {os : OS} (a : Invocation os) => Control a

structure RecordReady (a : Invocation os) (s : State) : Prop where
  held : Held a (original a) s
  pc : s.pc = a.b.record
  link : reg s 30 = a.b.entry + 52
  connection : reg s 0 = a.b.conn a.x
  index : reg s 1 = a.b.conn a.x + 2216
  output : reg s 2 = frameBase a.b + 64

def recordLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 4, []⟩]

theorem enter_record (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 48)
    (state : reg s 0 = a.b.conn a.x) (handle : reg s 1 = a.b.conn a.x + 2216)
    (output : reg s 2 = frameBase a.b + 64) :
    ∃ t, Runs a (recordLog a.b) s t ∧ RecordReady a t := by
  let t := op97ffffe8 s
  refine ⟨t,site12 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.request,c.conn⟩,?_,?_,state,handle,output⟩
  · change s.pc + (-96) = _
    rw [pc]
    exact record_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ recordLog b

theorem to_record (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ RecordReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_record e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.RecordSent.ARM64
