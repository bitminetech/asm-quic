import Proofs.QuicOnStopSendingARM64Put
import Proofs.QuicOnStopSendingBridge


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem drop_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 100 + (-2772) = (buffers a).dropEntry := by
  have h := call_target e e.link.drop (-2672) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.drop.symm

structure Dropping (a : Invocation os) (s : State) : Prop where
  frame : Framed a s
  after : After a (bytes s.mem)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  sp : s.sp = a.b.childSP os.profile
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  errorCode : reg s 21 = BitVec.ofNat 64 a.input.errorCode.val
  pc : s.pc = a.b.dropEntry
  link : reg s 30 = (a.b.dropResume os.profile)
  arg : reg s 0 = a.b.state
  req : reg s 1 = (a.b.output + 8)

def dropLog (p : Buffers) : List Event :=
  [⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 4, []⟩]

theorem issueDrop (e : Loaded load a) (h : After a (bytes s.mem)) (k : Marked a s 92) :
    ∃ t, Runs a (dropLog (buffers a)) s t ∧ Dropping a t := by
  have c := k.base
  have pc := k.pc
  have p23 := c.atPC (off := 92) pc
  let u24 := opaa1303e0 s
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := op91002281 u24
  have r24 := site24 e p24
  have p25 : At a u25 100 := by
    refine ⟨?_,c.live,c.frame⟩
    change u24.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have r25 := site25 e p25
  let t := op97fffd4b u25
  have target : t.pc = a.b.dropEntry := by
    unfold t op97fffd4b; dsimp only
    rw [p25.pc]; exact drop_target e
  have resume : u25.pc + 4 = a.b.dropResume os.profile := by
    rw [p25.pc,BitVec.add_assoc]
    cases os <;> rfl
  have run := ((r23.append r24).append r25)
  refine ⟨t,?_,c.frame,h,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.x25,c.x26,c.x27,c.x28,c.sp.trans (child_stack a),k.state,k.output,k.errorCode,
    target,resume,k.state,?_⟩
  · exact run
  · change reg s 20 + 8 = _
    rw [k.output]

end Quic.OnStopSending.ARM64
