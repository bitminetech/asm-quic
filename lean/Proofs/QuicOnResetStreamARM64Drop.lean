import Proofs.QuicOnResetStreamARM64Put
import Proofs.QuicOnResetStreamWindow


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem drop_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 164 + (-2468) = (buffers a).dropEntry := by
  have h := call_target e e.link.drop (-2304) (by cases os <;> decide +kernel)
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
  sp : s.sp = a.b.childSP os.profile
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  pc : s.pc = a.b.dropEntry
  link : reg s 30 = (a.b.dropResume os.profile)
  arg : reg s 0 = a.b.state
  req : reg s 1 = (a.b.output + 8)

def dropLog (p : Buffers) : List Event :=
  [⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩]

theorem issueDrop (e : Loaded load a) (h : After a (bytes s.mem)) (k : Active a s 156) :
    ∃ t, Runs a (dropLog (buffers a)) s t ∧ Dropping a t := by
  have c := k.base
  have pc := k.pc
  have p39 := c.atPC (off := 156) pc
  let u40 := opaa1303e0 s
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op91002281 u40
  have r40 := site40 e p40
  have p41 : At a u41 164 := by
    refine ⟨?_,c.live,c.frame⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have r41 := site41 e p41
  let t := op97fffd97 u41
  have target : t.pc = a.b.dropEntry := by
    unfold t op97fffd97; dsimp only
    rw [p41.pc]; exact drop_target e
  have resume : u41.pc + 4 = a.b.dropResume os.profile := by
    rw [p41.pc,BitVec.add_assoc]
    cases os <;> rfl
  have run := ((r39.append r40).append r41)
  refine ⟨t,?_,c.frame,h,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.sp.trans (child_stack a),k.state,k.output,
    target,resume,k.state,?_⟩
  · exact run
  · change reg s 20 + 8 = _
    rw [k.output]

end Quic.OnResetStream.ARM64
