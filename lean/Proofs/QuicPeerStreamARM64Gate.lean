import Proofs.QuicPeerStreamARM64Connect
import Proofs.QuicPeerStreamDirection

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩]

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 48)
    (state : reg s 0 = a.b.state) (req : reg s 1 = a.b.request)
    (id : reg s 20 = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (gateLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (if 2 ≤ a.input.id.val % 4 then 128 else 56) ∧
      reg t 0 = a.b.state ∧ reg t 1 = a.b.request ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val ∧ reg t 10 = 0 := by
  have p12 := c.atPC (off := 48) pc
  let u13 := opd280000a s
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have r13 := site13 e p13
  have bit : ((reg u13 20).setWidth 32).getLsbD 1 = decide (2 ≤ a.input.id.val % 4) := by
    change ((reg s 20).setWidth 32).getLsbD 1 = _
    rw [id,BitVec.getLsbD_setWidth]
    simpa using direction a.input.id.val
  have path := (r12.append r13)
  let dest := if 2 ≤ a.input.id.val % 4 then 128 else 56
  let t := {u13 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,state,req,id,rfl⟩
  have eq : op37080274 u13 = t := by
    unfold op37080274 t dest
    rw [bit,p13.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,BitVec.add_zero] at path
  exact path

end Quic.PeerStream.ARM64
