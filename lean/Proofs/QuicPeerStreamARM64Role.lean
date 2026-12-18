import Proofs.QuicPeerStreamARM64Compare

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

def roleLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, [(.read,connPtr r + 16,8)]⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 4, []⟩,
   ⟨p.entry + 104, 4, []⟩]

theorem role (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 84)
    (status : reg s 0 = 0) (id : reg s 20 = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (roleLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16) then 136 else 108) ∧
      reg t 0 = 0 ∧
      reg t 10 = 0 ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val ∧
      reg t 21 = BitVec.ofNat 64 (ordinal a.input) := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 16) (BitVec.ofNat 64 (param a.input 16)) :=
    c.view.paramField e.geometry a.input (d := 16) (by decide) (by decide)
  have p21 := c.atPC (off := 84) pc
  let u22 := opd280000a s
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := op92400289 u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have addr : reg u23 19 + 16 = connPtr a.input + 16 := congrArg (· + 16) c.conn
  let u24 := opf9400a6b u23
  have r23 := site23 e p23 (by rw [addr]; exact c.frame.read e _ _ (.inr (.inl cell.insideState)))
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := opd342fe95 u24
  have r24 := site24 e p24
  have p25 : At a u25 100 := by
    refine ⟨?_,c.live,c.frame⟩
    change u24.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := opeb0b013f u25
  have r25 := site25 e p25
  have p26 : At a u26 104 := by
    refine ⟨?_,c.live,c.frame⟩
    change u25.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have r26 := site26 e p26
  have read : reg u25 11 = BitVec.ofNat 64 (param a.input 16) := by
    change s.mem.read64 (reg u23 19 + 16) = _
    rw [addr,read_word _ _ cell.fit,cell.read]
  have init : reg u25 9 = BitVec.ofNat 64 (initiator a.input) := by
    change reg s 20 &&& 1#64 = _
    rw [id]; exact initiator_eq a.input
  have ord : reg u26 21 = BitVec.ofNat 64 (ordinal a.input) := by
    change reg s 20 >>> 2 = _
    rw [id,ordinal_eq]
  have bit : ConditionHolds .NE u26.pstate = decide (BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16)) := by
    change ConditionHolds .NE (Quic.RxLimits.ARM64.compare (reg u25 9) (reg u25 11)) = _
    rw [Quic.RxLimits.ARM64.cmp_ne,init,read]
  have path := (((((r21.append r22).append r23).append r24).append r25).append r26)
  let dest := if BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16) then 136 else 108
  let t := {u26 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,rfl,id,ord⟩
  have eq : op54000101 u26 = t := by
    unfold op54000101 t dest
    rw [bit,p26.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,addr] at path
  exact path

end Quic.PeerStream.ARM64
