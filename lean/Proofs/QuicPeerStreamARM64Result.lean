import Proofs.QuicPeerStreamARM64AfterLookup
import Proofs.QuicPeerStreamHit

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

theorem not_sentinel (v : Address) :
    ConditionHolds .NE (AddWithCarry64 v 1 false).2 = decide (v ≠ -1) := by
  have add : (AddWithCarry64 v 1 false).1 = v+1 := by
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]
  change (!((AddWithCarry64 v 1 false).1 == 0#64)) = _
  rw [add]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

def resultLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, [(.read,frameBase p + 104,8)]⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, []⟩]

theorem result (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72)
    (status : reg s 0 = 0) (id : reg s 20 = BitVec.ofNat 64 a.input.id.val)
    {value : Address} (read : wordAt (bytes s.mem) (a.b.lookupOut os.profile) = value) :
    ∃ t, Runs a (resultLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if value ≠ -1 then 232 else 84) ∧
      reg t 0 = 0 ∧ reg t 20 = BitVec.ofNat 64 a.input.id.val ∧ reg t 10 = value := by
  have cell := outputCell e
  have p18 := c.atPC (off := 72) pc
  let u19 := opf94037ea s
  have r18 := site18 e p18 (aligned_sp e c.sp) (by rw [c.sp,result_address a]; exact c.frame.read e _ _ (.inr (.inr cell.read)))
  have p19 : At a u19 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 := opb100055f u19
  have r19 := site19 e p19
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have r20 := site20 e p20
  have val : reg u20 10 = value := by
    change s.mem.read64 (s.sp+104) = _
    rw [c.sp,result_address a,read_word _ _ cell.fit,read]
  have bit : ConditionHolds .NE u20.pstate = decide (value ≠ -1) := by
    change ConditionHolds .NE (AddWithCarry64 (reg u19 10) 1 false).2 = _
    rw [not_sentinel]; rw [← val]; rfl
  have path := ((r18.append r19).append r20)
  let dest := if value ≠ -1 then 232 else 84
  let t := {u20 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,id,val⟩
  have eq : op540004c1 u20 = t := by
    unfold op540004c1 t dest
    rw [bit,p20.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,c.sp] at path
  exact path

end Quic.PeerStream.ARM64
