import Proofs.QuicPeerStreamARM64Bump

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

variable {m : Bytes} {i : Nat}

def repeatTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩,
   ⟨p.entry + 200, 4, []⟩]

theorem repeatTest (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 196)
    (bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)) (limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input))
    (cur : reg s 22 = BitVec.ofNat 64 i) (zero : reg s 0 = 0) (bound : i ≤ 2^60) :
    ∃ t, Runs a (repeatTestLog (buffers a)) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if i ≤ ordinal a.input then 164 else 204) ∧
      reg t 20 = BitVec.ofNat 64 (initiator a.input) ∧ reg t 21 = BitVec.ofNat 64 (ordinal a.input) ∧
      reg t 22 = BitVec.ofNat 64 i ∧ reg t 0 = 0 := by
  have cmp : BitVec.ofNat 64 i ≤ BitVec.ofNat 64 (ordinal a.input) ↔ i ≤ ordinal a.input := by
    have := ordinalBound a.input
    simp only [BitVec.le_def,BitVec.toNat_ofNat]
    omega
  have p49 := c.atPC (off := 196) pc
  let u50 := opeb1502df s
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have r50 := site50 e p50
  have test : ConditionHolds .LS u50.pstate = decide (i ≤ ordinal a.input) := by
    change ConditionHolds .LS (Quic.RxLimits.ARM64.compare (reg s 22) (reg s 21)) = _
    rw [Quic.RxLimits.ARM64.cmp_ls,cur,limit]
    simp only [cmp]
  have path := r49.append r50
  let dest := if i ≤ ordinal a.input then 164 else 204
  let t := {u50 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,bit,limit,cur,zero⟩
  have eq : op54fffee9 u50 = t := by
    unfold op54fffee9 t dest
    rw [test,p50.pc]
    simp only [decide_eq_true_eq]
    by_cases h : i ≤ ordinal a.input
    · simp only [if_pos h,h,decide_true,if_true]
      have dst : (buffers a).entry + BitVec.ofNat 64 200 + (-36) = a.b.entry + 164 := by
        unfold buffers; bv_omega
      rw [dst]; rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  exact path

end Quic.PeerStream.ARM64
