import Proofs.QuicTPReadARM64Bit

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

theorem checkDuplicate (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 364 cur wire q)
    (args : Payload a s cur id n) (known : id.val ≤ 16) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog a.b).map Observation.step) s t ∧
      LoopAt a t (if id.val ∈ q.seen then 1204 else 380) cur wire q ∧
      Payload a t cur id n ∧ reg t 9 = bit id.val := by
  let u := duplicateOp0 s
  let v := duplicateOp1 u
  let w := duplicateOp2 v
  have p1 : u.pc = a.b.entry + 368 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry + 372 := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : w.pc = a.b.entry + 376 := by
    change v.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have key : reg v 9 = bit id.val := shiftedBit u known rfl args.key
  have path : Path engine os.profile a.b (duplicateLog a.b) s (duplicateOp3 w) :=
    (duplicateOpStep0 e h.frame h.live h.pc).append
    ((duplicateOpStep1 (s := u) e h.frame h.live p1).append
    ((duplicateOpStep2 (s := v) e h.frame h.live p2).append
    (duplicateOpStep3 (s := w) e h.frame h.live p3)))
  have cond : ConditionHolds .NE w.pstate = decide (id.val ∈ q.seen) :=
    duplicateFlag id known q v h.seen key
  have run := Route.block (c := c) path (duplicateScope e)
  unfold duplicateOp3 at run
  rw [cond] at run
  by_cases dup : id.val ∈ q.seen
  · simp only [decide_eq_true_eq,if_pos dup] at run ⊢
    have target : w.pc + 828 = a.b.entry + 1204 := by rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,
      ⟨args.key,args.len,args.finish⟩,key⟩
  · simp only [decide_eq_true_eq,if_neg dup] at run ⊢
    have target : w.pc + 4 = a.b.entry + 380 := by rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,
      ⟨args.key,args.len,args.finish⟩,key⟩

end Quic.TPRead.ARM64
