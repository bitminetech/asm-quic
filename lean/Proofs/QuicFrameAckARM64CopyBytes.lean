import Proofs.QuicFrameAckARM64ByteRound

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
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

variable {m : Bytes} {xs ys : Slots} {cur last : Address} {wire : Wire}

theorem copyBytes (k : ReadKind) (e : Loaded l a) {q : Input} (c : Children Arm64.State)
    (seg : Segment a.b m cur last wire) (nonempty : 0 < (window k wire).length)
    (act : Active a q s (byteOffset k))
    (bank : Working os.profile a.b m (bytes s.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset os.profile + capacity k ≤ j ∨ j+8 ≤ sharedOffset os.profile)
    (src : reg s 0 = cur)
    (slot : reg s 4 = a.b.slot os.profile)
    (len : reg s 3 = BitVec.ofNat 64 (window k wire).length)
    (index : reg s 5 = 0) :
    ∃ t, Route engine os.profile a.b c
      ((copyLog (byteLog k os.profile a.b cur) 0 (window k wire).length).map Observation.step) s t ∧
      Active a q t (byteOffset k+20) ∧
      Working os.profile a.b m (bytes t.mem) xs ys ∧
      TPRead.Stores (byte (bytes t.mem)) (a.b.slot os.profile) (window k wire) ∧
      reg t 4 = a.b.slot os.profile ∧
      reg t 20 = reg s 20 ∧
      reg t 21 = reg s 21 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 ∧
      reg t 26 = reg s 26 := by
  have start : ByteAt a k m xs ys s s cur wire 0 := by
    refine ⟨act.frame,act.live,?_,act.sp,src,slot,len,index,fun _ _ _ => rfl,rfl,bank,away,?_⟩
    · rw [bytePC,if_pos nonempty]
      exact act.pc
    · intro j hj lt; omega
  obtain ⟨t,path,done⟩ := rounds_run (byteLog k os.profile a.b cur)
    (fun j u => ByteAt a k m xs ys s u cur wire j) (window k wire).length
    (fun _ hi _ h => byteRound e c seg hi h) start
  have pc := done.pc
  rw [bytePC,if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨t,path,⟨done.frame,pc,done.sp,?_,?_,?_,?_,?_,done.live,done.ambient.trans act.vectors,?_⟩,
    done.filled.bank,done.filled.complete,done.slot,?_,?_,?_,?_,?_⟩
  · exact (done.kept 27 (by decide) (by decide)).trans act.arena
  · exact (done.kept 28 (by decide) (by decide)).trans act.work
  · exact (done.kept 22 (by decide) (by decide)).trans act.space
  · exact (done.kept 19 (by decide) (by decide)).trans act.connection
  · exact (done.kept 23 (by decide) (by decide)).trans act.ranges
  · exact (done.kept 18 (by decide) (by decide)).trans act.platform
  · exact done.kept 20 (by decide) (by decide)
  · exact done.kept 21 (by decide) (by decide)
  · exact done.kept 24 (by decide) (by decide)
  · exact done.kept 25 (by decide) (by decide)
  · exact done.kept 26 (by decide) (by decide)

end Quic.FrameAck.ARM64
