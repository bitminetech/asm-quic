import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64MoveTail

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def advanceLossLog (b : Buffers) :=
  positiveLossLog b ++ moveLossLog b ++ moveTailLog b

theorem advanceLossScope (e : Loaded l a) : Scoped os.profile a.b (advanceLossLog a.b) :=
  ((positiveLossScope e).append (moveLossScope e)).append (moveTailScope e)

theorem advanceLossLength (b : Buffers) : (advanceLossLog b).length ≤ 7 :=
  Nat.le_of_ble_eq_true rfl

theorem advanceLoss (e : Loaded l a) (within : Within a.b.q q)
    (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0)
    (src : Returned a q (lossJob q) .lost ans s)
    (eq : frameResult a.b (bytes a.initial.mem) q (lossJob q) = ans)
    (sent : reply ans = .sent) :
    ∃ t, Path engine os.profile a.b (advanceLossLog a.b) s t ∧
      DataAt a t (if ans.report.1 < (lossJob q).count then 828 else 888)
        (moveHead (afterFrame a.b q (lossJob q) ans) ans.report.1) := by
  obtain ⟨pos,fit⟩ := successfulRetry within eq sent
  have safe := moveBound valid pending fit
  have active := src.next
  rw [responsePC,if_pos sent,rejoinPC] at active
  have small := Nat.lt_of_le_of_lt fit (valid.bound pending).2
  obtain ⟨u,check,hu,amount⟩ := positiveLoss e active
    ((congrArg BitVec.toNat (src.count sent)).trans (wordNat small)) pos
  obtain ⟨v,move,hv,value,last⟩ := moveLoss e hu amount safe
  obtain ⟨t,branch,done⟩ := moveTail e hv value last
  exact ⟨_,(check.append move).append branch,done⟩

end Quic.StreamOut.ARM64
