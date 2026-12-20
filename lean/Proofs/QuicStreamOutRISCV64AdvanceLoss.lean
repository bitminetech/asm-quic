import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64MoveTail

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

def advanceLossLog (b : Buffers) :=
  positiveLossLog b ++ moveLossLog b ++ moveTailLog b

theorem advanceLossScope (e : Loaded l a) : Scoped .linuxRV a.b (advanceLossLog a.b) :=
  ((positiveLossScope e).append (moveLossScope e)).append (moveTailScope e)

theorem advanceLossLength (b : Buffers) : (advanceLossLog b).length ≤ 7 :=
  Nat.le_of_ble_eq_true rfl

theorem advanceLoss (e : Loaded l a) (within : Within a.b.q q)
    (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0)
    (src : Returned l a q (lossJob q) .lost ans s)
    (eq : frameResult a.b (bytes a a.initial) q (lossJob q) = ans)
    (sent : reply ans = .sent) :
    ∃ t, Path engine .linuxRV a.b (advanceLossLog a.b) s t ∧
      DataAt l a t (if ans.report.1 < (lossJob q).count then 654 else 708)
        (moveHead (afterFrame a.b q (lossJob q) ans) ans.report.1) := by
  obtain ⟨pos,fit⟩ := successfulRetry within eq sent
  have safe := moveBound valid pending fit
  have active := src.next
  rw [responsePC,if_pos sent,rejoinPC] at active
  have small := Nat.lt_of_le_of_lt fit (valid.bound pending).2
  obtain ⟨u,check,hu,amount⟩ := positiveLoss e active
    ⟨_,src.count sent,wordNat small⟩ pos
  obtain ⟨v,move,hv,value,last⟩ := moveLoss e hu amount safe
  obtain ⟨t,branch,done⟩ := moveTail e hv value last
  exact ⟨_,(check.append move).append branch,done⟩

end Quic.StreamOut.RISCV64
