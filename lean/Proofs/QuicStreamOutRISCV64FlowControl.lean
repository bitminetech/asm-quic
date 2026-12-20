import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Min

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

def flowLog (b : Buffers) (q : Quic.StreamOut.State) :=
  unsentLog b ++ clampStreamLog b q ++
    minStreamLog b (b.q.queue.written - q.sent) (b.q.txMax - q.sent) ++
    clampConnLog b q ++
    minConnLog b (streamRoom b q) (b.q.connMax - q.connSent)

theorem flowScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped .linuxRV a.b (flowLog a.b q) := by
  exact ((((unsentScope e).append (clampStreamScope e q)).append
    (minStreamScope e _ _)).append (clampConnScope e q)).append (minConnScope e _ _)

theorem flowLength (b : Buffers) (q : Quic.StreamOut.State) : (flowLog b q).length ≤ 18 := by
  unfold flowLog clampStreamLog clampConnLog minStreamLog minConnLog
  split <;> split <;> split <;> split <;> exact Nat.le_of_ble_eq_true rfl

theorem flowSame (b : Buffers) {u : Quic.StreamOut.State} (h : Same q u) :
    flowLog b q = flowLog b u := by
  simp only [flowLog,clampStreamLog,clampConnLog,streamRoom,h.sent,h.conn]

theorem flowControl (e : Loaded l a) (src : DataAt l a s 772 q) (prior : Prior a.b.q q) :
    ∃ t, Path engine .linuxRV a.b (flowLog a.b q) s t ∧
      DataAt l a t 836 q ∧ CreditAt l a t q 836 (allowance a.b.q q) := by
  obtain ⟨u,first,mu,hu⟩ := unsent e src prior
  have du := src.step hu.active mu
  obtain ⟨v,stream,mv,hv,window⟩ := clampStream e hu (du.words e)
  obtain ⟨w,trim,mw,hw⟩ := minStream e hv window
  have dw := du.step hw.active (mw.trans mv)
  obtain ⟨y,conn,my,hy,available⟩ := clampConn e hw (dw.words e)
  obtain ⟨t,finish,mt,ht⟩ := minConn e hy available
  exact ⟨_,(((first.append stream).append trim).append conn).append finish,
    dw.step ht.active (mt.trans my),ht⟩

end Quic.StreamOut.RISCV64
