import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Min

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

def flowLog (b : Buffers) (_q : Quic.StreamOut.State) :=
  unsentLog b ++ loadStreamLimitLog b ++
    minStreamLog b ++
    loadConnLimitLog b ++
    minConnLog b

theorem flowScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped os.profile a.b (flowLog a.b q) := by
  exact ((((unsentScope e).append (loadStreamLimitScope e)).append
    (minStreamScope e)).append (loadConnLimitScope e)).append (minConnScope e)

theorem flowLength (b : Buffers) (q : Quic.StreamOut.State) : (flowLog b q).length ≤ 18 := by
  exact Nat.le_of_ble_eq_true rfl

theorem flowSame (b : Buffers) {u : Quic.StreamOut.State} (h : Same q u) :
    flowLog b q = flowLog b u := by
  rfl

theorem flowControl (e : Loaded l a) (src : DataAt a s 968 q) (prior : Prior a.b.q q) :
    ∃ t, Path engine os.profile a.b (flowLog a.b q) s t ∧
      DataAt a t 1024 q ∧ CreditAt a t q 1024 (allowance a.b.q q) := by
  obtain ⟨u,first,mu,hu⟩ := unsent e src prior
  have du := src.step hu.active mu
  obtain ⟨v,stream,mv,hv,window⟩ := clampStream e hu (du.words e)
  obtain ⟨w,trim,mw,hw⟩ := minStream e hv window
  have dw := du.step hw.active (mw.trans mv)
  obtain ⟨y,conn,my,hy,available⟩ := clampConn e hw (dw.words e)
  obtain ⟨t,finish,mt,ht⟩ := minConn e hy available
  exact ⟨_,(((first.append stream).append trim).append conn).append finish,
    dw.step ht.active (mt.trans my),ht⟩

end Quic.StreamOut.ARM64
