import Proofs.QuicStreamAckedMoveEdges
import Expected.QuicStreamAckedRecovery

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamLost.Linked (sites childPC text entry)
open Quic.StreamLoss.Registered (frameSize stackLimit Holds)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {s : Nat} {m orig : Bytes} {r : Interval}

set_option maxHeartbeats 650000
set_option maxRecDepth 20000

def lossOff (pr : Profile) := Site.retry.offset pr - (lossSite pr).prefixBytes.length

theorem lossFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.retry.target pr) = entry pr ∧
    (Site.retry.edge pr).site = BitVec.ofNat 64 (lossSite pr).pc ∧
    lossSite pr ∈ sites pr ∧
    let n := (lossSite pr).prefixBytes.length
    let bs := (lossSite pr).window
    n ≤ Site.retry.offset pr ∧ 0 < bs.length ∧ lossOff pr + bs.length ≤ (image pr).length ∧
    ((image pr).drop (lossOff pr)).take bs.length = bs := by
  cases pr <;> refine ⟨rfl,rfl,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩ <;> decide +kernel

end Quic.StreamAcked.Registered
