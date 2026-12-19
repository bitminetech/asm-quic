import Proofs.QuicAckFrameHeader
import Proofs.QuicAckFrameARM64Span

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

noncomputable def headerLog (p : Profile) (b : Buffers) {x : Input} (hv : Valid x) :=
  firstLog p b x ++
  delayFieldLog p b x (x.start+(firstBytes x).length) ++
  amountFieldLog p b hv (x.start+(delayBytes x).length) ++
  firstSpanFieldLog p b 0 x.first (x.start+(amountBytes hv).length)

theorem headerStep (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Route engine os.profile a.b (children a) (headerLog os.profile a.b h.valid) s t ∧
      At a t 448 ∧ Accum a x 0 (selected x).length (headerBytes h.valid) t := by
  obtain ⟨f1,f2,f3⟩ := headerFits h.valid ok
  obtain ⟨u,r,pu,c⟩ := firstField e z h p q ok
  obtain ⟨w,d,pw,b⟩ := delayField e z h pu c f1
  obtain ⟨y,g,py,k⟩ := amountField e z h pw b f2
  obtain ⟨t,h',pt,m⟩ := firstSpanField e z h py k (r := x.first) rfl h.valid.first f3
  exact ⟨t,((r.append d).append g).append h',pt,m⟩

end Quic.AckFrame.ARM64
