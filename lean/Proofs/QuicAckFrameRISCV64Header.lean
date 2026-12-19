import Proofs.QuicAckFrameHeader
import Proofs.QuicAckFrameRISCV64Span

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

noncomputable def headerLog (b : Buffers) {x : Input} (hv : Valid x) :=
  firstLog b x ++
  delayFieldLog b x (x.start+(firstBytes x).length) ++
  amountFieldLog b hv (x.start+(delayBytes x).length) ++
  firstSpanFieldLog b 0 x.first (x.start+(amountBytes hv).length)

theorem headerStep (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Route engine .linuxRV a.b (children a z) (headerLog a.b h.valid) s t ∧
      At (a := a) l t 432 ∧ Accum a x 0 (selected x).length (headerBytes h.valid) t := by
  obtain ⟨f1,f2,f3⟩ := headerFits h.valid ok
  obtain ⟨u,r,pu,c⟩ := firstField e z h p q ok
  obtain ⟨w,d,pw,b⟩ := delayField e z h pu c f1
  obtain ⟨y,g,py,k⟩ := amountField e z h pw b f2
  obtain ⟨t,h',pt,m⟩ := firstSpanField e z h py k (r := x.first) rfl h.valid.first f3
  exact ⟨t,((r.append d).append g).append h',pt,m⟩

end Quic.AckFrame.RISCV64
