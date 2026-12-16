import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64FullLog
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

theorem joinLog {profile : Quic.Put24.Contract.Profile} {stream base written : Nat}
    {ack : Address} {fin : Bool} {offsets sizes : List Nat} {intervals : List Interval}
    {x y : List Event} {m u : Bytes} {h : Heap m p.extent} {g : Heap u p.extent}
    (st : h.start = g.start) (tp : h.top = g.top) (bs : h.blocks = g.blocks) (ls : h.freeList = g.freeList)
    (firstPart : DrainLog profile p stream intervals ack x)
    (secondPart : QueueLog p stream h offsets
      (retirePrefix (StreamAcknowledged.drain ack intervals).1.toNat base offsets sizes) y) :
    FullLog profile ⟨p,stream,offsets,sizes,base,written,ack,intervals,fin,g.start,g.top,
      (· ∈ g.blocks),g.freeList⟩
      (startTrace p ++ (x ++ (y ++
        (finishTrace p stream fin (StreamAcknowledged.drain ack intervals).1.toNat written ++ returnTrace p)))) := by
  refine ⟨x,y,m,h,st,tp,?_,ls,firstPart,secondPart,rfl⟩
  intro b
  change b ∈ h.blocks ↔ b ∈ g.blocks
  rw [bs]

theorem sizeLimit (a : Invocation) :
    (pending (streamKey a) (arena a a.initial)).length ≤ 6 := by
  rw [size_pending];exact a.input.ackCount

structure Completed (l : Load .linuxRV) (a : Invocation) (es : List Event) (r : RAMMachine) : Prop where
  scratch : Scratch r
  path : run l a es (a,r)
  ret : reg r .x10 = 0
  abi : registered.abi l a (a,r)
  calls : allCalls l a es r
  scope : ∀ ev ∈ es, eventAllowed .linuxRV (buffers a) ev
  outside : ∀ v : Address, untouched .linuxRV (buffers a) v →
    bytes a r v.toNat = bytes a a.initial v.toNat
  result : Outcome a.input.heap (streamKey a) a.input.offsets (arena a r)
  log : FullLog .linuxRV (publicKey a.input) es

theorem outside (ctl : Control a s) (same : bytes a t = bytes a s)
    (v : Address) (ok : untouched .linuxRV (buffers a) v) :
    bytes a t v.toNat = bytes a a.initial v.toNat := by
  have bad : ¬ allowed (buffers a) v := fun h => h.elim ok.1 ok.2
  rw [same];exact ctl.memory v bad

end Quic.StreamAdvance.RISCV64
