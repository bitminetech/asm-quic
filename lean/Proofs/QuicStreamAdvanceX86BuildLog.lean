import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86FullLog
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

theorem joinLog {profile : Quic.Put24.Contract.Profile} {stream base written : Nat}
    {ack : Address} {fin : Bool} {offsets sizes : List Nat} {intervals : List Interval}
    {x y : List Event} {m u : Bytes} {h : Heap m p.extent} {g : Heap u p.extent}
    (st : h.start = g.start) (tp : h.top = g.top) (bs : h.blocks = g.blocks) (ls : h.freeList = g.freeList)
    (firstPart : DrainLog profile p stream intervals ack x)
    (secondPart : QueueLog p stream h offsets
      (retirePrefix (StreamAcknowledged.drain ack intervals).1.toNat base offsets sizes) y) :
    FullLog profile ⟨p,stream,offsets,sizes,base,written,ack,intervals,fin,g.start,g.top,
      (· ∈ g.blocks),g.freeList⟩
      (prologueTrace p ++ (x ++ (y ++
        (finishTrace p stream fin (StreamAcknowledged.drain ack intervals).1.toNat written ++ returnTrace p)))) := by
  refine ⟨x,y,m,h,st,tp,?_,ls,firstPart,secondPart,rfl⟩
  intro b
  change b ∈ h.blocks ↔ b ∈ g.blocks
  rw [bs]

theorem sizeLimit (a : Invocation os) :
    (pending (streamKey a) (arena a a.initial)).length ≤ 6 := by
  rw [size_pending];exact a.input.ackCount

structure Completed (l : Load os.profile) (a : Invocation os) (es : List Event) (r : Cpu) : Prop where
  path : run l a es r
  ret : r.regs.rax = 0
  abi : (registered os).abi l a r
  calls : allCalls l a es r
  scope : ∀ ev ∈ es, eventAllowed os.profile (buffers a) ev
  outside : ∀ v : Address, untouched os.profile (buffers a) v →
    bytes r.mem v.toNat = bytes a.initial.mem v.toNat
  result : Outcome a.input.heap (streamKey a) a.input.offsets (arena a r)
  log : FullLog os.profile (publicKey a.input) es

theorem outside (ctl : Control a s) (same : bytes t.mem = bytes s.mem)
    (v : Address) (ok : untouched os.profile (buffers a) v) :
    bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  have bad : ¬ allowed os (buffers a) v := fun h => h.elim ok.1 ok.2
  rw [same,bytes_address,bytes_address,ctl.memory v bad]

end Quic.StreamAdvance.X86_64
