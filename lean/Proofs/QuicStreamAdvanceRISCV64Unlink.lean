import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Last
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

def unlinkTrace (p : Buffers) (k off : Nat) (empty : Bool) : List Event :=
  let prefixTrace := moveBaseTrace p k ++ (linkTrace p off ++ (moveHeadTrace p k ++ lastTrace p k))
  if empty then prefixTrace ++ zeroTailTrace p k else prefixTrace

theorem removeChunk (e : Loaded l a) (ctl : Control a s) (pc : Located a s 102)
    (view : View (buffers a) (arena a s) m)
    {h : Heap m (buffers a).extent} {off : Nat} {rest : List Nat}
    (q : Queue h (streamKey a) (off :: rest))
    (held : Held a s off) (ptr : HasWord s 7 (chunkPtr (buffers a) off))
    (endPos : HasWord s 12 (BitVec.ofNat 64 (boundary (streamKey a) m off))) :
    let k := streamKey a
    ∃ t, Segment a d (unlinkTrace (buffers a) k off rest.isEmpty) s t ∧ Located a t 122 ∧
      Control a t ∧ Held a t off ∧ View (buffers a) (arena a t) (unlink k m off rest) := by
  let p := buffers a
  let k := streamKey a
  let moved := (advanceBase k (boundary k m off)).apply m
  let updated := (detach k rest).apply moved
  obtain ⟨_,fit,align⟩ := StreamDrop.chain_payload_bounds q.chain (off := off) (by simp)
  obtain ⟨link,small,last⟩ := nextLink q
  obtain ⟨s1,h1,p1,c1,v1,b1,ptr1⟩ := moveBase (d := d) e ctl pc view held ptr endPos
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (boundarySmall q)] at v1
  have step : View p (arena a s1) moved := v1
  obtain ⟨s2,h2,p2,c2,m2,b2,word⟩ := readLink (d := d) e c1 p1 step b1 ptr1 align fit link
  have v2 : View p (arena a s2) moved := by unfold arena;rw [m2];exact step
  obtain ⟨s3,h3,p3,c3,v3,b3,word'⟩ := moveHead (d := d) e c2 p2 v2 b2 word
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at v3
  obtain ⟨s4,h4,p4,c4,m4,b4⟩ := testLast (d := d) e c3 p3 b3 word'
  have v4 : View p (arena a s4) updated := by unfold arena;rw [m4];exact v3
  have path := h1.append (h2.append (h3.append h4))
  have z := (realZero small).trans last
  simp only [z] at p4
  dsimp only [unlink,unlinkTrace]
  by_cases empty : rest.isEmpty = true
  · rw [if_pos empty] at p4
    rw [if_pos empty,if_pos empty]
    obtain ⟨t,h5,pt,ct,vt,bt⟩ := zeroTail (d := d) e c4 p4 v4 b4
    exact ⟨t,path.append h5,pt,ct,bt,vt⟩
  · rw [if_neg empty] at p4
    rw [if_neg empty,if_neg empty]
    exact ⟨s4,path,p4,c4,b4,v4⟩

end Quic.StreamAdvance.RISCV64
