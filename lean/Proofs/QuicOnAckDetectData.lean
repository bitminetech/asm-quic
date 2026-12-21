import Proofs.QuicOnAckDetectLink
import Proofs.QuicOnAckGoneNode
import Proofs.QuicStreamAdvanceDrain
import Expected.QuicDetectLossStorage

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring Snapshot Handler Progress Input Storage requestBytes)
open Quic.RangesAdd (readWord)

structure DetectData (p : Profile) (b : Buffers) (x : DetectLoss.Expected.Input)
    (r : Ring) (m : Bytes) where
  snapshot : Snapshot b.extent b.conn r m x
  heap : x.occupied ≠ [] →
    let heap := HeapAlloc.readLE m HeapAlloc.heapOffsetField 8
    heap ≤ r.base ∧ (0 < r.historyCapacity → heap ≤ r.historyBase)
  handler : ∀ {i u slot}, Progress b.extent b.conn x m i u →
    x.occupied[i]? = some slot → DetectLoss.retireSlot x slot = true →
      Handler (detectBuffers p b) b.conn slot u

def DetectInput (p : Profile) (b : Buffers) (x : DetectLoss.Expected.Input)
    (r : Ring) (m : Bytes) :=
  ∀ u, RecordGone.Same b.extent u (arenaBytes b m) → DetectData p b x r u

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)} {v : Address}
  {x : DetectLoss.Expected.Input} {r : Ring}

theorem detectField (g : Geometry p b) {j : Nat} {w : Address}
    (h : Installed p b m t slots) (atWord : (detectArgOffset p+j,w) ∈ slots) :
    (readWord (requestBytes t (detectBuffers p b)) j).toNat = w.toNat := by
  have eq := h.value _ _ atWord
  have addr := (h.aligned _ _ atWord).2.1
  have base : (detectArg p b).toNat = (b.fp p).toNat + detectArgOffset p :=
    offset_nat g.frameValid (d := detectArgOffset p) (w := 16)
      (by change _ ≤ frame p;cases p <;> decide) (by decide)
  rw [StreamAdvance.wordNat,← eq,wordAt,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Quic.StreamDropRx.readLE_bound _ _ 8)]
  apply Quic.StreamDropRx.readLE_agree
  intro i _
  change t ((detectArg p b).toNat+(j+i)) = t ((cell p b (detectArgOffset p+j)).toNat+i)
  simp only [addr,base,Nat.add_assoc]

theorem Installed.detector (h : Installed p b m t (detectSlots p b v slots))
    (g : Geometry p b) (node : NodeTable b m) (space : x.space = v.toNat)
    (data : DetectInput p b x r m) :
    ∃ input : Input t (detectBuffers p b),
      Storage input ∧ input.c = b.conn ∧ input.x = x ∧ input.ring = r := by
  let d := data _ (h.relative g)
  have tab := h.node g node
  have c := detectField (j := 0) (w := BitVec.ofNat 64 b.conn) g h (by simp [detectSlots])
  have small : (BitVec.ofNat 64 b.conn).toNat = b.conn := by
    have := g.extent
    have := g.conn
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨x,r,b.conn,c.trans small,(detectField (j := 8) g h List.mem_cons_self).trans space.symm,
    ⟨rfl,?_⟩,?_,⟨g.connAlign,g.conn⟩,?_,?_,g.fixed,tab.live,
    fun _ => d.snapshot,fun _ prev pos lost => d.handler prev pos lost⟩,d.heap,rfl,rfl,rfl⟩
  · change 0+928 ≤ b.extent
    have := g.fixed
    have := g.conn
    omega
  · rw [StreamAdvance.wordNat];exact tab.size
  · rw [StreamAdvance.wordNat,StreamAdvance.wordNat];exact tab.table
  · simp only [StreamAdvance.wordNat];exact tab.index

end Quic.OnAck.Registered
