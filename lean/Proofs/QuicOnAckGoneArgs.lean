import Proofs.QuicOnAckRecordLink
import Expected.QuicRecordGoneContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)

def goneSlots (p : Profile) (b : Buffers) (v : Address) (slots : List (Nat × Address)) :=
  (recordInOffset p+16,1)::(recordInOffset p+8,v)::(recordInOffset p,BitVec.ofNat 64 b.conn)::slots

def goneBuffers (p : Profile) (b : Buffers) : RecordGone.Registered.Buffers :=
  ⟨b.child .gone,b.arena,recordIn p b,childSP p b,b.entry+BitVec.ofNat 64 (Call.retire.next p),b.extent⟩

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)} {v : Address}

theorem recordInValid (g : Geometry p b) : (Region.mk (recordIn p b) 24).Valid :=
  Quic.StreamFree.Registered.subvalid g.scratch
    (g.frameWord (off := recordInOffset p) (by cases p <;> decide) (by decide))

theorem requestField (g : Geometry p b) {j : Nat} {w : Address}
    (h : Installed p b m t slots) (atWord : (recordInOffset p+j,w) ∈ slots) :
    RecordGone.readLE (RecordGone.Registered.requestBytes t (goneBuffers p b)) j 8 = w.toNat := by
  have eq := h.value _ _ atWord
  have addr := (h.aligned _ _ atWord).2.1
  have base : (recordIn p b).toNat = (b.fp p).toNat + recordInOffset p :=
    offset_nat g.frameValid (d := recordInOffset p) (w := 24)
      (by change _ ≤ frame p;cases p <;> decide) (by decide)
  rw [← eq,wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show Quic.HeapAlloc.readLE t (cell p b (recordInOffset p+j)).toNat 8 < 2^64 from Quic.StreamDropRx.readLE_bound _ _ 8)]
  apply Quic.StreamDropRx.readLE_agree
  intro i _
  change t ((recordIn p b).toNat+(j+i)) = t ((cell p b (recordInOffset p+j)).toNat+i)
  simp only [addr,base,Nat.add_assoc]

theorem Installed.request (h : Installed p b m t (goneSlots p b v slots)) (g : Geometry p b) :
    let arg := RecordGone.Registered.requestBytes t (goneBuffers p b)
    RecordGone.request arg = ⟨b.conn,v.toNat,true⟩ ∧ RecordGone.readLE arg 16 8 = 1 := by
  have c := requestField (j := 0) (w := BitVec.ofNat 64 b.conn) g h (by simp [goneSlots])
  have off := requestField (j := 8) (w := v) g h (by simp [goneSlots])
  have yes := requestField (j := 16) (w := 1) g h List.mem_cons_self
  have small : (BitVec.ofNat 64 b.conn).toNat = b.conn := by
    have := g.extent
    have := g.conn
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [RecordGone.request,c,off,yes,small]
  exact ⟨rfl,rfl⟩

end Quic.OnAck.Registered
