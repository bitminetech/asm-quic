import Proofs.QuicTPReadDispatch
import Proofs.QuicStreamDropRxWords

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint)

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur : Address} {wire : Wire}
    {q : Pending} {slots : List (Nat × Address)} {key d : Nat}

/-- The token bit requires a separate proof of the corresponding 16 staged bytes. -/
theorem LoopMemory.note (h : LoopMemory p b m t cur wire q slots)
    (known : key ≤ 16) (fresh : key ∉ q.seen) (other : key ≠ 2) :
    LoopMemory p b m t cur wire {q with seen := key :: q.seen} slots := by
  refine ⟨⟨⟨h.tracked.staged.words,h.tracked.staged.token⟩,
    List.nodup_cons.mpr ⟨fresh,h.tracked.unique⟩,?_,?_⟩,h.words,h.token,h.unread⟩
  · intro i inside
    rcases List.mem_cons.mp inside with rfl|past
    · exact known
    · exact h.tracked.known _ past
  · simp [h.tracked.token,Ne.symm other]

theorem Geometry.connectionRead (g : Geometry p b) (fit : d+8 ≤ extent) :
    inside b.record (b.connection + BitVec.ofNat 64 d) 8 :=
  inside_offset g.record fit (by decide)

theorem Geometry.connectionFit (g : Geometry p b) (fit : d+8 ≤ extent) :
    (b.connection + BitVec.ofNat 64 d).toNat + 8 ≤ 2^64 :=
  subvalid g.record (g.connectionRead fit)

theorem Geometry.connectionAligned (g : Geometry p b) (fit : d+8 ≤ extent) (al : d%8 = 0) :
    (b.connection + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have pos : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat + d :=
    offset_nat g.record fit (by decide)
  rw [pos,Nat.add_mod,g.connectionAlign,al]

theorem LoopMemory.connectionWord (h : LoopMemory p b m t cur wire q slots)
    (g : Geometry p b) (fit : d+8 ≤ extent) :
    wordAt t (b.connection + BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (readLE (view m b.connection) d 8) := by
  have pos : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat + d :=
    offset_nat g.record fit (by decide)
  rw [wordAt,pos]
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  rw [Nat.add_assoc]
  exact h.record g (d+i) (by omega)

theorem LoopMemory.roleWord (h : LoopMemory p b m t cur wire q slots)
    (g : Geometry p b) (valid : Valid (view m b.connection)) :
    wordAt t (b.connection+16) = BitVec.ofNat 64 (context (view m b.connection)).server.toNat := by
  rw [show (16 : Address) = BitVec.ofNat 64 16 from rfl,h.connectionWord g (by decide)]
  have hi := valid.role
  unfold context
  generalize readLE (view m b.connection) 16 8 = v at *
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem lengthZero (n : Varint) : BitVec.ofNat 64 n.val = 0 ↔ n.val = 0 := by
  rw [← BitVec.toNat_inj,number_nat]
  rfl

theorem roleZero (server : Bool) : BitVec.ofNat 64 server.toNat = 0 ↔ server = false := by
  cases server <;> decide

end Quic.TPRead.Registered
