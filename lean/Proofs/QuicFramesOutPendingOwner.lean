import Proofs.QuicFramesOutPendingPublic

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.Expected.AppPending.Baseline (Public PublicSlot PublicConnection Arguments publicInputs)
open Quic.Expected.AppPending (read64 slotAddress)
open Quic.AppFrames.Registered (head entry)
variable {w : Word} {r : Address}



set_option maxHeartbeats 800000

/-- The selected connection and every member of its list carry matching live
    generations. These are words of the initial state, before any calls. -/
structure ListOwner (b : Buffers) (w : Word) : Prop where
  live : ∃ i : Nat, i < (w (b.arena + 920)).toNat ∧
    b.connOffset = (w (b.arena + 912)).toNat + i * 2520 ∧
    ((w b.connection) >>> 32).truncate 32 = 1 ∧
    ∀ x ∈ b.slots, x.index.toNat < (w (b.arena + 936)).toNat ∧
      ((w (b.stream x.index)) >>> 32).truncate 32 = 1 ∧
      (w (b.stream x.index + 8)).toNat = i ∧
      (w (b.stream x.index + 16)).truncate 32 = (w b.connection).truncate 32

theorem Geometry.connSmall (g : Geometry p b) :
    (BitVec.ofNat 64 b.connOffset).toNat = b.connOffset := by
  have := g.conn
  have := g.tableEnd
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Geometry.tableSmall (g : Geometry p b) :
    (BitVec.ofNat 64 b.table).toNat = b.table := by
  obtain ⟨n,_,hi,eq,_⟩ := g.table
  unfold StreamAt.tableOffset at eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Geometry.arenaRead (g : Geometry p b) {i : Nat} (fit : i + 8 ≤ 1480) :
    inside b.state (b.arena + BitVec.ofNat 64 i) 8 := by
  have := g.connStart
  have := g.conn
  have := g.tableEnd
  exact inside_offset g.state (by change i + 8 ≤ b.q.arena;omega) (by decide)

theorem PendingReads.owned {mem : Byte} (same : PendingReads b w mem) (g : Geometry p b)
    (h : Inputs b w) (owner : ListOwner b w) (r : Address) :
    Expected.AppPending.Baseline.OwnedState mem (pendingKey p b r w) := by
  obtain ⟨i,hi,offset,gen,belongs⟩ := owner.live
  have conn : read64 mem b.connection = w b.connection := by
    simpa using same.conn g (d := 0) (by decide)
  refine ⟨same.chain g (fun _ hx => hx) h.chain,i,?_,?_,?_,?_⟩
  · change i < (read64 mem (b.arena+920)).toNat
    rw [same.same _ (show inside b.state (b.arena + 920) 8 from g.arenaRead (i := 920) (by decide))]
    exact hi
  · change (BitVec.ofNat 64 b.connOffset).toNat = (read64 mem (b.arena+912)).toNat + i*2520
    rw [g.connSmall,same.same _ (show inside b.state (b.arena + 912) 8 from
      g.arenaRead (i := 912) (by decide))]
    exact offset
  · change ((read64 mem b.connection) >>> 32).truncate 32 = 1
    rw [conn,gen]
  · intro index hin
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hin
    change let ptr := slotAddress (b.arena + BitVec.ofNat 64 b.table) (pendingIndex x)
           (pendingIndex x).toNat < (read64 mem (b.arena+936)).toNat ∧
             ((read64 mem ptr) >>> 32).truncate 32 = 1 ∧
             (read64 mem (ptr+8)).toNat = i ∧
             (read64 mem (ptr+16)).truncate 32 = (read64 mem b.connection).truncate 32
    have first : read64 mem (b.stream x.index) = w (b.stream x.index) := by
      simpa using same.slot g hx (d := 0) (by decide)
    dsimp only
    rw [pendingPtr,pendingIndex_nat,conn,first,
      same.same _ (show inside b.state (b.arena + 936) 8 from g.arenaRead (i := 936) (by decide)),
      show read64 mem (b.stream x.index+8) = w (b.stream x.index+8) from
        same.slot g hx (d := 8) (by decide),
      show read64 mem (b.stream x.index+16) = w (b.stream x.index+16) from
        same.slot g hx (d := 16) (by decide)]
    exact belongs x hx

end Quic.FramesOut.Registered
