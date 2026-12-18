import Proofs.QuicPeerStreamARM64Cursor

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {k : Nat}

theorem tagCell (e : Loaded load a) :
    Cell os.profile a.b (a.b.localBase os.profile + 16) := by
  apply e.geometry.cell (d := localAt os.profile + 16)
  · rw [Geometry.local_eq,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · cases os <;> decide
  · cases os <;> decide

theorem tagNat (e : Loaded load a) :
    (a.b.localBase os.profile + 16).toNat = (a.b.localBase os.profile).toNat + 16 :=
  Quic.HeapAlloc.Registered.offset_nat (r := ⟨a.b.localBase os.profile,24⟩) (d := 16) (w := 8)
    (subvalid e.geometry.stack (localInside e.geometry)) (by change 16 + 8 ≤ 24; decide) (by decide)

theorem protect_tag (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (Quic.StreamFree.Registered.written m ((buffers a).localBase os.profile + 16) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 12 at hi
  have eq : Registered.frame os.profile = 128 := by cases os <;> rfl
  have ofs : localAt os.profile = 96 := by cases os <;> rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  unfold buffers at *
  rw [addr,tagNat e,pos,ofs]
  omega
theorem preparedStores (e : Loaded load a) (c : Control a m s)
    (store : bytes t.mem = Quic.StreamFree.Registered.written
      (Quic.StreamFree.Registered.written (bytes s.mem) (a.b.lookupOut os.profile) (BitVec.ofNat 64 (4*k + initiator a.input)))
      (a.b.localBase os.profile + 16) 0) :
    View (buffers a) (bytes t.mem) m ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    Prepared os.profile a.input k (bytes t.mem) := by
  have out := outputCell e
  have tag := tagCell e
  rw [store]
  refine ⟨(c.view.stack e.geometry out.read _).stack e.geometry tag.read _,
    protect_tag e (protect_lookup e c.spill _) _,?_,?_,wordWritten _ _ _⟩
  · rw [wordPreserved,wordPreserved]
    · exact c.owner
    · exact .inr (Nat.le_of_eq (lookupWord e.geometry).2.1.symm)
    · right; rw [tagNat e]; omega
  · rw [wordPreserved,wordWritten]
    right
    rw [tagNat e,(lookupWord e.geometry).2.1]
    omega

end Quic.PeerStream.ARM64
