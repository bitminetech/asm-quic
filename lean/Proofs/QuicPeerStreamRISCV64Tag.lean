import Proofs.QuicPeerStreamRISCV64Cursor

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {k : Nat}

theorem tagCell (e : Loaded load a) :
    Cell .linuxRV a.b (a.b.localBase .linuxRV + 16) := by
  apply e.geometry.cell (d := localAt .linuxRV + 16)
  · rw [Geometry.local_eq,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · decide
  · decide

theorem tagNat (e : Loaded load a) :
    (a.b.localBase .linuxRV + 16).toNat = (a.b.localBase .linuxRV).toNat + 16 :=
  Quic.HeapAlloc.Registered.offset_nat (r := ⟨a.b.localBase .linuxRV,24⟩) (d := 16) (w := 8)
    (subvalid e.geometry.stack (localInside e.geometry)) (by change 16 + 8 ≤ 24; decide) (by decide)

theorem protect_tag (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (Quic.StreamFree.Registered.written m ((buffers a).localBase .linuxRV + 16) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 13 at hi
  have eq : Registered.frame .linuxRV = 144 := by rfl
  have ofs : localAt .linuxRV = 112 := by rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  unfold buffers at *
  rw [addr,tagNat e,pos,ofs]
  omega
theorem preparedStores (e : Loaded load a) (c : Shifted a m s)
    (store : bytes a t = Quic.StreamFree.Registered.written
      (Quic.StreamFree.Registered.written (bytes a s) (a.b.lookupOut .linuxRV) (BitVec.ofNat 64 (4*k + initiator a.input)))
      (a.b.localBase .linuxRV + 16) 0) :
    View (buffers a) (bytes a t) m ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
    Prepared .linuxRV a.input k (bytes a t) := by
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

end Quic.PeerStream.RISCV64
