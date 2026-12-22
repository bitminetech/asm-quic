import Proofs.QuicFinishedMacRISCV64Hash

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.HkdfExtract (Delta)
open Quic.ExpandLabel (collect collect_eq)

theorem resSet (_pos : At p base s (set t next k v) off) (h : Resident p s t)
    (ok : tempReg k) : Resident p s (set t next k v) := h.set ok

theorem Resident.skip (h : Resident p s t) : Resident p s (skipped t x) := by
  refine ⟨h.sp.skip,h.tlsPtr.skip,h.outPtr.skip,?_,h.slots,h.headers.salt,h.headers.ikm⟩
  unfold skipped stage
  repeat apply Native.initialized_put
  exact h.init

theorem Resident.jump (h : Resident p s t) : Resident p s (jumped t x y) := by
  refine ⟨h.sp.jump,h.tlsPtr.jump,h.outPtr.jump,?_,h.slots,h.headers.salt,h.headers.ikm⟩
  unfold jumped stage
  repeat apply Native.initialized_put
  exact h.init

theorem resSave (_a : At p base s (store p t next (slot s i) 8 v) off)
    (h : Resident p s t) (e : Entry p base s perm) (lo : 28 ≤ i) (hi : i < 50) :
    Resident p s (store p t next (slot s i) 8 v) := by
  have d := storeDelta (t:=t) (next:=next) (d:=v) e (slotGrant e hi) (by omega) (by omega)
  exact ⟨h.sp.stored,h.tlsPtr.stored,h.outPtr.stored,initializedWrite h.init,
    Slots.save e h.slots (by omega) hi,h.headers.keep e d (by omega) (by omega) (by omega)⟩

structure Stable (p : Placement) (s t u : RAMMachine) : Prop where
  before : ∀ i < 224, (view p u).byteAt (offset (stack s) i) = (view p t).byteAt (offset (stack s) i)
  outside : Outside (bottom s) 1920 (view p t).byteAt (view p u).byteAt

theorem stableSave (_a : At p base s (store p t next (slot s i) 8 v) off)
    (e : Entry p base s perm) (lo : 28 ≤ i) (hi : i < 50) :
    Stable p s t (store p t next (slot s i) 8 v) := by
  have d := storeDelta (t:=t) (next:=next) (d:=v) e (slotGrant e hi) (by omega) (by omega)
  refine ⟨fun j hj => d.kept (floor e) (by omega) (by omega) (by omega),?_⟩
  exact fun a far => d.outside (floor e) (by omega) (by omega) (fun hit => far (narrow e hit))

theorem Stable.key (h : Stable p s t u) :
    collect (view p u).byteAt (offset (bottom s) 1656) 32 =
      collect (view p t).byteAt (offset (bottom s) 1656) 32 :=
  keySame (fun i _ hi => h.before i (by omega))

theorem Stable.message (h : Stable p s t u) :
    collect (view p u).byteAt (offset (bottom s) 1712) 32 =
      collect (view p t).byteAt (offset (bottom s) 1712) 32 := by
  apply collect_eq
  intro j hj
  have eq := h.before (192+j) (by omega)
  rw [localAddr,← Nat.add_assoc,← offsetPlus] at eq
  exact eq

theorem Stable.digest (h : Stable p s t u) (e : Entry p base s perm)
    (eq : Quic.MessageHash.Matches (view p t).byteAt (tls s) 616 (Quic.FinishedMac.digest (inputs (pointers base s) (count p s) (view p s).byteAt))) :
    Quic.MessageHash.Matches (view p u).byteAt (tls s) 616 (Quic.FinishedMac.digest (inputs (pointers base s) (count p s) (view p s).byteAt)) := by
  intro i hi
  have fit := hi
  rw [digestLength] at fit
  exact (h.outside _ (digestRange e.buffers fit).1).trans (eq i hi)

theorem Stable.hashed (h : Stable p s t u) (e : Entry p base s perm)
    (prev : Hashed (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt) :
    Hashed (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p u).byteAt :=
  ⟨h.key.trans prev.key,fun a lo far => (h.outside a lo).trans (prev.frame a lo far),h.digest e prev.digest⟩

theorem Stable.staged (h : Stable p s t u) (e : Entry p base s perm)
    (prev : Staged (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt) :
    Staged (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p u).byteAt :=
  ⟨h.key.trans prev.key,h.message.trans prev.message,h.digest e prev.digest,
   fun a lo far => (h.outside a lo).trans (prev.frame a lo far)⟩

end Quic.FinishedMac.RISCV64
