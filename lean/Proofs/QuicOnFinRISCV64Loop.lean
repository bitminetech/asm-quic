import Proofs.QuicOnFinRISCV64Iteration

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


def copyLog (base : Address) (s : RAMMachine) : Nat → List Event
  | 0 => []
  | i+1 => copyLog base s i ++ stepLog base s i

theorem copyLength (base : Address) (s : RAMMachine) (n : Nat) :
    (copyLog base s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copyLog,List.length_append,ih];rfl

theorem copyWire (e : Entry p base s perm) (h : Loop p base s t 0)
    (ok : Quic.OnFin.length (pointers base s) = 32) (hi : i ≤ 32) :
    ∃ u, Path base t (copyLog base s i) u ∧ Loop p base s u i := by
  induction i with
  | zero => exact ⟨_,.done _,h⟩
  | succ i ih =>
    obtain ⟨u,path,r⟩ := ih (by omega)
    obtain ⟨v,tail,f⟩ := copyStep e r (by omega) ok
    exact ⟨v,path.trans tail,f⟩

theorem awayStack (e : Entry p base s perm) (hi : i < 24) (hj : j < 8) :
    within (bottom s) 2112 (offset (slot s i) j) := by
  apply narrow e
  rw [slot,offsetPlus]
  exact (floor e).absolute (by omega)

theorem storeData (e : Entry p base s perm) (hi : i < 24)
    (same : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt) :
    Outside (bottom s) 2112 (view p s).byteAt (view p (store p t next (slot s i) 8 v)).byteAt := by
  intro a ha
  refine (outside e (slotGrant e hi) v ?_).trans (same _ ha)
  intro j hj eq
  rw [eq] at ha
  exact ha (awayStack e hi hj)

theorem Staged.storeCount (e : Entry p base s perm) (h : Staged p base s t 32) :
    Staged p base s (store p t next (slot s 22) 8 32) 32 := by
  have prev (i j : Nat) (hi : 8 * i + j < 176) :
      (view p (store p t next (slot s 22) 8 32)).byteAt (offset (slot s i) j) =
      (view p t).byteAt (offset (slot s i) j) := by
    apply outside e (slotGrant e (by decide))
    intro l hl eq
    rw [slot,slot,offsetPlus,offsetPlus] at eq
    have := offsetInj (by omega) (by omega) eq
    omega
  exact ⟨⟨h.sp.stored,Slots.save e h.slots (by decide) (by decide),
    storeData e (by decide) h.data,(collect_eq (fun j hj => prev 14 j (by omega))).trans h.mac⟩,
    fun j hj => (prev 18 j (by omega)).trans (h.copied j hj)⟩

end Quic.OnFin.RISCV64
