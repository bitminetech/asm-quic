import Proofs.QuicOnAckRISCV64RecordBack

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


def recordRoute (α : Type) (a : Invocation) (k : Pass) :
    List (Observation (Sum SpaceLog (Sum RecordLog α))) :=
  [Observation.step (callEvent a.b k.call),.nested .recordAt (.inr (.inl (recordTrace a.b k)))]

theorem lookupRecord (e : Loaded l a) (z : RecordImage a) (rest : Children RAMMachine)
    {q : Request} {m : Bytes} {slots : List (Nat × Address)} (k : Pass)
    {i : Address} (scan : Scannable a.b m i)
    (act : Active (origin := origin) l a q s (callOffset k.call))
    (bank : Installed .linuxRV a.b m (bytes a s) (recordSlots slots i))
    (fresh : ∀ d ∈ slots.map Prod.fst, 168+8 ≤ d ∨ d+8 ≤ 168)
    (conn : HasWord s 10 a.b.connection)
    (arg : HasWord s 11 (recordIn .linuxRV a.b))
    (out : HasWord s 12 (recordOut .linuxRV a.b)) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a rest)) (recordRoute rest.Log a k) s t ∧
      Active (origin := origin) l a q t (callOffset k.call + 4) ∧
      Installed .linuxRV a.b m (bytes a t) ((168,(recordInput a.b m i).word)::slots) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧ (∀ v, HasWord s 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord s 24 v → HasWord t 24 v) := by
  obtain ⟨edge,child⟩ := enterRecord (k := k) e z act bank conn arg out
  obtain ⟨t,call,ev⟩ := child.run e z scan rest
  exact ⟨t,.append (.block edge (callScope e k.call)) call,recordBack act e fresh child ev⟩

end Quic.OnAck.RISCV64
