import Proofs.QuicOnAckRISCV64AtSpace

noncomputable section
namespace Quic.OnAck.RISCV64
variable {prior : Quic.RISCV64.LinuxRAM.RAMMachine}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : SpaceID}
open Quic.StreamFree.Registered (readsImage)

theorem AtSpace.linked (h : AtSpace (origin := prior) a m slots k s) (e : Loaded l a) :
    Space.Registered.LinkedCall .linuxRV (a.calls (k.call.index .linuxRV)) (mappedRead a.physical s)
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) (spaceOut .linuxRV a.b) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  apply k.linked e.geometry e.incoming.1 e.located e.link im
  intro v n hit i hi
  exact (e.executable _ (offset_in e.geometry.code hit hi))

theorem AtSpace.pcEq (h : AtSpace (origin := prior) a m slots k s) : s.regs.get? .PC = some (a.b.child .space) := by
  rw [h.pc]
  cases k <;> rfl

theorem AtSpace.writable (_h : AtSpace (origin := prior) a m slots k s) (e : Loaded l a) :
    canWrite a.b (spaceOut .linuxRV a.b) 8 :=
  ⟨by decide,e.geometry.cellAlign (d := 184) (by decide) (by decide),
    .inr e.geometry.spaceOutHit⟩

theorem AtSpace.reserved (h : AtSpace (origin := prior) a m slots k s) (e : Loaded l a) (z : SpaceImage a) :
    ∀ i < 8, ¬ z.footprint (a.physical (spaceOut .linuxRV a.b) + BitVec.ofNat 64 i).toNat := by
  intro i hi
  rw [← e.writeLinear _ _ (h.writable e) i hi]
  exact z.reserve _ hi

end Quic.OnAck.RISCV64
