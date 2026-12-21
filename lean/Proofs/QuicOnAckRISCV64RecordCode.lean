import Proofs.QuicOnAckRISCV64AtRecord

noncomputable section
namespace Quic.OnAck.RISCV64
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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtRecord.linked (h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) :
    let d := a.calls (k.call.index .linuxRV)
    RecordAt.Registered.LinkedCall .linuxRV d (mappedRead a.physical s) ∧
    inside (a.b.code .linuxRV) d.actualCall (RecordAt.Registered.callExtent .linuxRV) ∧
    (Quic.Baseline.Region.mk (recordOut .linuxRV a.b) 8).Disjoint ⟨d.actualCall, RecordAt.Registered.callExtent .linuxRV⟩ := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  exact k.linked e.geometry e.incoming.1 e.located e.link im

theorem AtRecord.pcEq (h : AtRecord (origin := origin) a m slots k i s) : s.regs.get? .PC = some (a.b.child .recordAt) := by
  rw [h.pc]
  cases k <;> rfl

theorem AtRecord.writable (_h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) :
    canWrite a.b (recordOut .linuxRV a.b) 8 :=
  ⟨by decide,e.geometry.cellAlign (d := 168) (by decide) (by decide),
    .inr e.geometry.recordOutHit⟩

theorem AtRecord.reserved (h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) (z : RecordImage a) :
    ∀ i < 8, ¬ z.footprint (a.physical (recordOut .linuxRV a.b) + BitVec.ofNat 64 i).toNat := by
  intro i hi
  rw [← e.writeLinear _ _ (h.writable e) i hi]
  exact z.reserve _ hi

end Quic.OnAck.RISCV64
