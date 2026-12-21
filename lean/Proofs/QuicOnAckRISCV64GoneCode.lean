import Proofs.QuicOnAckRISCV64AtGone
import Proofs.QuicOnAckGonePerm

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

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtGone.incoming (h : AtGone a m slots v s) (e : Loaded l a) :
    RecordGone.Registered.callerBinding (a.calls (Call.retire.index .linuxRV)) (goneBuffers .linuxRV a.b) (mappedRead a.physical s) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  exact goneCaller e.geometry e.incoming.1 e.located e.link im

theorem AtGone.stable (h : AtGone a m slots v s) : GoneStable a s :=
  h.frame.platform

theorem AtGone.image (h : AtGone a m slots v s) (e : Loaded l a) (z : GoneImage a) :
    readsImage (mappedRead a.physical s) (a.calls (Call.retire.index .linuxRV)).actualEntry (RecordGone.Registered.fetchImage .linuxRV) := by
  intro i hi
  rw [← z.image i hi]
  rw [← Call.retire.target e.located]
  let text := (goneBuffers .linuxRV a.b).code .linuxRV
  have pos : i < text.size := by exact hi
  have hit := offset_in z.installed.1 (show inside text text.base text.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) pos
  have fixed := h.frame.ram _ (z.protectedCode _ hit)
  unfold mappedRead
  erw [fixed];rfl

end Quic.OnAck.RISCV64
