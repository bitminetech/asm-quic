import Expected.QuicFramesOutRISCV64AppCall
import Proofs.QuicFramesOutRISCV64AppUnique
import Proofs.QuicFramesOutRISCV64Launch
import Proofs.QuicFramesOutAppPermissions
import Proofs.QuicFramesOutAppEffect
import Proofs.QuicFramesOutAppInput

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}

structure AtApp (a : Invocation) (m : Bytes) (q : Quic.FramesOut.State) (s : RAMMachine) : Prop
    extends Launched a m (appSlots .linuxRV a.b q (dataSlots a)) .application s where
  arena : HasWord s 10 (a.b.arena)
  request : HasWord s 11 (scratchAt .linuxRV a.b 0)
  packet : HasWord s 12 (a.b.packet)
  output : HasWord s 13 (appOutput a.b q.app.wire.length)
  report : HasWord s 14 (scratchAt .linuxRV a.b 32)
  data : DataView .linuxRV a.b (bytes a a.initial) m q
  fixed : FixedGate a.b q.app.gate
  unseen : ∀ i, q.app.changed i = none

theorem appLocation (a : Invocation) :
    a.b.entry + 850 = a.b.entry + BitVec.ofNat 64 (Call.application.next .linuxRV) := by
  rfl

theorem appLocated (e : Loaded l a) (z : AppImage a d) :
    AppFrames.Registered.Located (a.calls (appSite .linuxRV)) d.calls
      (appBuf .linuxRV a.b q (a.b.entry+850) d.targets) :=
  ⟨Call.application.target e.located,resume_eq e .application,z.target⟩

theorem AtApp.linked (d : AppMap .linuxRV) (h : AtApp a m q s) (e : Loaded l a) :
    AppFrames.Registered.callerBinding (a.calls (appSite .linuxRV))
      (appBuf .linuxRV a.b q (a.b.entry+850) d.targets) (mappedRead a.physical s)
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  apply appLinked e.geometry e.incoming.1 e.located e.link im
  · intro v n hit i hi
    exact (e.executable _ (offset_in e.geometry.code hit hi))
  · exact h.data.room

end Quic.FramesOut.RISCV64
