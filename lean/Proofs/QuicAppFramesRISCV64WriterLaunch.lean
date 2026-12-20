import Proofs.QuicAppFramesRISCV64Staging
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


variable {m : Bytes} {job : Stream} {next : Address} {layout : WriterMap .linuxRV}

theorem enterWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : BeforeWriter l a m q job next s) :
    let t := callStep l.actualEntry (callOffset .stream) (a.b.child .stream) s
    Path engine .linuxRV a.b [callEvent a.b .stream] s t ∧
      AtWriter a m q job (dataSlots a) t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath .stream e act.atSite z.aligned
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  exact ⟨path,f,h.bank,pc,sp.callKeep (by decide),ret,h.arena.callKeep (by decide),
    h.request.callKeep (by decide),h.packet.callKeep (by decide),
    h.output.callKeep (by decide),h.report.callKeep (by decide)⟩

end Quic.AppFrames.RISCV64
