import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Staging

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap .linuxRV} {tag : Address}

theorem enterWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : BeforeWriter l a m q job sel tag s) :
    let t := callStep l.actualEntry (callOffset .data) (a.b.child .frame) s
    Path engine .linuxRV a.b [callEvent a.b .data] s t ∧
      AtWriter a m q job (stagedSlots a tag) t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath .data e act.atSite z.aligned
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  exact ⟨path,f,h.bank,pc,sp.callKeep (by decide),ret,h.arena.callKeep (by decide),
    h.stream.callKeep (by decide),h.request.callKeep (by decide),h.packet.callKeep (by decide),
    h.output.callKeep (by decide),h.report.callKeep (by decide)⟩

def setupWriterLog (b : Buffers) : List Event :=
  stageStreamLog b ++
  stageConnectionLog b ++
  stageCapacityLog b ++
  stageArgumentsLog b ++ [callEvent b .data]

theorem prepareWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected l a m q job sel s)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ tag v, let t := callStep l.actualEntry (callOffset .data) (a.b.child .frame) v
             BeforeWriter l a m q job sel tag v ∧
             AtWriter a m q job (stagedSlots a tag) t ∧
             Path engine .linuxRV a.b (setupWriterLog a.b) s t ∧
             Scoped .linuxRV a.b (setupWriterLog a.b) := by
  obtain ⟨tag,u1,r1,h1,hf1⟩ := stageStream e src data
  obtain ⟨u2,r2,h2,hf2⟩ := stageConnection e h1 data
  obtain ⟨u3,r3,h3,hf3⟩ := stageCapacity e h2 data
  obtain ⟨v,r4,h4,hf4⟩ := stageArguments e h3 data
  obtain ⟨r5,h5⟩ := enterWriter e z h4
  exact ⟨tag,v,h4,h5,(((r1.append r2).append r3).append r4).append r5,
    (((hf1.append hf2).append hf3).append hf4).append (callScope e .data)⟩

end Quic.StreamOut.RISCV64
