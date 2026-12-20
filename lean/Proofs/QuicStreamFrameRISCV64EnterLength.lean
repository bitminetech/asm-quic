import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64StageSize

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}
open Quic.Put24.Contract (Profile)

theorem lengthLink (e : Loaded l a) :
    resume a.b .dataSize = continuation (a.calls (lengthSite .linuxRV)) :=
  resume_eq e .dataSize

theorem enterLength (e : Loaded l a) (z : LengthImage a) (h : BeforeLength l a fit s) :
    let t := callStep l.actualEntry (callOffset .dataSize) (a.b.child .length) s
    Path engine .linuxRV a.b [callEvent a.b .dataSize] s t ∧
      AtLength a fit t ∧
      Setup .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial) (sizeSlots a.b.q fit) := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath .dataSize e act.pc z.aligned
  have frame : CallFrame a t t := ⟨f.regs,f.ram,f.retains,.refl _⟩
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have link : t.regs.get? .x1 = some (continuation (a.calls (lengthSite .linuxRV))) :=
    ret.trans (congrArg some (lengthLink e))
  have prep : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial)
      (sizeSlots a.b.q fit) := h.setup
  have val := prep.get (i := 40) (w := lengthValue a.b.q fit) (by simp [sizeSlots,lengthSlots])
  refine ⟨path,⟨frame,prep.bank.restrict (by simp),val,pc,?_,?_,?_,link⟩,prep⟩
  · exact (show HasWord t 2 _ from sp.callKeep (by decide))
  · exact (show HasWord t 10 _ from h.arg.callKeep (by decide))
  · exact (show HasWord t 11 _ from h.out.callKeep (by decide))

end Quic.StreamFrame.RISCV64
