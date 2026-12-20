import Proofs.QuicStreamFramePutSlots
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64PutSites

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

variable {j : Field} {fit : representable a.b.q}
open Quic.Put24.Contract (Profile)

theorem savedOutside (s : RAMMachine) : SavedOutside .linuxRV (saved s) := by
  simp [SavedOutside,saved,bodyStart]

structure Staged (a : Invocation) (fit : representable a.b.q)
    (j : Field) (t : RAMMachine) : Prop where
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (putSlots .linuxRV (saved a.initial))
  prior : j = .streamOffset → Encoded .linuxRV a.b fit .streamID (bytes a t)

structure BeforePut (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (j : Field) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset j.call)
  staged : Staged a fit j t
  arg : HasWord t 10 (j.input a.b)
  cap : HasWord t 11 (Field.cap .linuxRV a.b)
  out : HasWord t 12 (j.out .linuxRV a.b)

theorem putLink (e : Loaded l a) (j : Field) :
    resume a.b j.call = continuation (a.calls (j.site .linuxRV)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut l a fit j s) :
    let t := (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s)
    Path engine .linuxRV a.b [callEvent a.b j.call] s t ∧
      AtPut a j t ∧ Staged a fit j t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath j.call e act.pc (by rw [j.callKind];exact z.aligned)
  have frame : CallFrame a t t := ⟨f.regs,f.ram,f.retains,.refl _⟩
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have link : t.regs.get? .x1 = some (continuation (a.calls (j.site .linuxRV))) :=
    ret.trans (congrArg some (putLink e j))
  have atDest : t.regs.get? .PC = some (a.b.child .varint) :=
    pc.trans (congrArg some (congrArg a.b.child j.callKind))
  refine ⟨path,⟨frame,fit,h.staged.bank.restrict (by simp),h.staged.bank.capacity,atDest,?_,?_,?_,?_,link⟩,
    h.staged.bank,h.staged.prior⟩
  · exact (show HasWord t 2 _ from sp.callKeep (by decide))
  · exact (show HasWord t 10 _ from h.arg.callKeep (by decide))
  · exact (show HasWord t 11 _ from h.cap.callKeep (by decide))
  · exact (show HasWord t 12 _ from h.out.callKeep (by decide))

end Quic.StreamFrame.RISCV64
