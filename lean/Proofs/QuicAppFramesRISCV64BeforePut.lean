import Proofs.QuicAppFramesPutSlots
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64PutReturn

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

def staged (a : Invocation) (j : Field) := putSlots .linuxRV a.b j (controlSlots a)

theorem available (a : Invocation) :
    (bodyStart .linuxRV+8,(8 : Address)) ∈ controlSlots a := by
  exact List.mem_cons_self

theorem spaceForInput (a : Invocation) :
    ∀ d ∈ (controlSlots a).map Prod.fst, bodyStart .linuxRV + 8 ≤ d ∨ d+8 ≤ bodyStart .linuxRV := by
  simp [controlSlots,dataSlots,bodyStart,saved]

theorem spaceForOutput (a : Invocation) :
    ∀ d ∈ (controlSlots a).map Prod.fst,
      bodyStart .linuxRV + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart .linuxRV + 16 := by
  simp [controlSlots,dataSlots,bodyStart,saved]

structure BeforePut (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (j : Field) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset j.call) n
  bank : Installed .linuxRV a.b m (bytes a t) (staged a j)
  arg : HasWord t 10 (Field.input .linuxRV a.b)
  cap : HasWord t 11 (Field.cap .linuxRV a.b)
  out : HasWord t 12 (Field.out .linuxRV a.b)
  retirement : j = .retire → HasWord t 22 a.b.q.sequence.toBitVec

theorem putLink (e : Loaded l a) (j : Field) :
    resume a.b j.call = continuation (a.calls (j.site .linuxRV)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut l a m n j s) :
    let t := (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s)
    Path engine .linuxRV a.b [callEvent a.b j.call] s t ∧
      AtPut a j t ∧ Installed .linuxRV a.b m (bytes a t) (controlSlots a) := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath j.call e act.atSite (by rw [j.callKind];exact z.aligned)
  have frame : CallFrame a t := f
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have link : t.regs.get? .x1 = some (continuation (a.calls (j.site .linuxRV))) :=
    ret.trans (congrArg some (putLink e j))
  have atDest : t.regs.get? .PC = some (a.b.child .varint) :=
    pc.trans (congrArg some (congrArg a.b.child j.callKind))
  refine ⟨path,⟨frame,h.bank.stagedValue,h.bank.stagedCap (available a),atDest,?_,?_,?_,?_,link⟩,
    h.bank.drop⟩
  · exact (show HasWord t 2 _ from sp.callKeep (by decide))
  · exact (show HasWord t 10 _ from h.arg.callKeep (by decide))
  · exact (show HasWord t 11 _ from h.cap.callKeep (by decide))
  · exact (show HasWord t 12 _ from h.out.callKeep (by decide))

end Quic.AppFrames.RISCV64
