import Proofs.QuicPacketBuildPutSlots
import Proofs.QuicPacketBuildRISCV64PutReturn

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

variable {j : VarField} {m : Bytes} {n : Address} {xs : List (Nat × Address)}
open Quic.Put24.Contract (Profile)

structure BeforePut (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Address) (xs : List (Nat × Address))
    (j : VarField) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset j.call) n
  bank : Installed .linuxRV a.b m (bytes a t) (putSlots .linuxRV a.b j xs)
  available : (bodyStart .linuxRV+8,(8 : Address)) ∈ xs
  fresh : ∀ d ∈ xs.map Prod.fst, bodyStart .linuxRV + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart .linuxRV + 16
  arg : HasWord t 10 (VarField.input .linuxRV a.b)
  cap : HasWord t 11 (VarField.cap .linuxRV a.b)
  out : HasWord t 12 (VarField.out .linuxRV a.b)
  sprec : HasWord t 24 a.b.sprec
  token : HasWord t 23 (BitVec.ofNat 64 (retryCount a.b))

theorem putLink (e : Loaded l a) (j : VarField) :
    resume a.b j.call = continuation (a.calls (j.site .linuxRV)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut l a m n xs j s) :
    let t := (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s)
    Path engine .linuxRV a.b [callEvent a.b j.call] s t ∧
      AtPut a j t ∧ Installed .linuxRV a.b m (bytes a t) xs := by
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
  refine ⟨path,⟨frame,h.bank.stagedValue,h.bank.stagedCap h.available,atDest,?_,?_,?_,?_,link⟩,
    h.bank.drop⟩
  · exact (show HasWord t 2 _ from sp.callKeep (by decide))
  · exact (show HasWord t 10 _ from h.arg.callKeep (by decide))
  · exact (show HasWord t 11 _ from h.cap.callKeep (by decide))
  · exact (show HasWord t 12 _ from h.out.callKeep (by decide))

end Quic.PacketBuild.RISCV64
