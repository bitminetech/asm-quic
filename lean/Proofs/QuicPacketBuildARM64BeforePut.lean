import Proofs.QuicPacketBuildPutSlots
import Proofs.QuicPacketBuildARM64PutReturn

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

variable {j : VarField} {m : Bytes} {n : Address} {xs : List (Nat × Address)}

structure BeforePut {os : OS} (a : Invocation os) (m : Bytes) (n : Address) (xs : List (Nat × Address))
    (j : VarField) (t : Arm64.State) : Prop where
  active : Active a t (callOffset j.call) n
  bank : Installed os.profile a.b m (bytes t.mem) (putSlots os.profile a.b j xs)
  available : (bodyStart os.profile+8,(8 : Address)) ∈ xs
  fresh : ∀ d ∈ xs.map Prod.fst, bodyStart os.profile + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart os.profile + 16
  arg : reg t 0 = (VarField.input os.profile a.b)
  cap : reg t 1 = (VarField.cap os.profile a.b)
  out : reg t 2 = (VarField.out os.profile a.b)
  sprec : reg t 26 = a.b.sprec
  token : reg t 25 = BitVec.ofNat 64 (retryCount a.b)

theorem putLink (e : Loaded l a) (j : VarField) :
    resume a.b j.call = continuation (a.calls (j.site os.profile)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut a m n xs j s) :
    let t := (invoke a.b j.call s)
    Path engine os.profile a.b [callEvent a.b j.call] s t ∧
      AtPut a j t ∧ Installed os.profile a.b m (bytes t.mem) xs := by
  intro t
  have act := h.active
  have path := invokePath j.call e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .varint := congrArg a.b.child j.callKind
  exact ⟨path,⟨act.frame,h.bank.stagedValue,h.bank.stagedCap h.available,pc,
    act.live,act.sp.trans top.symm,h.arg,h.cap,h.out,putLink e j⟩,
    h.bank.drop⟩

end Quic.PacketBuild.ARM64
