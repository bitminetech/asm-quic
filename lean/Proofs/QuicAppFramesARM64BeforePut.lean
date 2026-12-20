import Proofs.QuicAppFramesPutSlots
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64PutReturn

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {j : Field} {m : Bytes} {n : Nat}

def staged (a : Invocation os) (j : Field) := putSlots os.profile a.b j (controlSlots a)

theorem available (a : Invocation os) :
    (bodyStart os.profile+8,(8 : Address)) ∈ controlSlots a := by
  cases os <;> exact List.mem_cons_self

theorem spaceForInput (a : Invocation os) :
    ∀ d ∈ (controlSlots a).map Prod.fst, bodyStart os.profile + 8 ≤ d ∨ d+8 ≤ bodyStart os.profile := by
  cases os <;> simp [controlSlots,dataSlots,bodyStart,saved,Quic.HeapAlloc.ARM64.OS.profile]

theorem spaceForOutput (a : Invocation os) :
    ∀ d ∈ (controlSlots a).map Prod.fst,
      bodyStart os.profile + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart os.profile + 16 := by
  cases os <;> simp [controlSlots,dataSlots,bodyStart,saved,Quic.HeapAlloc.ARM64.OS.profile]

structure BeforePut {os : OS} (a : Invocation os) (m : Bytes) (n : Nat)
    (j : Field) (t : Arm64.State) : Prop where
  active : Active a t (callOffset j.call) n
  bank : Installed os.profile a.b m (bytes t.mem) (staged a j)
  arg : reg t 0 = (Field.input os.profile a.b)
  cap : reg t 1 = (Field.cap os.profile a.b)
  out : reg t 2 = (Field.out os.profile a.b)
  retirement : j = .retire → reg t 24 = a.b.q.sequence.toBitVec

theorem putLink (e : Loaded l a) (j : Field) :
    resume a.b j.call = continuation (a.calls (j.site os.profile)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut a m n j s) :
    let t := (invoke a.b j.call s)
    Path engine os.profile a.b [callEvent a.b j.call] s t ∧
      AtPut a j t ∧ Installed os.profile a.b m (bytes t.mem) (controlSlots a) := by
  intro t
  have act := h.active
  have path := invokePath j.call e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .varint := congrArg a.b.child j.callKind
  exact ⟨path,⟨act.frame,h.bank.stagedValue,h.bank.stagedCap (available a),pc,
    act.live,act.sp.trans top.symm,h.arg,h.cap,h.out,putLink e j⟩,
    h.bank.drop⟩

end Quic.AppFrames.ARM64
