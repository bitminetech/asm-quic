import Proofs.QuicPacketBuildPutSlots
import Proofs.QuicPacketBuildX86PutReturn

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

variable {j : VarField} {m : Bytes} {n : Address} {xs : List (Nat × Address)}

structure BeforePut {os : OS} (a : Invocation os) (m : Bytes) (n : Address) (xs : List (Nat × Address))
    (j : VarField) (t : Cpu) : Prop where
  active : Active a t (callOffset j.call) n
  bank : Installed os.profile a.b m (bytes t.mem) (putSlots os.profile a.b j xs)
  available : (bodyStart os.profile+8,(8 : Address)) ∈ xs
  fresh : ∀ d ∈ xs.map Prod.fst, bodyStart os.profile + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart os.profile + 16
  arg : t.regs.rdi = (VarField.input os.profile a.b)
  cap : t.regs.rsi = (VarField.cap os.profile a.b)
  out : t.regs.rdx = (VarField.out os.profile a.b)

theorem putLink (e : Loaded l a) (j : VarField) :
    resume a.b j.call = continuation (a.calls (j.site os.profile)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut a m n xs j s) :
    let t := (invoke a.b j.call s)
    Path engine os.profile a.b [callEvent os.profile a.b j.call] s t ∧
      AtPut a j t ∧ Installed os.profile a.b m (bytes t.mem) xs := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child j.call.kind) = true := by
    rw [j.callKind]
    apply (z.executable _ _).2
    simp [putCode,Region.Contains]
    decide
  obtain ⟨path,b⟩ := launch j.call e act h.bank dest
  have pc : t.rip = a.b.child .varint := congrArg a.b.child j.callKind
  exact ⟨path,⟨b.frame,b.bank.stagedValue,b.bank.stagedCap h.available,pc,act.live,b.sp,
    h.arg,h.cap,h.out,b.link.trans (putLink e j)⟩,b.bank.drop⟩

end Quic.PacketBuild.X86_64
