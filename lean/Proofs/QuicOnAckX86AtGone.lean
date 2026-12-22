import Proofs.QuicOnAckGoneLink
import Expected.QuicOnAckX86GoneEnv
import Proofs.QuicOnAckX86Launch

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address} {q : Request}

structure AtGone (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v : Address) (s : Cpu) : Prop
    extends Launched a m (goneSlots os.profile a.b v slots) .retire s where
  stateArg : s.regs.rdi = a.b.arena
  arg : s.regs.rsi = recordIn os.profile a.b

theorem enterGone (e : Loaded l a) (z : GoneImage a) (h : Active a q s (callOffset .retire))
    (bank : Installed os.profile a.b m (bytes s.mem) (goneSlots os.profile a.b v slots))
    (stateArg : s.regs.rdi = a.b.arena)
    (arg : s.regs.rsi = recordIn os.profile a.b) :
    let t := invoke a.b .retire s
    Path engine os.profile a.b [callEvent os.profile a.b .retire] s t ∧ AtGone a m slots v t := by
  intro t
  have can : canonical (a.b.child Call.retire.kind) = true := by
    exact (z.executable _ (by
      change (a.b.child .gone).toNat ≤ _ ∧ _ < (a.b.child .gone).toNat+(RecordGone.Registered.fetchImage os.profile).length
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> decide +kernel)⟩)).2
  have start := launch .retire e h bank can
  exact ⟨start.1,start.2,stateArg,arg⟩

theorem AtGone.make (h : AtGone a m slots v s) (e : Loaded l a)
    (data : ∃ input : RecordGone.Registered.Input (bytes s.mem) (goneBuffers os.profile a.b),
      RecordGone.Registered.Resident input) :
    ∃ b : RecordGone.X86_64.Invocation os, GoneContext a s b ∧ RecordGone.Registered.Resident b.input := by
  let raw : RecordGone.Registered.Buffers :=
    ⟨(a.calls (Call.retire.index os.profile)).actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.b.extent⟩
  have eq : raw = goneBuffers os.profile a.b := by
    unfold raw goneBuffers
    rw [← Call.retire.target e.located]
    rw [h.stateArg,h.arg,h.link,h.sp]
    cases os <;> rfl
  rw [← eq] at data
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,(a.calls (Call.retire.index os.profile)),a.b.extent,a.readable,a.writable,a.executable,input⟩,
    ⟨rfl,rfl,eq,rfl,rfl,rfl⟩,resident⟩

end Quic.OnAck.X86_64
