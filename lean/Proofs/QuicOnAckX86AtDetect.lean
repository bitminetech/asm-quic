import Proofs.QuicOnAckDetectLink
import Expected.QuicOnAckX86DetectEnv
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

structure AtDetect (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v : Address) (s : Cpu) : Prop
    extends Launched a m (detectSlots os.profile a.b v slots) .detect s where
  stateArg : s.regs.rdi = a.b.arena
  arg : s.regs.rsi = detectArg os.profile a.b

theorem enterDetect (e : Loaded l a) (z : DetectImage a) (h : Active a q s (callOffset .detect))
    (bank : Installed os.profile a.b m (bytes s.mem) (detectSlots os.profile a.b v slots))
    (stateArg : s.regs.rdi = a.b.arena)
    (arg : s.regs.rsi = detectArg os.profile a.b) :
    let t := invoke a.b .detect s
    Path engine os.profile a.b [callEvent os.profile a.b .detect] s t ∧ AtDetect a m slots v t := by
  intro t
  have can : canonical (a.b.child Call.detect.kind) = true := by
    exact (z.executable _ (by
      change (a.b.child .detect).toNat ≤ _ ∧ _ < (a.b.child .detect).toNat+(DetectLoss.Registered.fetchImage os.profile).length
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> decide +kernel)⟩)).2
  have start := launch .detect e h bank can
  exact ⟨start.1,start.2,stateArg,arg⟩

theorem AtDetect.make (h : AtDetect a m slots v s) (e : Loaded l a)
    {x : DetectLoss.Expected.Input} {r : DetectLoss.Registered.Ring}
    (data : ∃ input : DetectLoss.Registered.Input (bytes s.mem) (detectBuffers os.profile a.b),
      DetectLoss.Registered.Storage input ∧ input.c = a.b.conn ∧ input.x = x ∧ input.ring = r) :
    ∃ b : DetectLoss.Machine.X86_64.Invocation os, DetectContext a s b ∧ DetectLoss.Registered.Storage b.input ∧ b.input.c = a.b.conn ∧ b.input.x = x ∧ b.input.ring = r := by
  let raw : DetectLoss.Registered.Buffers :=
    ⟨(a.calls (Call.detect.index os.profile)).actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.b.extent⟩
  have eq : raw = detectBuffers os.profile a.b := by
    unfold raw detectBuffers
    rw [← Call.detect.target e.located]
    rw [h.stateArg,h.arg,h.link,h.sp]
    cases os <;> rfl
  rw [← eq] at data
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,(a.calls (Call.detect.index os.profile)),a.b.extent,a.readable,a.writable,a.executable,input⟩,
    ⟨rfl,rfl,eq,rfl,rfl,rfl⟩,resident⟩

end Quic.OnAck.X86_64
