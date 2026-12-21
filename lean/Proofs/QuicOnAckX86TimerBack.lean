import Proofs.QuicOnAckX86TimerPublic

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


variable {t : Cpu} {es : TimerEvents} {h : TimerStart a s}
  {placement : TimerPlacement a.calls} {e : Loaded l a}

theorem TimerResult.back (result : TimerResult h e placement m es t)
    (bank : Installed os.profile a.b m (bytes s.mem) (saved a.initial))
    (ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient a.initial)
    : Ending a t ∧
      Installed os.profile a.b (rearmed a.b m) (bytes t.mem) (saved a.initial) := by
  have kept := result.view bank
  have ready : Saved os.profile a.b (bytes t.mem) (saved a.initial) := ⟨kept.value⟩
  have wr := result.frame
  have frame : Framed a t := h.writes.extend (wr.weaken (fun _ => timer_allowed))
  have same : PTOPeriod.X86_64.ambient t = PTOPeriod.X86_64.ambient s := result.abi.2.2.2.2.2.2.2
  have sp : t.regs.rsp = a.b.fp os.profile := by
    have eq : t.regs.rsp = s.regs.rsp + 8 := result.abi.2.1
    rw [eq,h.sp]
    unfold childSP
    cases os <;> exact BitVec.sub_add_cancel _ _
  refine ⟨⟨frame,result.abi.1,result.pc,sp,Eq.trans ?_ ambient,ready⟩,kept⟩
  simp only [PTOPeriod.X86_64.ambient,Prod.mk.injEq] at same
  simp only [HeapFree.X86_64.ambient,Prod.mk.injEq]
  exact ⟨same.2.2.2.2.2,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩

end Quic.OnAck.X86_64
