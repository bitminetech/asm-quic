import Expected.QuicStreamAckedX86LossRun
import Proofs.QuicStreamLostX86_64Equal
import Proofs.QuicStreamAckedX86LossGrant
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

variable {call : StreamLoss.X86_64.Call (platform os)} {es : List RetryEvent}

theorem lossEqual (os : OS) :
    Equal (StreamLoss.Registered.requirements (StreamLoss.X86_64.model (platform os))) := by
  cases os with
  | linux => exact StreamLoss.X86_64.linux_equal
  | windows => exact StreamLoss.X86_64.windows_equal
  | macos => exact StreamLoss.X86_64.macos_equal

theorem Retrying.enter (h : Retrying a s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : LossEnv a d)
    (info : LossData a.input recov (bytes s.mem) r c) :
    ∃ call : StreamLoss.X86_64.Call (platform os), call.s = s ∧
      HEq call.d c := by
  have pc : s.rip = c.b.entry := by
    rw [info.layout]
    cases os <;> exact h.pc
  have sp : s.regs.rsp = c.b.sp := by
    rw [info.layout]
    cases os <;> exact h.sp
  have state : s.regs.rdi = c.b.state := by rw [info.layout];exact h.stateArg
  have arg : s.regs.rsi = c.b.request := by rw [info.layout];exact h.requestArg
  have link : s.mem.readSize .q c.b.sp = c.b.ret := by
    rw [← sp]
    rw [info.layout]
    cases os <;> exact h.link
  have code : StreamLoss.X86_64.Code c.b s.mem := by
    rw [info.layout]
    exact ⟨h.bodyImage recov env,h.childImage e ins⟩
  have clear : s.flags.df = false := (congrArg Prod.fst h.fixed.1).trans e.directionClear
  have canon : ∀ reg ∈ [c.b.ram,c.b.input,StreamLoss.X86_64.stack c.b,c.b.entryText os.profile c.e,
      c.b.code os.profile,c.b.callee os.profile], ∀ v, reg.Contains v → X86.canonical v = true := by
    rw [info.layout,info.site]
    exact h.canonical e ins env
  have ret : X86.canonical c.b.ret = true := by
    rw [info.layout]
    have bound := bound_calls e d
    have pc := bound.within .retry
    rw [bound.ret] at pc
    exact (e.codeExecutable _ pc).2
  cases os <;> exact ⟨⟨c,s,info.data.symm,code,pc,h.running,sp,state,arg,link,clear,canon,ret⟩,rfl,HEq.rfl⟩

end Quic.StreamAcked.X86_64
