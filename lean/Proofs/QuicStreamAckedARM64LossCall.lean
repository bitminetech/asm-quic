import Expected.QuicStreamAckedARM64LossRun
import Proofs.QuicStreamLostARM64Equal
import Proofs.QuicStreamAckedARM64LossGrant
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

variable {call : StreamLoss.ARM64.Call (platform os)} {es : List RetryEvent}

theorem lossEqual (os : OS) :
    Equal (StreamLoss.Registered.requirements (StreamLoss.ARM64.model (platform os))) := by
  cases os with
  | linux => exact StreamLoss.ARM64.linux_equal
  | windows => exact StreamLoss.ARM64.windows_equal
  | macos => exact StreamLoss.ARM64.macos_equal

theorem Retrying.enter (h : Retrying a s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : LossEnv a d)
    (info : LossData a.input recov (bytes s.mem) r c) :
    ∃ call : StreamLoss.ARM64.Call (platform os), call.s = s ∧
      HEq call.d c := by
  have pc : s.pc = c.b.entry := by
    rw [info.layout]
    cases os <;> exact h.pc
  have sp : s.sp = c.b.sp := by
    rw [info.layout]
    have base : (lossLayout (buffers a) os.profile (lossOffset a)).sp = frame (buffers a) := by
      cases os <;> change frame (buffers a) - 0 = _ <;> simp
    exact h.sp.trans base.symm
  have state : reg s 0 = c.b.state := by rw [info.layout];exact h.stateArg
  have arg : reg s 1 = c.b.request := by rw [info.layout];exact h.requestArg
  have link : reg s 30 = c.b.ret := by
    rw [info.layout]
    cases os <;> exact h.link
  have permission : StreamLoss.ARM64.Permission c.b s.mem := by
    rw [info.layout]
    exact h.grants e recov ins env
  cases os <;> exact ⟨⟨c,s,info.data.symm,permission,pc,h.running,sp,state,arg,link⟩,rfl,HEq.rfl⟩

end Quic.StreamAcked.ARM64
