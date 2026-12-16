import Proofs.QuicStreamAckedRISCV64LossCode
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data .linuxRV}

theorem Retrying.registers (h : Retrying a s r) (e : Loaded l a) :
    ∀ j ∈ StreamLoss.RVBody.saved, (s.regs.get? j).isSome := by
  intro j hj
  simp only [StreamLoss.RVBody.saved,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show s.regs.get? .x1 = some (linkPC (buffers a) .retry) from h.link];rfl
  · rw [show s.regs.get? .x2 = some (frame (buffers a)) from h.sp];rfl
  all_goals
    first
    | apply h.aux; solve | simp
    | rw [← h.fixed.1 _ (by simp [volatileReg])];exact e.registers _ (by simp)

theorem Retrying.ready (h : Retrying a s r) (e : Loaded l a) (env : LossEnv a d)
    (info : LossData a.input recov (bytes a s) r c) :
    StreamLoss.RVBody.Loaded ⟨c,s,a.physical,a.footprint⟩ := by
  have eq : c.b = lossBuffers a := info.layout
  refine ⟨?_,?_,?_,?_,?_,h.registers e,info.data.symm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only; try rw [eq]
  · exact h.pc
  · exact h.link
  · have base : (lossBuffers a).sp = frame (buffers a) := by
      change frame (buffers a) - 0 = _
      simp
    rw [base];exact h.sp
  · exact h.stateArg
  · exact h.requestArg
  · intro z hz v hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact env.protectedText v (.inl hit)
    · exact env.protectedText v (.inr hit)
  · exact fun t f => env.live t (h.platformFrame c f)
  · exact fun t f => env.translation t (h.platformFrame c f)
  · exact fun t f => env.wrapperFetch t (h.platformFrame c f)
  · exact fun t f => env.childFetch t (h.platformFrame c f)
  · exact env.listValid
  · exact env.listLinear
  · exact fun t f => env.listCount t (h.platformFrame c f)
  · exact fun t f => env.listWords t (h.platformFrame c f)
  · exact fun v q n ok => e.writeInjective v q n (loss_writable e ok)
  · exact fun v n ok => e.writeLinear v n (loss_writable e ok)
  · exact fun v n ok => e.writesApart v n (loss_writable e ok)
  · exact fun t f v n ok => env.loads t (h.platformFrame c f) v n (loss_readable e ok)
  · exact fun t f v n ok => env.stores t (h.platformFrame c f) v n (loss_writable e ok)

end Quic.StreamAcked.RISCV64
