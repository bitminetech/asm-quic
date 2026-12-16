import Proofs.QuicDiscardSpaceRISCV64TimerEffect
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {m : Bytes} {es : List TimerEvent}

open Quic.SetLossTimer.RFC9002.RISCV64 (ByteAddress temporary)

theorem timer_footprint (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d) {i : Nat}
    (kept : ∀ v, childWrite .linuxRV (buffers a) v → i ≠ (a.physical v).toNat) :
    ¬ ((timerCall h e u).privateBytes i ∨ ∃ j < 8, i = ByteAddress (timerCall h e u).out j) := by
  rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩)
  · exact kept _ (.inr (timer_stack_address e hj)) eq
  · have f := a.input.connField 2304 (by decide) (by decide)
    apply kept _ (.inl (offset_in e.geometry.stateValid (f.area e.geometry) hj))
    change i = (a.physical (connection a + lossTimerOffset + BitVec.ofNat 64 j)).toNat
    rw [e.writeLinear _ _ (timer_writable e) j hj]
    exact eq

theorem TimerResult.frame (r : TimerResult h e u m es t) :
    MemoryFrame (childWrite .linuxRV (buffers a)) (bytes a s) (bytes a t) := by
  intro v free
  have out := timer_footprint h e u (i := (a.physical v).toNat) fun w scope eq =>
    free ((child_unique e scope (BitVec.eq_of_toNat_eq eq.symm)) ▸ scope)
  have eq : t.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? := r.output.2.2.1.outside _ out
  rw [bytes_address,bytes_address]
  unfold mappedRead
  rw [eq]

theorem TimerResult.fixed (r : TimerResult h e u m es t) : Fixed a t := by
  have fr := r.output.2.2.1
  refine ⟨fun z hz => (h.fixed.1 z hz).trans (r.abi.2.1 z ?_).symm,?_,h.fixed.retains.trans fr.retains⟩
  · intro used
    apply hz
    simp only [temporary,List.mem_cons,List.not_mem_nil,or_false] at used
    unfold volatileReg
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i phi
    have out := timer_footprint h e u (i := i) fun v scope eq =>
      child_protected e scope (eq ▸ phi)
    exact (h.fixed.2 i phi).trans (fr.outside _ out).symm

theorem TimerResult.control (r : TimerResult h e u m es t)
    : Control a t := by
  have wr := r.frame
  exact ⟨r.abi.1.trans (congrArg some (BitVec.sub_zero _)),r.fixed,h.saved.child e.geometry wr,
    h.writes.trans (wr.weaken fun _ => child_mutable)⟩

end Quic.DiscardSpace.Machine.RISCV64
