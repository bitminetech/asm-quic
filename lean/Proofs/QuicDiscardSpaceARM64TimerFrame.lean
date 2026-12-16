import Proofs.QuicDiscardSpaceARM64TimerEffect
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {m : Bytes} {es : List TimerEvent}

open Quic.SetLossTimer.RFC9002.ARM64 (ProbeScratch applyStackWords timer_schedule_equal)

theorem stack_permissions (s : State) (words : List (Address × Address)) :
    MemoryFrame (fun _ => True) s.mem (applyStackWords s words) := by
  unfold applyStackWords
  suffices ∀ m : Memory, MemoryFrame (fun _ => True) m
      (words.foldl (fun m (p,v) => m.write64 p v) m) from this s.mem
  induction words with
  | nil => exact fun m => MemoryFrame.refl _ m
  | cons head tail ih =>
    intro m
    rw [List.foldl_cons]
    exact (MemoryFrame.word _ _ _ (fun _ _ => trivial)).trans (ih _)

theorem probe_permissions {sp : Address} {m n : Memory} (w : ProbeScratch sp m n) :
    MemoryFrame (fun _ => True) m n := by
  induction w with
  | same => exact MemoryFrame.refl _ _
  | index _ _ ih | result _ _ ih =>
    exact ih.trans (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem TimerResult.permissions (r : TimerResult h e u m es t)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    MemoryFrame (fun _ => True) s.mem t.mem := by
  let q := timerCall h e u
  obtain ⟨before,y,ran,scratch,wr,pc,_⟩ := timer_schedule_equal q.load.base s admit.initial
  have apart : SetLossTimer.RFC9002.Outside q.load.base
      (SetLossTimer.RFC9002.ARM64.spaceBase q.load.base)
      (SetLossTimer.RFC9002.ARM64.ptoBase q.load.base) q.load.ret := by
    have sep := admit.layout.separateReturn
    cases os <;> exact sep
  have fy : SetLossTimer.RFC9002.First SetLossTimer.RFC9002.ARM64.advance
      (fun v => some v.pc = some q.load.ret) s y := by
    simp only [Option.some.injEq]
    exact ⟨ran.untilReturn apart,pc.trans admit.link⟩
  have ret : q.load.ret = continuation (d.load .timer) := (timer_ret u).trans u.link
  rw [ret] at fy
  rw [r.run.1.unique fy,wr]
  exact ((stack_permissions _ _).trans (probe_permissions scratch)).trans
    (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem TimerResult.frame (r : TimerResult h e u m es t)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    MemoryFrame (childWrite os.profile (buffers a)) s.mem t.mem := by
  have perm := r.permissions admit
  refine ⟨?_,perm.perm,perm.readable⟩
  intro v free
  have same : t.mem.cells v = s.mem.cells v := by
    apply r.output.2.1
    · change ∀ j < 80, v ≠ SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 j
      rw [h.frame_eq]
      exact fun j hj eq => free (.inr (eq.symm ▸ timer_stack_address e hj))
    · change ∀ j < 8, v ≠ PTOPeriod.ARM64.ptr s 0 + lossTimerOffset + BitVec.ofNat 64 j
      rw [h.args.1]
      have f := a.input.connField 2304 (by decide) (by decide)
      exact fun j hj eq => free (.inl (eq.symm ▸ offset_in e.geometry.stateValid (f.area e.geometry) hj))
  unfold Memory.read8
  rw [same]

theorem TimerResult.fixed (r : TimerResult h e u m es t) : Fixed a t := by
  have passive : SetLossTimer.RFC9002.ARM64.passive t = SetLossTimer.RFC9002.ARM64.passive s :=
    r.abi.2.2.1
  have vec : t.vregs = s.vregs := congrArg (fun z => z.1.vregs) passive
  refine ⟨vec.trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
  refine Eq.trans ?_ (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  have either : j = 18#5 ∨ j = 31#5 := by bv_omega
  rcases either with rfl|rfl
  · exact congrArg (fun z => z.2.1) passive
  · exact congrArg (fun z => z.2.2.2.2.2.2.2.2) passive

theorem TimerResult.control (r : TimerResult h e u m es t)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) : Control a t := by
  have wr := r.frame admit
  exact ⟨r.abi.2.1,r.abi.1.trans h.sp,r.fixed,h.saved.child e.geometry wr,
    h.writes.trans (wr.weaken fun _ => child_mutable)⟩

end Quic.DiscardSpace.Machine.ARM64
