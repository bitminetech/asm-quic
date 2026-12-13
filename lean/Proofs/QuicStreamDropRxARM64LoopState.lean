import Proofs.QuicStreamDropRxARM64Prologue
import Proofs.QuicStreamDropRxARM64CalleeFrame

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (Heap)
open Quic.HeapFree.Registered (inside)

def allowed (os : OS) (p : Buffers) (v : Address) : Prop :=
  p.stateRegion.Contains v ∨ (p.stackWrite os.profile).Contains v

theorem wrapper_outside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < 76) : ¬ allowed os p (pcAt p i) := by
  intro hp
  rcases hp with st | stack
  · exact geo.stateApart (p.code os.profile) (by simp) _ st
      (address_inside p.entry geo.codeValid (by change i < (p.code os.profile).size; rwa [code_size]))
  · rw [stackWrite_arm, ← stackRead_arm] at stack
    exact stack_outside_wrapper geo i fit stack

theorem callee_outside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < 240) : ¬ allowed os p (p.heapEntry + BitVec.ofNat 64 i) := by
  intro hp
  rcases hp with st | stack
  · exact geo.stateApart (p.callee os.profile) (by simp) _ st
      (address_inside p.heapEntry geo.heapCodeValid (by
        change i < (p.callee os.profile).size
        rwa [callee_size]))
  · rw [stackWrite_arm, ← stackRead_arm] at stack
    exact stack_outside_callee geo i fit stack

structure Control {os : OS} (a : Invocation os) (s : State) : Prop where
  sp : s.sp = frame (buffers a)
  live : s.status = .Running
  vregs : s.vregs = a.initial.vregs
  fp : reg s 29 = frame (buffers a)
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
    s.regs.read j = a.initial.regs.read j
  memory : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem
  saved : Saved (buffers a) a.initial (offsetWord (bytes a.initial.mem) (buffers a)) s.mem

theorem Control.prologue {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    (entry : Loaded load a) :
    Steps (buffers a).entry (buffers a).heapEntry (prologueTrace (buffers a)) a.initial (prologue a.initial) ∧
    (prologue a.initial).pc = pcAt (buffers a) 20 ∧ Control a (prologue a.initial) := by
  obtain ⟨run, pc, sp, live, vec, fp, regs, mem, saved⟩ := prologue_run entry
  refine ⟨run, pc, ⟨sp, live, vec, fp, fun j hi neq _ => regs j hi neq, ?_, saved⟩⟩
  apply mem.weaken
  intro addr contained
  apply Or.inr
  rwa [stackWrite_arm, ← stackRead_arm]

theorem Control.image {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (ctl : Control a s) (entry : Loaded load a) : HasImage (buffers a).entry s.mem := by
  have img : HasImage (buffers a).entry a.initial.mem := by
    change HasImage a.caller.actualEntry a.initial.mem
    rw [entry.caller]
    exact entry.wrapperImage
  exact ctl.memory.wrapper img (wrapper_outside entry.geometry)

theorem Control.calleeImage {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (ctl : Control a s) (entry : Loaded load a) :
    Quic.HeapFree.ARM64.HasImage (buffers a).heapEntry s.mem :=
  ctl.memory.callee entry.calleeImage (callee_outside entry.geometry)

theorem Control.read {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (ctl : Control a s) (entry : Loaded load a) (v : Address) (n : Nat)
    (fit : inside (buffers a).stateRegion v n ∨ inside (buffers a).offsetRegion v n ∨
      inside ((buffers a).stackRead os.profile) v n) : s.mem.canRead v n = true :=
  ctl.memory.readable v n (entry.readable v n fit)

theorem Control.keep {os : OS} {a : Invocation os} {s t : State} (ctl : Control a s)
    (sp : t.sp = s.sp) (live : t.status = s.status) (vec : t.vregs = s.vregs)
    (fp : reg t 29 = reg s 29)
    (regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      t.regs.read j = s.regs.read j)
    (mem : t.mem = s.mem) : Control a t :=
  ⟨sp.trans ctl.sp, live.trans ctl.live, vec.trans ctl.vregs, fp.trans ctl.fp,
    fun j hi n29 n30 => (regs j hi n29 n30).trans (ctl.regs j hi n29 n30),
    mem.symm ▸ ctl.memory, mem.symm ▸ ctl.saved⟩

theorem read_at_frame {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (ctl : Control a s) (entry : Loaded load a) (off : Nat) (fit : off + 8 ≤ 48) :
    s.mem.canRead (frame (buffers a) + BitVec.ofNat 64 off) 8 = true :=
  ctl.read entry _ _ (Or.inr (Or.inr (stack_inside entry.geometry fit (by decide))))

theorem streamHeadFits {os : OS} (a : Invocation os) :
    StreamDropRx.headField (offsetWord (bytes a.initial.mem) (buffers a)) + 8 ≤ a.extent := by
  have st := (StreamDropRx.head_bounds a.input.stream).2.1
  have fit := a.input.heap.containsHeap.2
  exact Nat.le_trans st (Nat.le_trans (Nat.le_add_right _ _) fit)

end Quic.StreamDropRx.ARM64
