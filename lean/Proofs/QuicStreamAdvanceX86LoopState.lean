import Proofs.QuicStreamAdvanceX86Prologue

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load)

def allowed (os : OS) (p : Buffers) (v : Address) : Prop :=
  p.stateRegion.Contains v ∨ (p.stackWrite os.profile).Contains v

theorem wrapper_outside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < x86Image.length) : ¬ allowed os p (addr p.entry i) := by
  rintro (state | stack)
  · exact geo.stateApart (p.code os.profile) (by simp) _ state
      (address_inside p.entry geo.codeValid (by change i < (p.code os.profile).size; rwa [code_size]))
  · exact stack_outside_wrapper geo i fit (write_is_readable_stack os p _ stack)

theorem callee_outside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < Quic.HeapFree.X86_64.image.length) :
    ¬ allowed os p (p.heapEntry + BitVec.ofNat 64 i) := by
  have contained := address_inside p.heapEntry geo.heapCodeValid (off := i) (by
    change i < (p.callee os.profile).size
    rwa [callee_size])
  rintro (state | stack)
  · exact geo.stateApart (p.callee os.profile) (by simp) _ state contained
  · exact geo.stackApart (p.callee os.profile) (by simp) _ (write_is_readable_stack os p _ stack) contained

structure Control {os : OS} (a : Invocation os) (s : Cpu) : Prop where
  sp : s.regs.rsp = workingStack (buffers a)
  live : s.ms = none
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  ambient : ambient s = ambient a.initial
  memory : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem
  saved : Saved (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) s.mem

theorem Control.prologue {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    let p := buffers a
    let t := prologue p.entry a.initial
    Steps p.entry p.heapEntry (prologueTrace p) a.initial t ∧ t.rip = addr p.entry 19 ∧ Control a t := by
  obtain ⟨run, pc, sp, live, regs, env, mem, saved⟩ := prologue_run entry
  exact ⟨run, pc, ⟨sp, live, regs, env, mem.weaken (fun _ => Or.inr), saved⟩⟩

theorem Control.image {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}
    (ctl : Control a s) (entry : Loaded l a) : readsImage s.mem.read (buffers a).entry x86Image := by
  have loaded : readsImage a.initial.mem.read (buffers a).entry x86Image := by
    simpa [buffers, entry.caller] using entry.wrapperImage
  exact ctl.memory.image loaded (wrapper_outside entry.geometry)

theorem Control.calleeImage {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}
    (ctl : Control a s) (entry : Loaded l a) :
    Quic.HeapFree.X86_64.HasImage (buffers a).heapEntry s.mem :=
  fun i hi => (ctl.memory _ (callee_outside entry.geometry i hi)).trans (entry.calleeImage i hi)

theorem Control.keep {os : OS} {a : Invocation os} {s t : Cpu} (ctl : Control a s)
    (sp : t.regs.rsp = s.regs.rsp) (live : t.ms = s.ms)
    (regs : ∀ j, preserved j → t.regs.get j = s.regs.get j)
    (env : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s) (mem : t.mem = s.mem) : Control a t :=
  ⟨sp.trans ctl.sp, live.trans ctl.live, fun j hp => (regs j hp).trans (ctl.regs j hp),
    env.trans ctl.ambient, mem.symm ▸ ctl.memory, mem.symm ▸ ctl.saved⟩

theorem streamHeadFits {os : OS} (a : Invocation os) :
    StreamAdvance.headField (offsetWord (bytes a.initial.mem) (buffers a)) + 8 ≤ a.extent := by
  have st := (StreamDrop.head_bounds a.input.queue.slot).2.1
  have fit := a.input.heap.containsHeap.2
  exact Nat.le_trans st (Nat.le_trans (Nat.le_add_right _ _) fit)

end Quic.StreamAdvance.X86_64
