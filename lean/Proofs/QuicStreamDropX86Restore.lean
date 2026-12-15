import Proofs.QuicStreamDropX86Invoke

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem afterReceive (e : Loaded l a) (room : Room os.profile (buffers a))
    (sp : s.regs.rsp = frame (buffers a))
    (regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j)
    (env : ambient s = ambient a.initial)
    (memory : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem)
    (saved : Saved (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) s.mem)
    {input : RX.Input (bytes s.mem) (childArgs a d s)}
    (coords : childArgs a d s = receiveBuffers os.profile (buffers a))
    {t : Cpu} {es : List Event}
    (child : StreamDropRx.X86_64.Behavior (childCall a d s input) t es) :
    Restored a t ∧ t.rip = addr (buffers a).entry 113 ∧
    MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem t.mem := by
  let p := buffers a
  let q := receiveBuffers os.profile p
  let c := childCall a d s input
  have cx : StreamDropRx.X86_64.buffers c = q := coords
  obtain ⟨_,_,_,_,loop⟩ := child.loop
  have ret := loop.ret
  have mem := loop.mem
  rw [cx] at ret mem
  have kept : MemoryFrame (StreamDropRx.X86_64.allowed os q) s.mem t.mem := mem
  have outside : MemoryFrame (fun v => ¬ untouched os.profile p v) a.initial.mem t.mem := by
    refine (memory.weaken ?_).trans (kept.weaken ?_)
    · rintro v (st|stk) ok
      · exact ok.1 st
      · exact ok.2.1 stk
    · rintro v (st|stk) ok
      · exact ok.1 st
      · exact ok.2.2 stk
  have stack (v : Address) (hit : (p.stackRead os.profile).Contains v) :
      ¬ StreamDropRx.X86_64.allowed os q v := by
    rintro (st|stk)
    · exact e.geometry.stateApart (p.stackRead os.profile) (by simp [p]) _ st hit
    · exact room.frames _ hit stk
  have code (i : Nat) (hi : i < x86Image.length) :
      ¬ StreamDropRx.X86_64.allowed os q (addr p.entry i) := by
    have hit : (p.code os.profile).Contains (addr p.entry i) :=
      address_inside p.entry e.geometry.codeValid (by change i < (p.code os.profile).size; rwa [code_size])
    rintro (st|stk)
    · exact e.geometry.stateApart (p.code os.profile) (by simp [p]) _ st hit
    · exact room.outerCode _ hit (StreamDropRx.X86_64.write_is_readable_stack os q _ stk)
  have img : readsImage a.initial.mem.read p.entry x86Image := by
    simpa [p,buffers,e.caller] using e.wrapperImage
  refine ⟨⟨?_,loop.live,fun j hj => (loop.regs j hj).trans (regs j hj),loop.env.trans env,
    kept.image (memory.image img (wrapper_outside e.geometry)) code,?_⟩,?_,outside⟩
  · exact loop.sp.trans (congrArg (· + 8) sp)
  · refine Eq.trans ?_ saved.returning
    apply kept.read64
    have eq : (buffers a).sp = frame (buffers a) + BitVec.ofNat 64 32 := by unfold frame; bv_omega
    rw [eq]
    exact fun i hi => stack _ (stack_mem e.geometry (off := 32) (width := 8) (by decide) (by decide) i hi)
  · exact ret.trans (by cases os <;> rfl)

end Quic.StreamDrop.X86_64
