import Proofs.QuicStreamDropARM64Invoke

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem afterReceive (e : Loaded l a) (room : Room os.profile (buffers a))
    (ctl : Control a s)
    {input : RX.Input (bytes s.mem) (childArgs a d s)}
    (coords : childArgs a d s = receiveBuffers os.profile (buffers a))
    {t : State} {es : List Event}
    (child : StreamDropRx.ARM64.Behavior (childCall a d s input) t es) :
    Restored a t ∧ t.pc = pcAt (buffers a) 104 ∧
    MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem t.mem := by
  let p := buffers a
  let q := receiveBuffers os.profile p
  let c := childCall a d s input
  have cx : StreamDropRx.ARM64.buffers c = q := coords
  obtain ⟨_,_,_,_,loop⟩ := child.loop
  have ret := loop.ret
  have mem := loop.mem
  rw [cx] at ret mem
  have kept : MemoryFrame (StreamDropRx.ARM64.allowed os q) s.mem t.mem := ⟨mem.outside,mem.perm,mem.readable⟩
  have outside : MemoryFrame (fun v => ¬ untouched os.profile p v) a.initial.mem t.mem := by
    refine (ctl.memory.weaken ?_).trans (kept.weaken ?_)
    · rintro v (st|stk) ok
      · exact ok.1 st
      · exact ok.2.1 stk
    · rintro v (st|stk) ok
      · exact ok.1 st
      · exact ok.2.2 stk
  have stack (v : Address) (hit : (p.stackRead os.profile).Contains v) :
      ¬ StreamDropRx.ARM64.allowed os q v := by
    rintro (st|stk)
    · exact e.geometry.stateApart (p.stackRead os.profile) (by simp [p]) _ st hit
    · exact room.frames _ hit stk
  have code (i : Nat) (hi : i < 116) :
      ¬ StreamDropRx.ARM64.allowed os q (pcAt p i) := by
    have hit : (p.code os.profile).Contains (pcAt p i) :=
      address_inside p.entry e.geometry.codeValid (by change i < (p.code os.profile).size; rwa [code_size])
    rintro (st|stk)
    · exact e.geometry.stateApart (p.code os.profile) (by simp [p]) _ st hit
    · rw [StreamDropRx.ARM64.stackWrite_arm, ← StreamDropRx.ARM64.stackRead_arm] at stk
      exact room.outerCode _ hit stk
  have same (off : Nat) (fit : off + 8 ≤ 48) :
      t.mem.read64 (frame p + BitVec.ofNat 64 off) = s.mem.read64 (frame p + BitVec.ofNat 64 off) := by
    apply kept.read64
    exact fun i hi => stack _ (stack_mem e.geometry fit (by decide) i hi)
  refine ⟨⟨loop.sp.trans ctl.sp,loop.live,loop.vec.trans ctl.vregs,
    fun j hj h1 h2 => (loop.regs j hj).trans (ctl.regs j hj h1 h2),
    kept.wrapper (ctl.image e) code,?_,?_,(same 8 (by decide)).trans ctl.saved.lr⟩,?_,outside⟩
  · intro off fit
    exact kept.readable _ _ (ctl.read e _ _ (Or.inr (Or.inr (stack_inside e.geometry fit (by decide)))))
  · have fp := same 0 (by decide)
    rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at fp
    exact fp.trans ctl.saved.fp
  · exact ret.trans (by cases os <;> rfl)

end Quic.StreamDrop.ARM64
