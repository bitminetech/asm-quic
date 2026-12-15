import Proofs.QuicStreamResetLocalX86Bytes
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}

open Quic.StreamDrop (readLE_agree)

abbrev initialBytes {os : OS} (a : Invocation os) := bytes a.initial.mem
abbrev origin {os : OS} (a : Invocation os) := streamOf (initialBytes a) (buffers a)
abbrev errorCode {os : OS} (a : Invocation os) := errorOf (initialBytes a) (buffers a)
abbrev original {os : OS} (a : Invocation os) := arena (initialBytes a) (buffers a)
abbrev current {os : OS} (a : Invocation os) (t : Cpu) := arena (bytes t.mem) (buffers a)
abbrev streamPtr {os : OS} (a : Invocation os) := (buffers a).state + BitVec.ofNat 64 (origin a)

theorem codePC (e : Loaded l a) (j : Nat) (hit : j ∈ x86Sites) :
    canonical (addr (buffers a).entry j) = true := by
  apply (e.codeExecutable _ _).2
  apply address_inside _ e.geometry.codeValid
  change j < ((buffers a).code os.profile).size
  rw [code_size]
  exact (show ∀ i ∈ x86Sites, i < 69 by decide +kernel) _ hit

theorem childPC (e : Loaded l a) : canonical ((buffers a).entry + 96) = true := by
  have target : a.callee.actualEntry = (buffers a).entry + 96 :=
    (e.link.targets e.incoming.1).1.trans (by cases os <;> rfl)
  rw [← target]; exact e.canonicalChild

structure Control {os : OS} (a : Invocation os) (s : Cpu) : Prop where
  sp : s.regs.rsp = (buffers a).sp - 8
  live : s.ms = none
  env : ambient s = ambient a.initial
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  state : s.regs.rdi = (buffers a).state
  offset : s.regs.rsi = (buffers a).offset
  ret : s.mem.readSize .q (buffers a).sp = (buffers a).ret
  memory : MemoryFrame (allowed (buffers a)) a.initial.mem s.mem

theorem Control.image (ctl : Control a s) (e : Loaded l a) :
    readsImage s.mem.read (buffers a).entry x86Image :=
  currentImage e ctl.memory

theorem keepStateWord {m u : Mem} (g : Geometry os.profile p)
    (writes : MemoryFrame p.stateRegion.Contains m u) (v : Address)
    (insideStack : ∀ i < 8, (p.stackRead os.profile).Contains (v + BitVec.ofNat 64 i)) :
    u.readSize .q v = m.readSize .q v :=
  writes.read64 v (fun i hi hit => g.stateApart (p.stackRead os.profile) (by simp) _ hit (insideStack i hi))

theorem Control.keep (ctl : Control a s) (e : Loaded l a)
    (sp : t.regs.rsp = s.regs.rsp) (live : t.ms = s.ms) (env : ambient t = ambient s)
    (regs : ∀ j, preserved j → t.regs.get j = s.regs.get j)
    (state : t.regs.rdi = s.regs.rdi) (offset : t.regs.rsi = s.regs.rsi)
    (writes : MemoryFrame (buffers a).stateRegion.Contains s.mem t.mem) : Control a t := by
  let p := buffers a
  have keep := keepStateWord e.geometry writes
  have memory := ctl.memory.trans (writes.weaken fun _ inState => Or.inl inState)
  have ret := keep p.sp (by
    intro i hi
    have bound : 16 + 8 ≤ (p.stackRead os.profile).size := by cases os <;> exact Nat.le_refl 24
    have hit := offset_in e.geometry.stackValid
      (inside_offset e.geometry.stackValid (d := 16) (w := 8) bound (by decide)) hi
    have eq : ((buffers a).stackRead os.profile).base + BitVec.ofNat 64 16 = p.sp := by
      change p.sp - 16 + 16 = p.sp
      bv_omega
    rw [eq] at hit
    exact hit)
  exact ⟨sp.trans ctl.sp,live.trans ctl.live,env.trans ctl.env,
    fun j hj => (regs j hj).trans (ctl.regs j hj),state.trans ctl.state,offset.trans ctl.offset,
    ret.trans ctl.ret,memory⟩
end Quic.StreamResetLocal.X86_64
