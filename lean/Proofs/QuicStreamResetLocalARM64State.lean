import Proofs.QuicStreamResetLocalARM64Bytes
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}

open Quic.StreamDrop (readLE_agree)

abbrev initialBytes {os : OS} (a : Invocation os) := bytes a.initial.mem
abbrev origin {os : OS} (a : Invocation os) := streamOf (initialBytes a) (buffers a)
abbrev errorCode {os : OS} (a : Invocation os) := errorOf (initialBytes a) (buffers a)
abbrev original {os : OS} (a : Invocation os) := arena (initialBytes a) (buffers a)
abbrev current {os : OS} (a : Invocation os) (t : State) := arena (bytes t.mem) (buffers a)
abbrev streamPtr {os : OS} (a : Invocation os) := (buffers a).state + BitVec.ofNat 64 (origin a)

theorem stack_keep {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Memory) (rd wr : Nat) (readFits : rd + 8 ≤ 16) (writeFits : wr + 8 ≤ 16)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) (value : Address) :
    (m.write64 (p.frame + BitVec.ofNat 64 wr) value).read64 (p.frame + BitVec.ofNat 64 rd) =
      m.read64 (p.frame + BitVec.ofNat 64 rd) := by
  let a := p.frame + BitVec.ofNat 64 wr
  have changed : MemoryFrame (fun q => ∃ k < 8, q = a + BitVec.ofNat 64 k) m
      (m.write64 a value) := StreamDrop.ARM64.MemoryFrame.word _ _ _ (fun i hi => ⟨i, hi, rfl⟩)
  apply changed.read64
  intro i hi ⟨j, hj, eq⟩
  have valid := geo.writeValid
  simp only [a, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have rNat := offset_nat valid (d := rd + i) (w := 1) (by change rd + i + 1 ≤ 16; omega) (by decide)
  have wNat := offset_nat valid (d := wr + j) (w := 1) (by change wr + j + 1 ≤ 16; omega) (by decide)
  change (p.frame + BitVec.ofNat 64 (rd+i)).toNat = (p.frame).toNat + (rd+i) at rNat
  change (p.frame + BitVec.ofNat 64 (wr+j)).toNat = (p.frame).toNat + (wr+j) at wNat
  rw [eq, wNat] at rNat
  omega

theorem stack_written {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Memory) (off : Nat) (fit : off + 8 ≤ 16) (value : Address) :
    (m.write64 (p.frame + BitVec.ofNat 64 off) value).read64 (p.frame + BitVec.ofNat 64 off) = value := by
  have fits := geo.stackInside fit
  have valid := geo.writeValid
  change (p.stackWrite).base.toNat + (p.stackWrite).size ≤ 2^64 at valid
  have endFit : (p.frame + BitVec.ofNat 64 off).toNat + 8 ≤ 2^64 := by unfold inside at fits; omega
  let a := p.frame + BitVec.ofNat 64 off
  let buf : Quic.HeapAlloc.Registered.Buffers := ⟨0, a, 0, 0, 0, 0, 8⟩
  have written := Quic.HeapAlloc.ARM64.state_write64_word (p := buf) m 0 value.toNat
    endFit (by change 0 + 8 ≤ 8; decide) value.isLt
  change Quic.HeapAlloc.ARM64.bytes (m.write64 (a + 0) (BitVec.ofNat 64 value.toNat)) =
    (Quic.HeapAlloc.Write.mk (a.toNat + 0) 8 value.toNat).apply
      (Quic.HeapAlloc.ARM64.bytes m) at written
  have ofNat : BitVec.ofNat 64 value.toNat = value := by simp
  have zero : a + (0 : Address) = a := by exact BitVec.add_zero a
  rw [zero, ofNat, Nat.add_zero] at written
  change (m.write64 a value).read64 a = value
  apply BitVec.eq_of_toNat_eq
  rw [← Quic.HeapAlloc.ARM64.le64 _ _ endFit, written, StreamDrop.read_write_eq]
  exact Nat.mod_eq_of_lt value.isLt


structure Control {os : OS} (a : Invocation os) (s : State) : Prop where
  sp : s.sp = (buffers a).frame
  live : s.status = .Running
  vec : s.vregs = a.initial.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
    s.regs.read j = a.initial.regs.read j
  state : reg s 0 = (buffers a).state
  offset : reg s 1 = (buffers a).offset
  fp : s.mem.read64 (buffers a).frame = reg a.initial 29
  link : s.mem.read64 ((buffers a).frame + 8) = reg a.initial 30
  memory : MemoryFrame (allowed (buffers a)) a.initial.mem s.mem

theorem Control.image (ctl : Control a s) (e : Loaded l a) :
    HasImage (buffers a).entry s.mem :=
  currentImage e ctl.memory

theorem keepStateWord {m u : Memory} (g : Geometry os.profile p)
    (writes : MemoryFrame p.stateRegion.Contains m u) (v : Address)
    (insideStack : ∀ i < 8, (p.stackRead os.profile).Contains (v + BitVec.ofNat 64 i)) :
    u.read64 v = m.read64 v :=
  writes.read64 v (fun i hi hit => g.stateApart (p.stackRead os.profile) (by simp) _ hit (insideStack i hi))

theorem Control.keep (ctl : Control a s) (e : Loaded l a)
    (sp : t.sp = s.sp) (live : t.status = s.status) (vec : t.vregs = s.vregs)
    (regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → t.regs.read j = s.regs.read j)
    (state : reg t 0 = reg s 0) (offset : reg t 1 = reg s 1)
    (writes : MemoryFrame (buffers a).stateRegion.Contains s.mem t.mem) : Control a t := by
  let p := buffers a
  have keep := keepStateWord e.geometry writes
  have memory := ctl.memory.trans (writes.weaken fun _ inState => Or.inl inState)
  have fp := keep (p.frame + BitVec.ofNat 64 0) (fun i hi =>
    writable_readable _ (e.geometry.stackMem (d := 0) (by decide) i hi))
  rw [show p.frame + BitVec.ofNat 64 0 = p.frame from BitVec.add_zero _] at fp
  have link := keep (p.frame + 8) (fun i hi =>
    writable_readable _ (e.geometry.stackMem (d := 8) (by decide) i hi))
  exact ⟨sp.trans ctl.sp,live.trans ctl.live,vec.trans ctl.vec,
    fun j hj n1 n2 => (regs j hj n1 n2).trans (ctl.regs j hj n1 n2),
    state.trans ctl.state,offset.trans ctl.offset,fp.trans ctl.fp,link.trans ctl.link,memory⟩
end Quic.StreamResetLocal.ARM64
