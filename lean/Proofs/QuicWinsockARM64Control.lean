import Proofs.QuicWinsockARM64Restore

namespace Quic.Winsock.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {k : Service} {p : Key} {s t u : State} {es : List Event}

def resetEntry (s : State) : State :=
  reset18 (reset17 (reset16 (reset15 (reset14 (reset13 (reset12 (reset11 (reset10 (reset9 (reset8 (reset7 (reset6 (reset5 (reset4 (reset3 (reset2 (reset1 (reset0 s))))))))))))))))))


open Quic.StreamCredit.ARM64 (read64_write64 read64_write64_other)

theorem clearFrame {A : Address → Prop} (m : Memory) (a : Address)
    (grant : ∀ i < 4, A (a + BitVec.ofNat 64 i)) : MemoryFrame A m (m.write32 a 0) := by
  refine ⟨?_,fun q => Quic.StreamAdvance.ARM64.perm_write32 m a q 0,
    fun q w => Quic.HeapAlloc.ARM64.readable_write32 m a q 0 w⟩
  intro q no
  have out (i : Nat) (h : i < 4) : q ≠ a + BitVec.ofNat 64 i :=
    fun eq => no (eq ▸ grant i h)
  have other (m : Memory) (a : Address) (v : BitVec 8) (ne : q ≠ a) :
      (m.write8 a v).read8 q = m.read8 q := by simp [Memory.read8,Memory.write8,ne]
  unfold Memory.write32
  rw [other _ _ _ (out 3 (by decide)),other _ _ _ (out 2 (by decide)),
    other _ _ _ (out 1 (by decide)),other _ _ _ (out 0 (by decide))]

theorem clearAway (m : Memory) (a b : Address)
    (apart : ∀ i < 8, ∀ j < 4, b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    (m.write32 a 0).read64 b = m.read64 b := by
  have fr := clearFrame (A := fun v => ∃ i < 4, v = a + BitVec.ofNat 64 i) m a
    (fun i h => ⟨i,h,rfl⟩)
  exact MemoryFrame.read64 fr b (fun i hi ⟨j,hj,eq⟩ => apart i hi j hj eq)

theorem zero32 (m : Memory) (a : Address) : (m.write32 a 0).read32 a = 0 := by
  simp [Memory.read32,Memory.write32,Memory.read8,Memory.write8]

def stackData (m : Memory) (f out : Address) : Memory :=
  ((m.write64 (f+8) out).write64 f 0).write32 (f+16) 0

theorem stackReads (m : Memory) (f out : Address) :
    (stackData m f out).read64 f = 0 ∧
    (stackData m f out).read64 (f+8) = out ∧
    (stackData m f out).read32 (f+16) = 0 := by
  unfold stackData
  refine ⟨?_,?_,zero32 _ _⟩
  · rw [clearAway,read64_write64]
    intro i hi j hj;bv_omega
  · rw [clearAway,read64_write64_other,read64_write64]
    all_goals intro i hi j hj;bv_omega

theorem stackAbove (m : Memory) (f out : Address) (d : Nat) (lo : 32 ≤ d) (hi : d ≤ 40) :
    (stackData m f out).read64 (plus f d) = m.read64 (plus f d) := by
  unfold stackData plus
  rw [clearAway,read64_write64_other,read64_write64_other]
  all_goals intro i h j h';bv_omega

theorem resetSp (e : Loaded .reset l p s) : s.sp-16-32 = p.frame .arm .reset := by
  rw [e.sp];change p.sp-16-32 = p.sp-48;bv_omega

theorem resetData (e : Loaded .reset l p s) :
    (resetEntry s).mem = stackData (startup0 s).mem (p.frame .arm .reset) p.output := by
  rw [← resetSp e,← (e.inputs rfl).2.1];rfl

theorem resetMemory (e : Loaded .reset l p s) : Frame .reset p s.mem (resetEntry s).mem := by
  rw [resetData e]
  have g := e.geometry
  have room : inside (p.stack .arm .reset) (p.frame .arm .reset) 8 := by
    simpa [plus] using g.room 0 8 (by decide) (by decide)
  exact (pushed e).trans <| MemoryFrame.trans
    (MemoryFrame.word _ _ _ fun _ h => .inl (offset_in g.stackValid
      (g.room 8 8 (by decide) (by decide)) h)) <| MemoryFrame.trans
    (MemoryFrame.word _ _ _ fun _ h => .inl (offset_in g.stackValid room h))
    (clearFrame _ _ fun _ h => .inl (offset_in g.stackValid (g.room 16 4 (by decide) (by decide)) h))

end Quic.Winsock.ARM64
