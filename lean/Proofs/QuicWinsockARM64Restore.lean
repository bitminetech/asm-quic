import Proofs.QuicWinsockARM64Entry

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


theorem startupReady (e : Loaded .startup l p s) : Native .startup p (startupEntry s) := by
  have sp : (startupEntry s).sp = p.frame .arm .startup := by
    change s.sp-16-416 = p.sp-432
    rw [e.sp];bv_omega
  refine ⟨e.live,sp,by rw [sp];exact alignedFrame e.geometry,?_,sp,?_⟩
  · change s.pc+4+4+4+4+4+4 = p.entry + 24
    rw [e.pc];bv_omega
  · rw [MemoryFrame.writeable (startupMemory e)]
    exact e.stackWrite _ _ (by simpa [plus] using e.geometry.room 0 408 (by decide) (by decide))

theorem replyArea {c : BitVec 32} (r : Reply k p u c t) :
    MemoryFrame (area k p) u.mem t.mem :=
  ⟨r.outside,fun v => congrFun r.perm v,r.readable⟩

theorem aboveArea (g : Geometry .arm k p) (v : Address) (atTop : p.sp.toNat ≤ v.toNat + 16) :
    ¬ area k p v := by
  have f := g.frame_nat
  have low := g.low
  cases k <;> simp only [area,frameSize] at * <;> omega

theorem spilled (e : Loaded k l p s) :
    (startup0 s).mem.read64 (p.sp-16) = reg s 29 ∧
    (startup0 s).mem.read64 (p.sp-16+8) = p.ret := by
  simp only [startup0,e.sp,e.ret]
  rw [Quic.StreamCredit.ARM64.read64_write64_other,
     Quic.StreamCredit.ARM64.read64_write64,Quic.StreamCredit.ARM64.read64_write64]
  · exact ⟨rfl,rfl⟩
  · intro i hi j hj
    bv_omega

theorem savedPair (g : Geometry .arm k p) {m n : Memory} (scope : MemoryFrame (area k p) m n)
    (fp : m.read64 (p.sp-16) = reg s 29) (lr : m.read64 (p.sp-16+8) = p.ret) :
    n.read64 (p.sp-16) = reg s 29 ∧ n.read64 (p.sp-16+8) = p.ret := by
  have low := g.low
  have bound : 16 ≤ frameSize .arm k := by cases k <;> decide
  have safe : (Region.mk (p.sp-16) 16).Valid := by
    change (p.sp-16).toNat + 16 ≤ 2^64
    rw [show (p.sp-16).toNat = p.sp.toNat-16 from sub_fit p.sp (d := 16) (by omega)]
    omega
  have away (i : Nat) (hi : i < 16) : ¬ area k p (p.sp-16 + BitVec.ofNat 64 i) := by
    apply aboveArea g
    have num : (p.sp-16 + BitVec.ofNat 64 i).toNat = (p.sp-16).toNat+i :=
      offset_nat safe (w := 1) (by change i+1 ≤ 16;omega) (by decide)
    rw [num,show (p.sp-16).toNat = p.sp.toNat-16 from sub_fit p.sp (d := 16) (by omega)]
    omega
  refine ⟨(MemoryFrame.read64 scope _ fun i hi => away i (by omega)).trans fp,
    (MemoryFrame.read64 scope _ ?_).trans lr⟩
  intro i hi
  simpa [BitVec.ofNat_add,BitVec.add_assoc] using away (8+i) (by omega)

theorem reloadGrants (e : Loaded k l p s) (fr : Frame k p s.mem t.mem) (sp : t.sp = p.sp-16) :
    t.spAligned = true ∧ t.mem.canRead t.sp 8 = true ∧ t.mem.canRead (t.sp+8) 8 = true := by
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  refine ⟨Quic.StreamAdvance.ARM64.spAligned_of_mod _ ?_,?_⟩
  · have align : p.sp.toNat % 16 = 0 := e.geometry.align
    have low := e.geometry.low
    have bound : 16 ≤ frameSize .arm k := by cases k <;> decide
    rw [sp,show (p.sp-16).toNat = p.sp.toNat-16 from sub_fit p.sp (d := 16) (by omega)]
    omega
  · rw [sp];exact ⟨fr.readable _ _ (e.stackRead _ _ lo),fr.readable _ _ (e.stackRead _ _ hi)⟩

theorem startupKeep {v : State} {c : BitVec 32}
    (reply : Reply .startup p (startupEntry s) c v) (fp : v.mem.read64 (v.sp+416) = reg s 29) :
    Preserved s (startup12 (startup11 (startup10 (startup9 v)))) := by
  refine ⟨?_,reply.keep.2.1,reply.keep.2.2⟩
  intro j lo hi
  have ne (n : BitVec 5) (h : n.toNat < 18 ∨ 30 ≤ n.toNat) : j ≠ n := by
    intro eq;subst j;omega
  have n0 := ne 0#5 (by decide)
  have n1 := ne 1#5 (by decide)
  have n16 := ne 16#5 (by decide)
  have n30 := ne 30#5 (by decide)
  have h := reply.keep.1 j lo hi
  by_cases n29 : j = 29#5
  · subst j
    exact fp
  · simp only [startupEntry,startup0,startup1,startup2,startup3,startup4,startup5,startup6,
      startup7,startup8,startup9,startup10,startup11,startup12,reg,RegFile.read,RegFile.write] at h ⊢
    simp [n0,n1,n16,n30,n29] at h ⊢
    exact h

end Quic.Winsock.ARM64
