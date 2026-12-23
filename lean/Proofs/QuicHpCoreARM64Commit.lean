import Proofs.QuicHpCoreARM64Return
import Proofs.QuicHpCoreARM64Restore
import Proofs.QuicHpCorePair

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (store64)
open Quic.MessageHash.ARM64 (writable)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
attribute [local irreducible] Memory.read64 Memory.write64
variable {os : OS} {base : Address} {s t : State}

theorem Stable.mask (h : Stable s t.mem) (e : Entry os base s) (src : Address) :
    Stable s (copyPair t.mem src (reg s 2)) := by
  refine ⟨store64 (store64 h.keep),?_⟩
  intro p hp
  have miss : ¬within (reg s 2) 16 p := by
    rcases hp with f | f
    · exact f.2
    · intro hit
      apply e.buffers.mask.apart p hit
      rw [within,e.low]
      have := e.room
      omega
  have lo := maskAway e.buffers.mask.bound miss 0 (by decide)
  simp [atByte,pointers] at lo
  unfold copyPair
  refine (write64_outside _ _ _ _ (maskAway e.buffers.mask.bound miss 8 (by decide))).trans ?_
  refine (write64_outside _ _ _ _ lo).trans ?_
  exact h.frame _ hp

def finishLog (base : Address) (s : State) : List Event :=
  [⟨base+112,4,[]⟩,⟨base+116,4,[(.read,staging s+64,16)]⟩,
   ⟨base+120,4,[(.write,reg s 2,16)]⟩,⟨base+124,4,[]⟩]

theorem commit (e : Entry os base s) (h : Resumed base s t) :
    ∃ u, Path (win os) base t (finishLog base s) u ∧ Written base s u ∧ reg u 0 = 0 ∧
      ∀ i : Fin 16, u.mem.read8 (atByte (reg s 2) i.val) =
        (expected (pointers s) s.mem.read8)[i].toBitVec := by
  let a := {t with pc := t.pc+4}
  have p28 := one (s:=t) (t:=a) (k:=28) (h.stable.code e) (by decide) h.pc h.live
    (dec28 (win os)) ((op28_eq _ t).trans (by simp [op28,a];exact h.status))
  have pc29 : a.pc = base+116 := by change t.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have al : a.spAligned = true := by
    apply aligned
    change t.sp.toNat % 16 = 0
    rw [h.sp,e.stageNat]
    have := spMod e
    have := e.room
    omega
  have rd (i : Nat) (hi : i+8 ≤ 96) : t.mem.canRead (t.sp+BitVec.ofNat 64 i) 8 = true := by
    apply h.stable.keep.readable
    have r := e.stackRead (1424+i) 8 (by omega)
    unfold Quic.Random.offset at r
    rw [BitVec.ofNat_add,← BitVec.add_assoc,show s.sp-1616+BitVec.ofNat 64 1424 = staging s by
      unfold staging;bv_omega] at r
    rw [h.sp];exact r
  have p29 := one (s:=a) (t:=op29 a) (k:=29) (h.stable.code e) (by decide) pc29 h.live
    (dec29 (win os)) (op29_eq _ a al (rd 64 (by decide)) (by rw [BitVec.add_assoc];exact rd 72 (by decide)))
  let b := op29 a
  have pc30 : b.pc = base+120 := by change a.pc+4 = _;rw [pc29,BitVec.add_assoc];rfl
  have dst : reg b 20 = reg s 2 := h.dst
  have p30 := one (s:=b) (t:=op30 b) (k:=30) (h.stable.code e) (by decide) pc30 h.live
    (dec30 (win os)) (op30_eq _ b
      (by rw [dst];change t.mem.canWrite _ _ = _;rw [writable h.stable.keep];simpa [Quic.Reseed.offset] using e.maskWrite 0 8 (by decide))
      (by rw [dst];change t.mem.canWrite _ _ = _;rw [writable h.stable.keep];exact e.maskWrite 8 8 (by decide)))
  let c := op30 b
  have pc31 : c.pc = base+124 := by change b.pc+4 = _;rw [pc30,BitVec.add_assoc];rfl
  have mem : c.mem = copyPair t.mem (staging s+64) (reg s 2) := by
    change (t.mem.write64 (reg b 20) (t.mem.read64 (t.sp+64))).write64 (reg b 20+8) (t.mem.read64 (t.sp+64+8)) = _
    rw [dst,h.sp];rfl
  have stable : Stable s c.mem := mem.symm ▸ h.stable.mask e _
  have p31 := one (s:=c) (t:=op31 c) (k:=31) (stable.code e) (by decide) pc31 h.live
    (dec31 (win os)) (op31_eq _ c)
  have sp : a.sp = staging s := h.sp
  simp only [observe,sp,dst] at p28 p29 p30 p31
  refine ⟨_,p28.trans (p29.trans (p30.trans p31)),⟨?_,h.live,?_,stable⟩,h.status,?_⟩
  · change c.pc+4 = _;rw [pc31,BitVec.add_assoc];rfl
  · change t.sp+96 = _;rw [h.sp];unfold staging stack;bv_omega
  · intro i
    change c.mem.read8 _ = _
    rw [mem,copyPair_bytes]
    exact h.output i

#print axioms commit

end Quic.HpCore.ARM64
