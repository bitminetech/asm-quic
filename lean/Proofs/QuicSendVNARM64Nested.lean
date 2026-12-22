import Proofs.QuicSendVNARM64Draw
import Proofs.QuicSendVNKeyBounds
import Proofs.QuicRandomARM64Equal
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
theorem stackAccess (e : Entry os base s) (p : Address)
    (lo : s.sp.toNat - 768 ≤ p.toNat) (hi : p.toNat < s.sp.toNat) :
    s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  have room := e.room
  have low : (s.sp-768).toNat = s.sp.toNat-768 := minusNat s.sp 768 room
  let k := p.toNat - (s.sp.toNat - 768)
  have fit : k + 1 ≤ 768 := by unfold k;omega
  have eq : p = offset (s.sp-768) k := by
    apply BitVec.eq_of_toNat_eq
    rw [offsetNat _ _ (by unfold k;omega)]
    unfold k;omega
  rw [eq]
  exact ⟨e.stackRead k _ fit,e.stackWrite k _ fit⟩

theorem Drawing.access (h : Drawing base s t) (e : Entry os base s) (a : Address)
    (lo : s.sp.toNat - 768 ≤ a.toNat) (hi : a.toNat < s.sp.toNat) :
    t.mem.canRead a 1 = true ∧ t.mem.canWrite a 1 = true := by
  obtain ⟨r,w⟩ := stackAccess e a lo hi
  rw [writable h.ready.stable.keep]
  exact ⟨h.ready.stable.keep.readable _ _ r,w⟩

theorem Drawing.safe (h : Drawing base s t) (e : Entry os base s) (ha : stackFree s a) :
    Quic.Random.ARM64.free t a := by
  unfold Quic.Random.ARM64.free
  rw [h.sp,stackNat e]
  have := e.room
  unfold stackFree at ha
  omega

theorem Drawing.key (h : Drawing base s t) :
    Quic.Random.ARM64.key t = (pointers s).node+224 := congrArg (· + 224) h.node

theorem Drawing.countNat (h : Drawing base s t) : Quic.Random.ARM64.size t = 1 := by
  change (reg t 1).toNat = _
  rw [h.count];rfl

theorem Drawing.counter (h : Drawing base s t) :
    Quic.Random.ARM64.counter t = (pointers s).node+256 := by
  rw [Quic.Random.ARM64.counter,h.key,BitVec.add_assoc];rfl

theorem Drawing.clear (h : Drawing base s t) (e : Entry os base s)
    (ha : free s a) : Quic.Random.ARM64.clearAt t a := by
  refine ⟨h.safe e ha.1,?_,?_⟩
  · rw [Quic.Random.ARM64.other,h.counter];exact ha.2.1
  · have dst : Quic.Random.ARM64.dst t = (data s).slot+64 := h.dst
    rw [Quic.Random.ARM64.away,dst,h.countNat]
    exact h.ready.slot.dstFree ha.2.2

theorem Drawing.code (h : Drawing base s t) (e : Entry os base s) :
    Quic.Random.ARM64.HasImage (randomPC base) (disp os) t.mem := by
  intro i
  have length : (Quic.Random.ARM64.words (disp os)).length = 66 := by
    simp [Quic.Random.ARM64.words]
    rfl
  have fit : i.val < 66 := by simpa only [length] using i.isLt
  obtain ⟨al,exec,read⟩ := e.randomCode i
  have same (j : Nat) (hj : j < 4) :
      t.mem.cells (offset (randomPC base) (4*i.val) + BitVec.ofNat 64 j) =
      s.mem.cells (offset (randomPC base) (4*i.val) + BitVec.ofNat 64 j) := by
    rw [show offset (randomPC base) (4*i.val) + BitVec.ofNat 64 j =
      offset (randomPC base) (4*i.val+j) from plus _ _ _]
    exact h.ready.stable.clearRead e (e.randomFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  unfold Memory.canExec at *
  rw [allPerm_agrees s.mem t.mem _ _ _ same]
  exact exec

theorem Drawing.localAccess (h : Drawing base s t) (e : Entry os base s)
    (hi : i+k ≤ 624) :
    t.mem.canRead (offset (t.sp-624) i) k = true ∧
    t.mem.canWrite (offset (t.sp-624) i) k = true := by
  rw [h.sp,stack,BitVec.sub_sub,show (144+624 : Address) = 768 by decide,writable h.ready.stable.keep]
  exact ⟨h.ready.stable.keep.readable _ _ (e.stackRead i k (by omega)),e.stackWrite i k (by omega)⟩

theorem nestedOffset (t : State) (d i : Nat) (hi : d ≤ 624) :
    offset (t.sp-BitVec.ofNat 64 d) i = offset (t.sp-624) (624-d+i) := by
  rw [offset,offset,BitVec.ofNat_add,← BitVec.add_assoc]
  have eq : BitVec.ofNat 64 (624-d) + BitVec.ofNat 64 d = 624 := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel hi];rfl
  rw [← eq];bv_omega

end Quic.SendVN.ARM64
