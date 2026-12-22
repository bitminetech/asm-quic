import Proofs.QuicExpandLabelRISCV64Test
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

def slowLog (base sp : Address) (l : Address) (src : Address) (i off len : Nat) :=
  [touch base (i+30) false (sp+576) 8] ++ (testLog base (i+32) ++ byteLog base (i+32) l src off 0 len)

def fastLog (base sp : Address) (l : Address) (src : Address) (i off len : Nat) :=
  frontLog base sp i ++ (coreLog base l src off len ++
    [touch base (i+24) false (sp+584) 8,quiet base (i+28)])

theorem slow (e : Entry p base s perm) (q : Site i)
    (h : Spilled tag p base src s t (i+30) off len)
    (span : ReadSpan p s src off len) (ne : mask (stack s) src off ≠ 0) :
    ∃ u, Path base t (slowLog base (stack s) (stack s) src i off len) u ∧
      At p base s u (i+78) ∧ Keep tag p src s t u off len ∧
      HasWord u 10 (cursor (stack s) (off+len)) := by
  obtain ⟨p30,a34⟩ := h.pos.load8 e h.held.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide))
    576 q.op30 (show stack s + sign_extend (m:=64) (576 : BitVec 12) = slot s 72 from rfl)
    (.inl (slotRange e (by decide))) (slotAligned e (by decide))
  have amt := h.count
  unfold rd at amt
  rw [amt] at p30 a34
  rw [q.obs30 base h.held.sp] at p30
  have start : Moving tag p base src s t (set t (offset base (i+30+4)) 12 (BitVec.ofNat 64 len))
      (i+32) (i+30+4) off 0 len 0 := by
    refine ⟨⟨a34,h.held.set (by decide),rfl,fun _ _ => rfl,fun _ hj => by omega⟩,
      h.dest.keep (by decide),?_,written a34 (by decide),?_⟩
    · rw [show offset src 0 = src by simp [offset]]
      exact h.source.keep (by decide)
    · intro eq
      exfalso
      rcases q with rfl|rfl|rfl|rfl <;> revert eq <;> decide
  have origin : Origin (i+32) := by
    rcases q with rfl|rfl|rfl|rfl <;> unfold Origin <;> decide
  obtain ⟨v,l,j⟩ := testAlign e origin start
  rw [if_pos ne] at j
  obtain ⟨u,log,last⟩ := byteLoop (n:=len) e origin j span (by have := span.count;omega) (by omega)
  exact ⟨u,p30.trans (l.trans log),last.live.pos,last.live.keep,last.dest⟩

theorem fast (e : Entry p base s perm) (q : Site i)
    (h : Spilled tag p base src s t (i+18) off len)
    (span : ReadSpan p s src off len) (eq : mask (stack s) src off = 0) :
    ∃ u, Path base t (fastLog base (stack s) (stack s) src i off len) u ∧
      At p base s u (i+78) ∧ Keep tag p src s t u off len ∧
      HasWord u 10 (cursor (stack s) (off+len)) := by
  obtain ⟨a,l,j⟩ := enter e q h
  obtain ⟨v,c,r⟩ := core e j eq span (by have := span.count;omega)
    (by rcases q with rfl|rfl|rfl|rfl <;> decide)
  obtain ⟨p24,a28⟩ := r.pos.load8 e r.keep.held.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    584 q.op24 (show stack s + sign_extend (m:=64) (584 : BitVec 12) = slot s 73 from rfl)
    (.inl (slotRange e (by decide))) (slotAligned e (by decide))
  have last := r.keep.last.trans h.last
  unfold rd at last
  rw [last] at p24 a28
  rw [q.obs24 base r.keep.held.sp] at p24
  obtain ⟨p28,a78⟩ := a28.go (dest:=i+78) e 50 q.op28
    (by rcases q with rfl|rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases q with rfl|rfl|rfl|rfl <;> decide)
  rw [q.obs28] at p28
  exact ⟨_,l.trans (c.trans (p24.trans p28)),a78,
    ((r.other a28 (by decide) (by decide)).jump a78).keep,(written a28 (by decide)).jump⟩

end Quic.ExpandLabel.RISCV64
