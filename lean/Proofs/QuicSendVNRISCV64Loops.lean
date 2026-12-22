import Proofs.QuicSendVNRISCV64Test
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def slowLog (base sp : Address) (l : Layout) (src : Address) (i off len : Nat) :=
  [touch base (i+24) false (sp+112) 8] ++ (testLog base (i+24) ++ byteLog base (i+24) l src off 0 len)

def fastLog (base sp : Address) (l : Layout) (src : Address) (i off len : Nat) :=
  frontLog base sp i ++ (coreLog base l src off len ++
    [touch base (i+20) false (sp+120) 8,quiet base (i+22)])

theorem slow (e : Entry p base s perm) (q : Site i)
    (h : Spilled p base src s t (i+24) off len)
    (span : ReadSpan p s src off len) (ne : mask (data p s) src off ≠ 0) :
    ∃ u, Path base t (slowLog base (stack s) (data p s) src i off len) u ∧
      At p base s u (i+70) ∧ Keep p src s t u off len ∧
      HasWord u 10 (cursor (data p s) (off+len)) := by
  obtain ⟨p24,a26⟩ := h.pos.load8 e h.held.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide))
    112 q.op24 (show stack s + sign_extend (m:=64) (112 : BitVec 12) = slot s 14 from rfl)
    (.inl ⟨rfl,14,by decide,rfl⟩) (slotAligned e (by decide))
  have amt := h.count
  unfold rd at amt
  rw [amt] at p24 a26
  rw [q.obs24 base h.held.sp] at p24
  have start : Moving p base src s t (set t (offset base (i+24+2)) 12 (BitVec.ofNat 64 len))
      (i+24) (i+24+2) off 0 len 0 := by
    refine ⟨⟨a26,h.held.set (by decide),rfl,fun _ _ _ => rfl,fun _ hj => by omega⟩,
      h.dest.keep (by decide),?_,written a26 (by decide),?_⟩
    · rw [show offset src 0 = src by simp [offset]]
      exact h.source.keep (by decide)
    · intro eq
      exfalso
      rcases q with rfl|rfl|rfl <;> revert eq <;> decide
  have origin : Origin (i+24) := by
    rcases q with rfl|rfl|rfl <;> unfold Origin <;> decide
  obtain ⟨v,l,j⟩ := testAlign e origin start
  rw [if_pos ne] at j
  obtain ⟨u,log,last⟩ := byteLoop (n:=len) e origin j span (by have := span.count;omega) (by omega)
  exact ⟨u,p24.trans (l.trans log),last.live.pos,last.live.keep,last.dest⟩

theorem fast (e : Entry p base s perm) (q : Site i)
    (h : Spilled p base src s t (i+14) off len)
    (span : ReadSpan p s src off len) (eq : mask (data p s) src off = 0) :
    ∃ u, Path base t (fastLog base (stack s) (data p s) src i off len) u ∧
      At p base s u (i+70) ∧ Keep p src s t u off len ∧
      HasWord u 10 (cursor (data p s) (off+len)) := by
  obtain ⟨a,l,j⟩ := enter e q h
  obtain ⟨v,c,r⟩ := core e j eq span (by have := span.count;omega)
    (by rcases q with rfl|rfl|rfl <;> decide)
  obtain ⟨p20,a22⟩ := r.pos.load8 e r.keep.held.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    120 q.op20 (show stack s + sign_extend (m:=64) (120 : BitVec 12) = slot s 15 from rfl)
    (.inl ⟨rfl,15,by decide,rfl⟩) (slotAligned e (by decide))
  have last := r.keep.last.trans h.last
  unfold rd at last
  rw [last] at p20 a22
  rw [q.obs20 base r.keep.held.sp] at p20
  obtain ⟨p22,a70⟩ := a22.go (dest:=i+70) e 48 q.op22
    (by rcases q with rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases q with rfl|rfl|rfl <;> decide)
  rw [q.obs22] at p22
  exact ⟨_,l.trans (c.trans (p20.trans p22)),a70,
    ((r.other a22 (by decide) (by decide)).jump a70).keep,(written a22 (by decide)).jump⟩

end Quic.SendVN.RISCV64
