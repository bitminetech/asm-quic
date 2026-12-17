import Proofs.QuicWinsockARM64Scalar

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


theorem congrStep {v : State} {ev obs : Event}
    (path : Segment (engine k p) p t (obs :: es) v)
    (eq : obs = ev) : Segment (engine k p) p t (ev :: es) v := eq ▸ path

theorem alignedFrame (g : Geometry .arm k p) :
    (p.frame .arm k).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 0 := g.align
  cases k <;> simp only [frameSize] at * <;> omega

theorem replyFrame {c : BitVec 32} (r : Reply k p u c t) : Frame k p u.mem t.mem :=
  ⟨fun v h => r.outside v (fun h' => h (.inl h'.1)),fun v => congrFun r.perm v,r.readable⟩

theorem possible (u : State) (code : BitVec 32) : ∃ v, Reply k p u code v := by
  refine ⟨{u with regs := u.regs.write 0 (code.zeroExtend 64), pc := reg u 30, status := .Running}, rfl,rfl,rfl,⟨?_,fun _ _ _ => rfl,rfl⟩,?_,fun _ _ => rfl,rfl,fun _ _ h => h⟩
  · intro j h _
    have n : j ≠ 0#5 := by intro he;subst j;contradiction
    simp [reg, RegFile.write, RegFile.read,n]
  · simp [reg, RegFile.write, RegFile.read,BitVec.zeroExtend]

theorem page (x d : Address) (sm : d &&& 4095#64 = d)
    (al : x.toNat % 4096 = 0) : (x+d) &&& 0xfffffffffffff000#64 = x := by
  have low : x &&& 4095#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change x.toNat &&& (2^12-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod];exact al
  have hi : x &&& ~~~4095#64 = x := by
    have h := @BitVec.and_or_distrib_left 64 x 4095#64 (~~~4095#64)
    rw [BitVec.or_not_self,BitVec.and_allOnes,low] at h
    simp at h
    exact h.symm
  have sep : x &&& d = 0 := by
    rw [← sm,BitVec.and_comm d,← BitVec.and_assoc,low];simp
  have clear : d &&& ~~~4095#64 = 0 := by
    rw [← sm,BitVec.and_assoc,BitVec.and_not_self];simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ sep,BitVec.and_comm,BitVec.and_or_distrib_left,
    BitVec.and_comm _ x,BitVec.and_comm _ d]
  change x &&& ~~~4095#64 ||| d &&& ~~~4095#64 = x
  rw [hi,clear];simp

theorem thunkAddress (e : Loaded k l p s) :
    (p.stub &&& 0xfffffffffffff000#64)+4096+
      (if k = .startup then 0xc08 else 0xbf8) = p.slot := by
  have al : l.slide.toNat % 4096 = 0 := l.pageSlide
  have al' : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
    change (5368827904+l.slide.toNat)%4096 = 0
    omega
  rw [e.linked.stub,e.linked.slot]
  cases k
  · change ((0x14001dcb0#64+l.slide) &&& _) + 4096 + 0xc08 = 0x14001ec08#64+l.slide
    rw [show 0x14001dcb0#64+l.slide = (0x14001d000#64+l.slide)+0xcb0 by bv_omega,
      page _ _ (by decide) al']
    bv_omega
  · change ((0x14001dcbc#64+l.slide) &&& _) + 4096 + 0xbf8 = 0x14001ebf8#64+l.slide
    rw [show 0x14001dcbc#64+l.slide = (0x14001d000#64+l.slide)+0xcbc by bv_omega,
      page _ _ (by decide) al']
    bv_omega

end Quic.Winsock.ARM64
