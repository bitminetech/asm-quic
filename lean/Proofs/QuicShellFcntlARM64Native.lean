import Proofs.QuicWinsockARM64Native
import Proofs.QuicShellFcntlARM64Scalar

namespace Quic.ShellFcntl.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .macosArm} {p : Key} {s t u : State} {es : List Event}

theorem congrStep {v : State} {ev obs : Event}
    (path : Segment (engine p) p t (obs :: es) v)
    (eq : obs = ev) : Segment (engine p) p t (ev :: es) v := eq ▸ path

theorem alignedFrame (g : Geometry .arm p) :
    (p.frame .arm).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 0 := g.align
  simp only [frameSize] at * <;> omega

theorem replyFrame {c : BitVec 32} (r : Reply p u c t) : Frame p u.mem t.mem :=
  ⟨fun v h => r.outside v (fun h' => h (h'.elim (fun x => .inl x.1) (fun y => .inr (.inr y)))),fun v => congrFun r.perm v,r.readable⟩

theorem possible (u : State) (code : BitVec 32) : ∃ v, Reply p u code v := by
  refine ⟨{u with regs := u.regs.write 0 (code.zeroExtend 64), pc := reg u 30, status := .Running}, rfl,rfl,rfl,⟨?_,fun _ _ _ => rfl,rfl⟩,?_,fun _ _ => rfl,rfl,fun _ _ h => h⟩
  · intro j h _
    have n : j ≠ 0#5 := by intro he;subst j;contradiction
    simp [reg, RegFile.write, RegFile.read,n]
  · simp [reg, RegFile.write, RegFile.read,BitVec.zeroExtend]

theorem spillRooms (g : Geometry .arm p) :
    inside (p.stack .arm) (p.sp-16) 8 ∧ inside (p.stack .arm) (p.sp-16+8) 8 := by
  obtain ⟨lo,hi⟩ := g.spill
  have max := g.stackValid
  have eq : (p.sp-16+8).toNat = (p.sp-16).toNat+8 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.sp-16).toNat + 8 < 2^64
      unfold Region.Valid at max
      omega
  unfold inside
  rw [eq]
  omega

theorem pushed (e : Loaded l p s) : MemoryFrame (p.stack .arm).Contains s.mem (op0 s).mem := by
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  simp only [op0,e.sp]
  exact MemoryFrame.trans
    (MemoryFrame.word _ _ _ (fun _ lt => offset_in e.geometry.stackValid lo lt))
    (MemoryFrame.word _ _ _ (fun _ lt => offset_in e.geometry.stackValid hi lt))

theorem thunkAddress (e : Loaded l p s) :
    (p.stub &&& 0xfffffffffffff000#64)+49152+168 = p.slot := by
  have al : l.slide.toNat % 16384 = 0 := l.pageSlide
  have al' : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
    change (4295081984+l.slide.toNat)%4096 = 0
    omega
  rw [e.linked.stub,e.linked.slot]
  change ((0x10001c5ec#64+l.slide) &&& _) + _ + _ = 0x1000280a8#64+l.slide
  rw [show 0x10001c5ec#64+l.slide = (0x10001c000#64+l.slide)+1516 by bv_omega,
    Quic.Winsock.ARM64.page _ _ (by decide) al']
  bv_omega

abbrev Before (p : Key) := MemoryFrame (p.stack .arm).Contains

theorem loosen {m n : Memory} (fr : Before p m n) : Frame p m n :=
  fr.weaken (fun _ h => .inl h)

theorem readInput (e : Loaded l p s) (fr : Frame p s.mem t.mem) (v : Address)
    (fit : inside p.inSlot v 8) : t.mem.read64 v = s.mem.read64 v :=
  MemoryFrame.read64 fr v fun _ h =>
    e.geometry.arguments.2.2.2.2.2 _ (offset_in e.geometry.arguments.1 fit h)

theorem inputRooms (g : Geometry .arm p) :
    inside p.inSlot p.input 8 ∧ inside p.inSlot (p.input+8) 8 ∧ inside p.inSlot (p.input+16) 8 :=
  ⟨⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 24) _⟩,
    inside_offset g.arguments.1 (d := 8) (w := 8) (by change 8+8 ≤ 24;decide) (by decide),
    inside_offset g.arguments.1 (d := 16) (w := 8) (by change 16+8 ≤ 24;decide) (by decide)⟩

theorem hold (g : Geometry .arm p) {c : BitVec 32} (r : Reply p u c t)
    (loc : Address) (fit : inside (p.stack .arm) loc 8)
    (hi : (p.frame .arm).toNat+8 ≤ loc.toNat) :
    t.mem.read64 loc = u.mem.read64 loc := by
  have f : MemoryFrame (area p) u.mem t.mem :=
    ⟨r.outside,fun v => congrFun r.perm v,r.readable⟩
  apply MemoryFrame.read64 f
  intro i lt h
  have valid : (Region.mk loc 8).Valid := by
    have ub := fit.2
    have lim := g.stackValid
    unfold Region.Valid at *
    simp only
    omega
  have eq : (loc + BitVec.ofNat 64 i).toNat = loc.toNat + i :=
    offset_nat valid (d := i) (w := 1) lt (by decide)
  rcases h with ⟨_,low⟩ | slot
  · omega
  · exact (g.protectedSlot _ slot).1 (offset_in g.stackValid fit lt)

end Quic.ShellFcntl.ARM64
