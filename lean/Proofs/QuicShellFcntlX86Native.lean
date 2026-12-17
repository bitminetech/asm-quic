import Proofs.QuicShellFcntlX86Scalar

namespace Quic.ShellFcntl.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .macosX86} {p : Key} {s t u : Cpu} {es : List Event}

theorem congrStep {v : Cpu} {ev obs : Event}
    (path : Segment (engine p) p t (obs :: es) v)
    (eq : obs = ev) : Segment (engine p) p t (ev :: es) v := eq ▸ path

theorem alignedFrame (g : Geometry .x86 p) :
    (p.frame .x86).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 8 := g.align
  simp only [frameSize] at * <;> omega

theorem replyFrame {c : BitVec 32} (r : Reply p u c t) : Frame p u.mem t.mem :=
  fun v h => r.outside v (fun h' => h (h'.elim (fun x => .inl x.1) (fun y => .inr (.inr y))))

theorem possible (u : Cpu) (code : BitVec 32) : ∃ v, Reply p u code v := by
  refine ⟨{u with regs := {u.regs with rax := code.zeroExtend 64, rsp := u.regs.rsp+8}, rip := u.mem.readSize .q u.regs.rsp, ms := none, flags := {u.flags with df := false}},
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun _ _ => rfl⟩
  simp [BitVec.zeroExtend]

theorem savedReturn (e : Loaded l p s) (fr : Frame p s.mem t.mem) :
    t.mem.readSize .q p.sp = p.ret := by
  refine (MemoryFrame.read64 fr _ ?_).trans e.ret
  exact fun _ hi => e.geometry.protectedReturn _ (offset_in e.geometry.high
    (show inside (p.saved .x86) p.sp 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem canonicalStub (e : Loaded l p s) : canonical p.stub = true := by
  apply e.canonicalCode
  right
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right
    (show 0 < (image .x86).stub.length by decide)⟩

theorem lowResult (v : Val) : Value.trunc .d v = (v.setWidth 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (v &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change v.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

abbrev Before (p : Key) := MemoryFrame (p.stack .x86).Contains

theorem loosen {m n : Mem} (fr : Before p m n) : Frame p m n :=
  fun v h => fr v (fun x => h (.inl x))

theorem readInput (e : Loaded l p s) (fr : Frame p s.mem t.mem) (v : Address)
    (fit : inside p.inSlot v 8) : t.mem.readSize .q v = s.mem.readSize .q v :=
  MemoryFrame.read64 fr v fun _ h =>
    e.geometry.arguments.2.2.2.2.2 _ (offset_in e.geometry.arguments.1 fit h)

theorem inputRooms (g : Geometry .x86 p) :
    inside p.inSlot p.input 8 ∧ inside p.inSlot (p.input+8) 8 ∧ inside p.inSlot (p.input+16) 8 :=
  ⟨⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 24) _⟩,
    inside_offset g.arguments.1 (d := 8) (w := 8) (by change 8+8 ≤ 24;decide) (by decide),
    inside_offset g.arguments.1 (d := 16) (w := 8) (by change 16+8 ≤ 24;decide) (by decide)⟩

theorem hold (g : Geometry .x86 p) {c : BitVec 32} (r : Reply p u c t)
    (loc : Address) (fit : inside (p.stack .x86) loc 8)
    (hi : (p.frame .x86).toNat ≤ loc.toNat) :
    t.mem.readSize .q loc = u.mem.readSize .q loc := by
  have f : MemoryFrame (area p) u.mem t.mem :=
    r.outside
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

end Quic.ShellFcntl.X86_64
