import Proofs.QuicWinsockX86Scalar

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {k : Service} {p : Key} {s t u : Cpu} {es : List Event}


theorem congrStep {v : Cpu} {ev obs : Event}
    (path : Segment (engine k p) p t (obs :: es) v)
    (eq : obs = ev) : Segment (engine k p) p t (ev :: es) v := eq ▸ path

theorem alignedFrame (g : Geometry .x86 k p) :
    (p.frame .x86 k).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 8 := g.align
  cases k <;> simp only [frameSize] at * <;> omega

theorem replyFrame {c : BitVec 32} (r : Reply k p u c t) : Frame k p u.mem t.mem :=
  fun v h => r.outside v (fun h' => h (.inl h'.1))

theorem possible (u : Cpu) (code : BitVec 32) : ∃ v, Reply k p u code v := by
  refine ⟨{u with regs := {u.regs with rax := code.zeroExtend 64, rsp := u.regs.rsp+8}, rip := u.mem.readSize .q u.regs.rsp, ms := none, flags := {u.flags with df := false}},
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,?_,fun _ _ => rfl⟩
  simp [BitVec.zeroExtend]

theorem savedReturn (e : Loaded k l p s) (fr : Frame k p s.mem t.mem) :
    t.mem.readSize .q p.sp = p.ret := by
  refine (MemoryFrame.read64 fr _ ?_).trans e.ret
  exact fun _ hi => e.geometry.protectedReturn _ (offset_in e.geometry.high
    (show inside (p.saved .x86) p.sp 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem canonicalStub (e : Loaded k l p s) : canonical p.stub = true := by
  apply e.canonicalCode
  right
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right
    (show 0 < (image .x86 k).stub.length by cases k <;> decide)⟩

theorem lowResult (v : Val) : Value.trunc .d v = (v.setWidth 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (v &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change v.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

end Quic.Winsock.X86_64
