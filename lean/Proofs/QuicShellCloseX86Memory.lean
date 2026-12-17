import Proofs.QuicShellCloseX86Service
import Proofs.QuicShellCloseLoop
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicDerIntGetX86_64Memory

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open X86

variable {os : OS} {p : Key} {s t : Cpu}
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

theorem replyFrame {v} (r : Reply os p s v t) :
    MemoryFrame (p.stack (profile os)).Contains s.mem t.mem :=
  outside r

def scope (os : OS) (p : Key) (i : Nat) (x : Address) :=
  (p.stack (profile os)).Contains x ∨ (Region.mk (p.ctx+8) 8).Contains x ∨
    (i < 4 ∧ (p.report (profile os) i).Contains x)

theorem wordsKeep (g : Geometry (profile os) p) {i : Nat} (bound : i ≤ 4)
    (f : MemoryFrame (scope os p i) s.mem t.mem) : (model os).Keeps p i s t := by
  have h := g.extent
  have keep (d : Nat) (fits : d+8 ≤ 176)
      (cnt : d+8 ≤ 8 ∨ 16 ≤ d)
      (away : d+8 ≤ 24+40*i ∨ 32+40*i ≤ d) :
      t.mem.readSize .q (plus p.ctx d) = s.mem.readSize .q (plus p.ctx d) := by
    have fd : d+8 ≤ p.context.size := by change d+8 ≤ p.extent; omega
    have inCtx := inside_offset g.context fd (by decide)
    apply MemoryFrame.read64 f
    intro k hk hit
    have elem := offset_in g.context inCtx hk
    have x := offset_nat g.context (d := d+k) (w := 1)
      (by change d+k+1 ≤ p.extent;omega) (by decide)
    have xp : (plus p.ctx d + BitVec.ofNat 64 k).toNat = p.ctx.toNat+d+k := by
      rw [plus,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]; exact x
    rcases hit with stk | count | ⟨hi,report⟩
    · exact g.apart _ elem stk
    · have cp : (p.ctx+8).toNat = p.ctx.toNat+8 :=
        offset_nat g.context (d := 8) (w := 8) (by change 8+8 ≤ p.extent;omega) (by decide)
      simp only [Region.Contains,cp,xp] at count
      omega
    · have rp : (p.slot i+8).toNat = p.ctx.toNat+(24+40*i) := by
        rw [show p.slot i+8 = plus p.ctx (24+40*i) by
          unfold Key.slot plus
          rw [BitVec.add_assoc,show (8 : Word) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add,show 16+40*i+8 = 24+40*i by omega]]
        exact offset_nat g.context (d := 24+40*i) (w := 8)
          (by change 24+40*i+8 ≤ p.extent;omega) (by decide)
      simp only [Region.Contains,Key.report,rp,xp] at report
      split at report <;> omega
  refine ⟨congrArg some (keep 0 (by omega) (by omega) (by omega)),?_,?_⟩
  · intro j hj
    exact congrArg some (keep (16+40*j) (by omega) (by omega) (by omega))
  · intro j hj
    exact congrArg some (keep (24+40*j) (by omega) (by omega) (by omega))

open Quic.DerIntGet.X86_64 (storeOther)
open Quic.DerIntGet (address)

private theorem joinByte (n : Nat) (small : n < 8) (v : BitVec 64) :
    (((v >>> (8 : Nat)) <<< (64 - 8*n)) >>> (64 - 8*n)) <<< (8 : Nat) |||
      (v.setWidth 8).setWidth 64 = (v <<< (64 - 8*(n+1))) >>> (64 - 8*(n+1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi]
  by_cases low : i < 8
  · simp [low, show 64 - 8*(n+1) + i < 64 by omega]
  · have cut : 64 - 8*n + (i - 8) = 64 - 8*(n+1) + i := by omega
    have left : ¬ 64 - 8*n + (i-8) < 64 - 8*n := by omega
    have right : ¬ 64 - 8*(n+1) + i < 64 - 8*(n+1) := by omega
    have idx : 8 + (64 - 8*n + (i-8) - (64 - 8*n)) = i := by omega
    rw [cut] at left idx
    simp only [low, left, right, idx, Nat.add_sub_cancel_left, cut, decide_false, decide_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem writeReadShift (n : Nat) (m : Mem) (a : Val) (v : BitVec 64)
    (count : n ≤ 8) :
    (m.writeN a v n).readN a n = (v <<< (64 - 8*n)) >>> (64 - 8*n) := by
  induction n generalizing m a v with
  | zero =>
    simp only [Mem.readN, Nat.mul_zero, Nat.sub_zero]
    simp
  | succ n ih =>
    have apart (i : Nat) (hi : i < n) : a ≠ address (a + 1) i := by
      intro same
      unfold address at same
      have zero : 1#64 + BitVec.ofNat 64 i = 0 := by bv_omega
      have nat := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at nat
      rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 1+i < 18446744073709551616 by omega)] at nat
      change 1 + i = 0 at nat
      omega
    have byte : ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a = v.setWidth 8 := by
      rw [storeOther _ _ _ _ _ apart]
      simp [Mem.read, Mem.write]
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).readN (a+1) n <<< (8 : Nat) |||
      (((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a).setWidth 64 = _
    rw [ih _ _ _ (by omega), byte]
    exact joinByte n (by omega) v

theorem halfFrame {allowed : Address → Prop} (m : Mem) (a v : Word)
    (room : ∀ i < 4, allowed (a + BitVec.ofNat 64 i)) :
    MemoryFrame allowed m (m.writeSize .d a v) :=
  fun q no => Quic.HeapAlloc.X86_64.writeN_other m a q v 4
    (fun i lt eq => no (eq ▸ room i lt))

def half (m : Mem) (a : Word) := (m.readN a 4).setWidth 32

theorem halfWrite (m : Mem) (a v : Word) :
    half (m.writeSize .d a v) a = v.setWidth 32 := by
  unfold half
  change ((m.writeN a v 4).readN a 4).setWidth 32 = _
  rw [writeReadShift _ _ _ _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

theorem halves (m : Mem) (a : Word) :
    (m.readSize .q a).setWidth 32 = half m a ∧
    (m.readSize .q a >>> 32).setWidth 32 = half m (a+4) := by
  have addr : a+1+1+1+1 = a+4 := by bv_omega
  simp only [half,Mem.readSize,Size.bytes,Mem.readN,addr]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp (disch := omega) only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_or,decide_eq_true,
      Bool.true_and]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem linuxReport (p : Key) (t : Cpu) (i : Nat) (v : Word)
    (ok : Allowed .linux v)
    (out : t.mem.readSize .q (plus p.ctx (24+40*i)) = v) :
    (model .linux).Report p i ⟨v,0⟩ t :=
  ⟨⟨ok,by intro h; cases h⟩,v,congrArg some out,fun _ => rfl⟩

theorem macosReport (p : Key) (t : Cpu) (i : Nat) (v : Word)
    (ok : Allowed .macos v)
    (out : half t.mem (plus p.ctx (24+40*i)) = v.setWidth 32) :
    (model .macos).Report p i ⟨v,0⟩ t := by
  refine ⟨⟨ok,by intro h; cases h⟩,t.mem.readSize .q (plus p.ctx (24+40*i)),rfl,?_⟩
  intro fd
  simp only [record,profile,platform,(halves t.mem (plus p.ctx (24+40*i))).1,out]
  rfl

theorem windowsReport (p : Key) (t : Cpu) (i : Nat) (v w : Word)
    (ok : Allowed .windows v) (ok' : Allowed .windows w)
    (out : half t.mem (plus p.ctx (24+40*i)) = v.setWidth 32)
    (cleanup : half t.mem (plus p.ctx (24+40*i)+4) = w.setWidth 32) :
    (model .windows).Report p i ⟨v,w⟩ t := by
  refine ⟨⟨ok,fun _ => ok'⟩,t.mem.readSize .q (plus p.ctx (24+40*i)),rfl,?_⟩
  intro fd
  simp only [record,profile,platform,(halves t.mem (plus p.ctx (24+40*i))).2,
    (halves t.mem (plus p.ctx (24+40*i))).1,out,cleanup]
  rfl

end Quic.ShellClose.X86_64
