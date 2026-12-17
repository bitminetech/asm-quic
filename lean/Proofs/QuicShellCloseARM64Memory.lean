import Proofs.QuicShellCloseARM64Service
import Proofs.QuicShellCloseLoop
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamCreditARM64Memory

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Arm64

variable {os : OS} {p : Key} {s t : State}
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

theorem replyFrame {v} (r : Reply os p s v t) :
    MemoryFrame (p.stack (profile os)).Contains s.mem t.mem :=
  ⟨outside r,fun x => congrFun r.perm x,r.readable⟩

def scope (os : OS) (p : Key) (i : Nat) (x : Address) :=
  (p.stack (profile os)).Contains x ∨ (Region.mk (p.ctx+8) 8).Contains x ∨
    (i < 4 ∧ (p.report (profile os) i).Contains x)

theorem wordsKeep (g : Geometry (profile os) p) {i : Nat} (bound : i ≤ 4)
    (f : MemoryFrame (scope os p i) s.mem t.mem) : (model os).Keeps p i s t := by
  have h := g.extent
  have keep (d : Nat) (fits : d+8 ≤ 176)
      (cnt : d+8 ≤ 8 ∨ 16 ≤ d)
      (away : d+8 ≤ 24+40*i ∨ 32+40*i ≤ d) :
      t.mem.read64 (plus p.ctx d) = s.mem.read64 (plus p.ctx d) := by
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

private theorem read8_write8_same (m : Memory) (p : Word) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

private theorem read8_write32_other (m : Memory) (p q : Word) (v : BitVec 32)
    (outside : ∀ k : Nat, k < 4 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write32 p v).read8 q = m.read8 q := by
  unfold Memory.write32
  rw [read8_write8_other _ _ _ _ (outside 3 (by decide)), read8_write8_other _ _ _ _ (outside 2 (by decide)), read8_write8_other _ _ _ _ (outside 1 (by decide)), read8_write8_other _ _ _ _ (outside 0 (by decide))]

private theorem read8_write32_same (m : Memory) (p : Word) (v : BitVec 32) (k : Nat) (lt : k < 4) :
    (m.write32 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Word) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with h | h | h | h <;> subst k <;>
    simp [Memory.write32, read8_write8_same, read8_write8_other, different]

theorem halfFrame {allowed : Address → Prop} (m : Memory) (a : Word) (v : BitVec 32)
    (room : ∀ i < 4, allowed (a + BitVec.ofNat 64 i)) :
    MemoryFrame allowed m (m.write32 a v) :=
  ⟨fun _ no => read8_write32_other _ _ _ _ (fun i h eq => no (eq ▸ room i h)),
    fun _ => Quic.StreamAdvance.ARM64.perm_write32 _ _ _ _,
    fun _ _ hr => Quic.HeapAlloc.ARM64.readable_write32 _ _ _ _ _ hr⟩

def half (m : Memory) (a : Word) := m.read32 a

theorem halfWrite (m : Memory) (a : Word) (v : BitVec 32) :
    half (m.write32 a v) a = v := by
  unfold half Memory.read32
  erw [read8_write32_same _ _ _ 3 (by decide),read8_write32_same _ _ _ 2 (by decide),
    read8_write32_same _ _ _ 1 (by decide),read8_write32_same _ _ _ 0 (by decide)]
  simp
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem halves (m : Memory) (a : Word) :
    (m.read64 a).setWidth 32 = half m a ∧
    (m.read64 a >>> 32).setWidth 32 = half m (a+4) := by
  simp only [half,Memory.read64,Memory.read32,BitVec.add_assoc]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,
      hi,decide_true,Bool.true_and]
    repeat' split
    all_goals first | omega | rfl | (congr 1 <;> omega)

theorem linuxReport (p : Key) (t : State) (i : Nat) (v : Word)
    (ok : Allowed .linux v)
    (out : t.mem.read64 (plus p.ctx (24+40*i)) = v) :
    (model .linux).Report p i ⟨v,0⟩ t :=
  ⟨⟨ok,by intro h; cases h⟩,v,congrArg some out,fun _ => rfl⟩

theorem macosReport (p : Key) (t : State) (i : Nat) (v : Word)
    (ok : Allowed .macos v)
    (out : half t.mem (plus p.ctx (24+40*i)) = v.setWidth 32) :
    (model .macos).Report p i ⟨v,0⟩ t := by
  refine ⟨⟨ok,by intro h; cases h⟩,t.mem.read64 (plus p.ctx (24+40*i)),rfl,?_⟩
  intro fd
  simp only [record,profile,platform,(halves t.mem (plus p.ctx (24+40*i))).1,out]
  rfl

theorem windowsReport (p : Key) (t : State) (i : Nat) (v w : Word)
    (ok : Allowed .windows v) (ok' : Allowed .windows w)
    (out : half t.mem (plus p.ctx (24+40*i)) = v.setWidth 32)
    (cleanup : half t.mem (plus p.ctx (24+40*i)+4) = w.setWidth 32) :
    (model .windows).Report p i ⟨v,w⟩ t := by
  refine ⟨⟨ok,fun _ => ok'⟩,t.mem.read64 (plus p.ctx (24+40*i)),rfl,?_⟩
  intro fd
  simp only [record,profile,platform,(halves t.mem (plus p.ctx (24+40*i))).2,
    (halves t.mem (plus p.ctx (24+40*i))).1,out,cleanup]
  rfl

end Quic.ShellClose.ARM64
