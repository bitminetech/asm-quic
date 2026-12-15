import Proofs.QuicV2X86_64Staging
import Proofs.QuicV2X86_64Return

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.TPInt.X86_64 (read_write_word)
variable {os : OS} {a : Call os} {s t : Cpu} {x : Nat}

structure Ready (a : Call os) (x : Nat) (s : Cpu) : Prop where
  pc : s.rip = a.key.base+66
  stack : s.regs.rsp = fp a.key+8
  stable : ambient s = ambient a.s
  run : s.ms = none
  work : Work a s.mem
  rbx : s.regs.rbx = a.key.wire
  r12 : s.regs.r12 = a.key.out
  r13 : s.regs.r13 = BitVec.ofNat 64 x
  src : s.regs.rdi = cursor a.key
  last : s.regs.rsi = a.key.wire + a.key.extent
  more : a.key.first < a.key.extent.toNat
  ref : Quic.Vget.reference a.bytes = .ok (a.key.first,x,a.bytes.drop a.key.first)

theorem Call.clipBound (a : Call os) : clipped a.key ≤ 8 := Nat.min_le_left ..
theorem Call.size (a : Call os) : (count a.key).toNat = clipped a.key := by
  have := a.clipBound
  rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Call.endNat (a : Call os) :
    (a.key.wire + a.key.extent).toNat = a.key.wire.toNat + a.key.extent.toNat := by
  rw [BitVec.toNat_add];exact Nat.mod_eq_of_lt a.owned.extent

theorem Call.cursorNat (a : Call os) (h : a.key.first ≤ a.key.extent.toNat) :
    (cursor a.key).toNat = a.key.wire.toNat + a.key.first := by
  have bound : a.key.wire.toNat + a.key.extent.toNat < 2^64 := a.owned.extent
  rw [cursor,relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a.key.first < 2^64),Nat.mod_eq_of_lt (by omega)]

theorem Ready.countEq (e : Ready a x s) :
    count a.key = if 8 < (s.regs.rsi-s.regs.rdi).toNat then 8 else s.regs.rsi-s.regs.rdi := by
  have h := e.more
  have bound : a.key.wire.toNat + a.key.extent.toNat < 2^64 := a.owned.extent
  have eq : (s.regs.rsi-s.regs.rdi).toNat = a.key.extent.toNat-a.key.first := by
    rw [e.last,e.src,BitVec.toNat_sub,a.endNat,a.cursorNat (Nat.le_of_lt h)]
    omega
  split <;> apply BitVec.eq_of_toNat_eq <;> rw [a.size,clipped]
  · change _ = 8; omega
  · omega

structure Copy (a : Call os) (x j : Nat) (s : Cpu) : Prop where
  pc : s.rip = if j < clipped a.key then a.key.base+102 else a.key.base+119
  stack : s.regs.rsp = fp a.key+8
  stable : ambient s = ambient a.s
  run : s.ms = none
  work : Work a s.mem
  rbx : s.regs.rbx = a.key.wire
  r12 : s.regs.r12 = a.key.out
  r13 : s.regs.r13 = BitVec.ofNat 64 x
  src : s.regs.rdi = cursor a.key
  idx : s.regs.r9 = BitVec.ofNat 64 j
  len : s.regs.r8 = count a.key
  saved : s.mem.readSize .q (fp a.key+72) = cursor a.key
  size : s.mem.readSize .q (fp a.key+48) = count a.key
  placed : ∀ i < j, s.mem.read (relativeAddress (fp a.key+40) i) =
    a.s.mem.read (relativeAddress a.key.wire (a.key.first+i))

theorem setup (e : Ready a x s) :
    ∃ t, Route a.key.base s (events (setupRows a.key)) [] t ∧ Copy a x 0 t := by
  obtain ⟨path,_,live,same⟩ := segment (setupWalk _ _ e.pc e.stack e.countEq)
    (setupSafe a.grants) e.work.body e.run a.code
  have pos : 0 < clipped a.key := by have := e.more;unfold clipped;omega
  let t := setupCpu a.key s
  have w := ((e.work.put 72 (by decide) s.regs.rdi).put 80 (by decide) s.regs.rsi).put
    48 (by decide) (count a.key)
  refine ⟨t,path,by rw [if_pos pos];rfl,e.stack,same.trans e.stable,live,w,e.rbx,e.r12,e.r13,e.src,
    rfl,rfl,?_,read_write_word ..,by intro i hi;omega⟩
  exact (readOther _ _ 72 48 _ (by decide) (by decide)).trans
    ((readOther _ _ 72 80 _ (by decide) (by decide)).trans ((read_write_word ..).trans e.src))

def destination (a : Call os) (i : Nat) := relativeAddress (fp a.key+40) i

theorem keepWord (a : Call os) (m : Mem) (j off : Nat) (byte : BitVec 8)
    (small : j < 8) (bounds : 48 ≤ off ∧ off ≤ 144) :
    (m.write (destination a j) byte).readSize .q (relativeAddress (fp a.key) off) =
      m.readSize .q (relativeAddress (fp a.key) off) := by
  apply Mem.readN_congr
  intro i hi
  apply Mem.read_write_ne
  exact disjoint (fp a.key) off 40 8 8 (by omega) (by decide) (by omega) i hi j small

theorem iteration {j} (e : Copy a x j s) (h : j < clipped a.key) :
    ∃ t, Route a.key.base s (events (copyRows a.key j)) [] t ∧ Copy a x (j+1) t := by
  have small : j < 8 := Nat.lt_of_lt_of_le h a.clipBound
  obtain ⟨path,_,live,same⟩ := segment (loopWalk _ s j (e.pc.trans (if_pos h)) e.stack e.src e.idx)
    (copySafe a.grants _ small) e.work.body e.run a.code
  let t := loopCpu a.key s
  let byte := a.s.mem.read (relativeAddress a.key.wire (a.key.first+j))
  have source : s.mem.read (s.regs.rdi+s.regs.r9) = byte := by
    have cell : a.key.first+j < a.key.extent.toNat := by unfold clipped at h;omega
    rw [e.src,e.idx]
    change s.mem.read (relativeAddress (relativeAddress _ _) _) = _
    rw [shift]
    exact e.work.outside _ (fun i hi => a.grants.wireFrame _ cell i (by omega))
  have mem : t.mem = s.mem.write (destination a j) byte := by
    unfold t
    rw [loopMem,source,e.stack,e.idx]
    have eq : fp a.key+8+BitVec.ofNat 64 j+32 = destination a j := by
      unfold destination relativeAddress;bv_omega
    rw [eq]
  have idx : s.regs.r9 + 1 = BitVec.ofNat 64 (j+1) := by rw [e.idx,BitVec.ofNat_add];rfl
  refine ⟨t,path,?_,e.stack,same.trans e.stable,live,?_,e.rbx,e.r12,e.r13,e.src,idx,e.len,?_,?_,?_⟩
  · change (if (s.regs.r9+1).toNat < s.regs.r8.toNat then _ else _) = _
    rw [idx,e.len,a.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [mem]
    intro p far
    apply Eq.trans _ (e.work p far)
    apply Mem.read_write_ne
    change p ≠ relativeAddress (relativeAddress (fp a.key) 40) j
    rw [shift]
    exact far _ (by omega)
  · rw [mem];exact (keepWord a _ j 72 byte small (by decide)).trans e.saved
  · rw [mem];exact (keepWord a _ j 48 byte small (by decide)).trans e.size
  · intro i hi
    rw [mem]
    by_cases eq : i = j
    · subst i
      exact Mem.read_write_same ..
    · apply Eq.trans _ (e.placed i (by omega))
      apply Mem.read_write_ne
      have sep : i+1 ≤ j := by omega
      have no := disjoint (fp a.key+40) i j 1 1 (by omega) (by omega) (by omega) 0 (by decide) 0 (by decide)
      simpa [relativeAddress,destination] using no

theorem copyRun {j} (n : Nat) (e : Copy a x j s) (len : j+n = clipped a.key) :
    ∃ t, Route a.key.base s (copyEvents a.key j n) [] t ∧ Copy a x (clipped a.key) t := by
  induction n generalizing j s with
  | zero => exact ⟨s,.done s,by rw [← len];exact e⟩
  | succ n ih =>
    obtain ⟨u,head,c⟩ := iteration e (by omega)
    obtain ⟨t,tail,c'⟩ := ih c (by omega)
    exact ⟨t,head.append tail,c'⟩

end Quic.V2.X86_64
