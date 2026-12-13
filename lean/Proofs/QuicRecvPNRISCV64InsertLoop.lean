import Proofs.QuicRecvPNRISCV64InsertRoute
import Proofs.QuicRecvPNRISCV64LeafSlot

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 450000

structure InsertLoop (l : Load .linuxRV) (g : Guest) (off i k : Nat) (s : RAMMachine) : Prop where
  frame : LeafFrame l g .insert off 166 s
  space : x10.has s g.layout.space.base
  index : x11.has s (BitVec.ofNat 64 i)
  packet : x12.has s (machinePacket g)
  count : x13.has s (BitVec.ofNat 64 (insertCursor g))
  first : x14.has s (addr g.layout.space.base 80)
  cursor : x15.has s (BitVec.ofNat 64 k)

def insertSeedEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  let base := Linked.insertEntry l
  [event (addr base 24) 2 (some (frameSlot g 120,8)),
    event (addr base 26) 4,event (addr base 30) 2]

theorem insertSeed {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertSeed l g i s) :
    ∃ t, Fragment l g s (insertSeedEvents l g) [] t ∧
      InsertLoop l g 32 i (insertCursor g) t ∧ bytesAt g t = bytesAt g s := by
  let base := Linked.insertEntry l
  let a := afterRegister x12 s (addr base 24) 2 (machinePacket g)
  let b := afterRegister x14 a (addr base 26) 4 (addr g.layout.space.base 80)
  let t := afterRegister x15 b (addr base 30) 2 (BitVec.ofNat 64 (insertCursor g))
  have zero := zeroImmediate (frameSlot g 120)
  have load := loadAt (width := 2) loaded head.frame.site x12 x12 0 _ head.packet (by decide) (by decide) (by decide) rfl
    (by rw [zero]; exact frameRead loaded 120 (by decide) (by decide))
  rw [zero, head.word] at load
  have ha : LeafFrame l g .insert 26 166 a := head.frame.regular (width := 2) x12 (machinePacket g)
    (by simp [x12, ScratchRegister]) (by decide) (by decide) (by decide)
  have aSpace : x10.has a g.layout.space.base :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.space
  have add := addiAt (width := 4) loaded ha.site x10 x14 80 _ aSpace (by decide) (by decide) (by decide) rfl
  have hb : LeafFrame l g .insert 30 166 b := ha.regular (width := 4) x14 (addr g.layout.space.base 80)
    (by simp [x14, ScratchRegister]) (by decide) (by decide) (by decide)
  have bKnown (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC)
      (n12 : r.reg ≠ x12.reg) (n14 : r.reg ≠ x14.reg) (h : r.has s v) : r.has b v :=
    afterRegisterOther _ _ _ _ _ _ _ npc nn n14 (afterRegisterOther _ _ _ _ _ _ _ npc nn n12 h)
  have bCount : x13.has b (BitVec.ofNat 64 (insertCursor g)) :=
    bKnown _ _ (by decide) (by decide) (by decide) (by decide) head.cursor
  have move := moveAt (width := 2) loaded hb.site x13 x15 _ bCount (by decide) (by decide) (by decide) rfl
  have bPacket : x12.has b (machinePacket g) :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (afterRegisterKnown _ _ _ _ _ (by decide))
  have bFirst : x14.has b (addr g.layout.space.base 80) := afterRegisterKnown _ _ _ _ _ (by decide)
  refine ⟨t, (load.append add).append move, ⟨
    hb.regular (width := 2) x15 _ (by simp [x15, ScratchRegister]) (by decide) (by decide) (by decide),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (bKnown _ _ (by decide) (by decide) (by decide) (by decide) head.space),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (bKnown _ _ (by decide) (by decide) (by decide) (by decide) head.index),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) bPacket,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) bCount,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) bFirst,
    afterRegisterKnown _ _ _ _ _ (by decide)⟩, rfl⟩

theorem insertGuard {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i k : Nat} {s : RAMMachine} (head : InsertLoop l g 32 i k s) (bound : k < 12)
    (ordered : i ≤ k) :
    ∃ t, Fragment l g s [event (addr (Linked.insertEntry l) 32) 4] [] t ∧
      InsertLoop l g (if k ≤ i then 62 else 36) i k t ∧ bytesAt g t = bytesAt g s := by
  let base := Linked.insertEntry l
  let idx := BitVec.ofNat 64 i
  let cursor := BitVec.ofNat 64 k
  let t := afterBranch s (addr base 32) (addr base 62) 4 (k ≤ i)
  have test := branchAt (width := 4) loaded head.frame.site .ge x11.number x15.number 30 idx cursor
    (x11.stageRead head.index (by decide)) (x15.stageRead head.cursor (by decide))
    (addr base 62) (immediateBranch base 32 62 30 (by decide)) (siteAligned loaded .insert 62 (by decide)) (by decide) rfl
  have iNat : idx.toNat = i := by simp [idx, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have kNat : cursor.toNat = k := by simp [cursor, Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  simp only [Branch.compare, iNat, kNat] at test
  exact ⟨t, test, ⟨head.frame.branch (dst := 62) (width := 4),
    afterBranchKnown _ (by decide) (by decide) head.space,
    afterBranchKnown _ (by decide) (by decide) head.index,
    afterBranchKnown _ (by decide) (by decide) head.packet,
    afterBranchKnown _ (by decide) (by decide) head.count,
    afterBranchKnown _ (by decide) (by decide) head.first,
    afterBranchKnown _ (by decide) (by decide) head.cursor⟩,
    afterBranchBytes g s (addr base 32) (addr base 62) 4 (k ≤ i)⟩

end Quic.RecvPN.RISCV64
