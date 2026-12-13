import Proofs.QuicRecvPNRISCV64InsertEntry

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 450000

theorem InsertGuard.branch {l : Load .linuxRV} {g : Guest} {off dst width i : Nat} {s : RAMMachine}
    (head : InsertGuard l g off i s) {taken : Prop} [Decidable taken] :
    InsertGuard l g (if taken then dst else off + width) i
      (afterBranch s (addr (Linked.insertEntry l) off) (addr (Linked.insertEntry l) dst) width taken) :=
  ⟨head.frame.branch (dst := dst) (width := width), afterBranchKnown _ (by decide) (by decide) head.space,
    afterBranchKnown _ (by decide) (by decide) head.count, afterBranchKnown _ (by decide) (by decide) head.cap,
    afterBranchKnown _ (by decide) (by decide) head.index, afterBranchKnown _ (by decide) (by decide) head.packet,
    afterBranchWord.trans head.word⟩

def insertRouteEvents (l : Load .linuxRV) (i : Nat) : List Access :=
  [event (addr (Linked.insertEntry l) 14) 4] ++
    if i = 12 then leafReturnEvents l .insert 80 else []

theorem insertRoute {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertGuard l g 14 i s) (bound : i ≤ 12) :
    ∃ t, Fragment l g s (insertRouteEvents l i) [] t ∧ bytesAt g t = bytesAt g s ∧
      if i = 12 then PublishHead l g 166 t else InsertGuard l g 18 i t := by
  let base := Linked.insertEntry l
  let idx := BitVec.ofNat 64 i
  let a := afterBranch s (addr base 14) (addr base 80) 4 (idx = 12)
  have shift := branchAt (width := 4) loaded head.frame.site .eq x11.number x14.number 66 idx 12
    (x11.stageRead head.index (by decide)) (x14.stageRead head.cap (by decide))
    (addr base 80) (immediateBranch base 14 80 66 (by decide)) (siteAligned loaded .insert 80 (by decide)) (by decide) rfl
  have bits : idx.toNat = i := by simp [idx, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have eq12 : idx = 12 ↔ i = 12 := by
    rw [BitVec.toNat_eq, bits]
    rfl
  have ha : InsertGuard l g (if idx = 12 then 80 else 18) i a := head.branch (width := 4) (dst := 80)
  have bytes : bytesAt g a = bytesAt g s := afterBranchBytes g s (addr base 14) (addr base 80) 4 (idx = 12)
  by_cases equals : i = 12
  · have h : InsertGuard l g 80 i a := by simpa only [if_pos (eq12.mpr equals)] using ha
    obtain ⟨t, finish, returned, _, after⟩ := leafReturn loaded h.frame (siteAligned loaded .receiver 166 (by decide))
      (by decide) (by decide) rfl rfl
    refine ⟨t, ?_, after.trans bytes, ?_⟩
    · simp only [insertRouteEvents, if_pos equals]
      exact shift.append finish
    · simpa only [if_pos equals] using returned
  · refine ⟨a, ?_, bytes, ?_⟩
    · simpa only [insertRouteEvents, if_neg equals, List.append_nil] using shift
    · rw [if_neg equals]
      simpa only [if_neg (fun h => equals (eq12.mp h))] using ha

def insertCursor (g : Guest) : Nat := min (machineCount g).toNat 11

structure InsertSeed (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  frame : LeafFrame l g .insert 24 166 s
  space : x10.has s g.layout.space.base
  cursor : x13.has s (BitVec.ofNat 64 (insertCursor g))
  index : x11.has s (BitVec.ofNat 64 i)
  packet : x12.has s (frameSlot g 120)
  word : liveWord g s (frameSlot g 120) = machinePacket g

def insertCapacityEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  let base := Linked.insertEntry l
  [event (addr base 18) 4] ++ if (machineCount g).toNat < 12 then [] else [event (addr base 22) 2]

theorem insertCapacity {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertGuard l g 18 i s) (legal : (machineCount g).toNat ≤ 12) :
    ∃ t, Fragment l g s (insertCapacityEvents l g) [] t ∧ InsertSeed l g i t ∧ bytesAt g t = bytesAt g s := by
  let base := Linked.insertEntry l
  let a := afterBranch s (addr base 18) (addr base 24) 4 ((machineCount g).toNat < 12)
  have test := branchAt (width := 4) loaded head.frame.site .lt x13.number x14.number 6 (machineCount g) 12
    (x13.stageRead head.count (by decide)) (x14.stageRead head.cap (by decide))
    (addr base 24) (immediateBranch base 18 24 6 (by decide)) (siteAligned loaded .insert 24 (by decide)) (by decide) rfl
  have ha : InsertGuard l g (if (machineCount g).toNat < 12 then 24 else 22) i a :=
    head.branch (width := 4) (dst := 24)
  have bytes := afterBranchBytes g s (addr base 18) (addr base 24) 4 ((machineCount g).toNat < 12)
  by_cases small : (machineCount g).toNat < 12
  · have h : InsertGuard l g 24 i a := by simpa only [if_pos small] using ha
    have cursor : BitVec.ofNat 64 (insertCursor g) = machineCount g := by
      rw [insertCursor, Nat.min_eq_left (by omega)]
      exact BitVec.eq_of_toNat_eq (by simp)
    exact ⟨a, by simpa only [insertCapacityEvents, if_pos small, List.append_nil] using test,
      ⟨h.frame,h.space,cursor.symm ▸ h.count,h.index,h.packet,h.word⟩,bytes⟩
  · have h : InsertGuard l g 22 i a := by simpa only [if_neg small] using ha
    let t := afterRegister x13 a (addr base 22) 2 11
    have decrement := addiAt (width := 2) loaded h.frame.site x13 x13 (-1) _ h.count
      (by decide) (by decide) (by decide) rfl
    have cap : machineCount g = 12 := BitVec.eq_of_toNat_eq (by change (machineCount g).toNat = 12; omega)
    rw [cap] at decrement
    have cursor : insertCursor g = 11 := by unfold insertCursor; omega
    refine ⟨t, ?_, ⟨h.frame.regular (width := 2) x13 11 (by simp [x13, ScratchRegister]) (by decide) (by decide) (by decide),
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) h.space, ?_,
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) h.index,
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) h.packet,h.word⟩, bytes⟩
    · simp only [insertCapacityEvents, if_neg small]
      exact test.append decrement
    · rw [cursor]
      exact afterRegisterKnown _ _ _ _ _ (by decide)

end Quic.RecvPN.RISCV64
