import Proofs.QuicRecvPNRISCV64LeafFrame

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 500000

structure RemoveLoop (l : Load .linuxRV) (g : Guest) (off i : Nat) (s : RAMMachine) : Prop where
  frame : LeafFrame l g .remove off 126 s
  space : x10.has s g.layout.space.base
  count : x12.has s (machineCount g)
  index : x11.has s (BitVec.ofNat 64 i)
  first : x13.has s (addr g.layout.space.base 80)

def removeEntryEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  let base := Linked.removeEntry l
  [event (addr base 0) 2 (some (addr g.layout.space.base countOffset,8)),
   event (addr base 2) 2 (some (frameSlot g 112,8)),event (addr base 4) 2,event (addr base 6) 4,
   event (addr base 10) 4,event (addr base 14) 4]

theorem countGrant {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    MayRead g (addr g.layout.space.base countOffset) :=
  spaceRead loaded 72 (by decide) (by decide)

theorem zeroImmediate (ptr : Address) :
    ptr + sign_extend (m := 64) (0 : BitVec 12) = ptr := by
  change ptr + 0#64 = _
  exact BitVec.add_zero _

theorem removeEntry {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : RemoveEntry l g i s)
    (legal : (machineCount g).toNat ≤ 12) (active : i < (machineCount g).toNat) :
    ∃ t, Fragment l g s (removeEntryEvents l g) [] t ∧ RemoveLoop l g 18 i t ∧ bytesAt g t = bytesAt g s := by
  let base := Linked.removeEntry l
  let idx := BitVec.ofNat 64 i
  let a := afterRegister x12 s (addr base 0) 2 (machineCount g)
  let b := afterRegister x11 a (addr base 2) 2 idx
  let c := afterRegister x13 b (addr base 4) 2 12
  let d := afterBranch c (addr base 6) (addr base 60) 4 (12 < (machineCount g).toNat)
  let e := afterBranch d (addr base 10) (addr base 60) 4 ((machineCount g).toNat ≤ i)
  let t := afterRegister x13 e (addr base 14) 4 (addr g.layout.space.base 80)
  have initial : LeafFrame l g .remove 0 126 s := ⟨head.site,head.stack,head.seen,head.link,head.saved⟩
  have step0 := loadAt (width := 2) loaded head.site x10 x12 72 _ head.space
    (by decide) (by decide) (by decide) rfl (countGrant loaded)
  have cntAddr : g.layout.space.base + sign_extend (m := 64) (72 : BitVec 12) =
      addr g.layout.space.base countOffset := rfl
  rw [cntAddr, head.countWord] at step0
  have ha : LeafFrame l g .remove 2 126 a := initial.regular (width := 2) x12 _
    (by simp [x12, ScratchRegister]) (by decide) (by decide) (by decide)
  have aIndex : x11.has a (frameSlot g 112) :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.index
  have zero := zeroImmediate (frameSlot g 112)
  have step1 := loadAt (width := 2) loaded ha.site x11 x11 0 _ aIndex
    (by decide) (by decide) (by decide) rfl (by rw [zero]; exact frameRead loaded 112 (by decide) (by decide))
  rw [zero, show liveWord g a (frameSlot g 112) = liveWord g s (frameSlot g 112) from rfl, head.indexWord] at step1
  have hb : LeafFrame l g .remove 4 126 b := ha.regular (width := 2) x11 _
    (by simp [x11, ScratchRegister]) (by decide) (by decide) (by decide)
  have step2 := liAt (width := 2) loaded hb.site x13 12 (by decide) (by decide) rfl
  have hc : LeafFrame l g .remove 6 126 c := hb.regular (width := 2) x13 12
    (by simp [x13, ScratchRegister]) (by decide) (by decide) (by decide)
  have cCap : x13.has c 12 := afterRegisterKnown _ _ _ _ _ (by decide)
  have cCount : x12.has c (machineCount g) :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (afterRegisterOther x11 x12 a _ 2 idx _ (by decide) (by decide) (by decide)
        (afterRegisterKnown _ _ _ _ _ (by decide)))
  have cIndex : x11.has c idx := afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (afterRegisterKnown _ _ _ _ _ (by decide))
  have cSpace : x10.has c g.layout.space.base :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (afterRegisterOther x11 x10 a _ 2 idx _ (by decide) (by decide) (by decide)
        (afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.space))
  have step3 := branchAt (width := 4) loaded hc.site .lt x13.number x12.number 54 12 (machineCount g)
    (x13.stageRead cCap (by decide)) (x12.stageRead cCount (by decide))
    (addr base 60) (immediateBranch base 6 60 54 (by decide)) (siteAligned loaded .remove 60 (by decide)) (by decide) rfl
  have hd : LeafFrame l g .remove 10 126 d := by
    have out : LeafFrame l g .remove (if 12 < (machineCount g).toNat then 60 else 10) 126 d :=
      hc.branch (width := 4) (dst := 60)
    simpa only [if_neg (by omega : ¬ 12 < (machineCount g).toNat)] using out
  have dIndex : x11.has d idx := afterBranchKnown _ (by decide) (by decide) cIndex
  have dCount : x12.has d (machineCount g) := afterBranchKnown _ (by decide) (by decide) cCount
  have dSpace : x10.has d g.layout.space.base := afterBranchKnown _ (by decide) (by decide) cSpace
  have step4 := branchAt (width := 4) loaded hd.site .ge x11.number x12.number 50 idx (machineCount g)
    (x11.stageRead dIndex (by decide)) (x12.stageRead dCount (by decide))
    (addr base 60) (immediateBranch base 10 60 50 (by decide)) (siteAligned loaded .remove 60 (by decide)) (by decide) rfl
  have idxNat : idx.toNat = i := by simp [idx, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  simp only [Branch.compare, idxNat] at step4
  have he : LeafFrame l g .remove 14 126 e := by
    have out : LeafFrame l g .remove (if (machineCount g).toNat ≤ i then 60 else 14) 126 e :=
      hd.branch (width := 4) (dst := 60)
    simpa only [if_neg (by omega : ¬ (machineCount g).toNat ≤ i)] using out
  have eSpace : x10.has e g.layout.space.base := afterBranchKnown _ (by decide) (by decide) dSpace
  have eCount : x12.has e (machineCount g) := afterBranchKnown _ (by decide) (by decide) dCount
  have eIndex : x11.has e idx := afterBranchKnown _ (by decide) (by decide) dIndex
  have step5 := addiAt (width := 4) loaded he.site x10 x13 80 _ eSpace (by decide) (by decide) (by decide) rfl
  refine ⟨t, (((((step0.append step1).append step2).append step3).append step4).append step5), ⟨
    he.regular (width := 4) x13 _ (by simp [x13, ScratchRegister]) (by decide) (by decide) (by decide),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) eSpace,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) eCount,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) eIndex,
    afterRegisterKnown _ _ _ _ _ (by decide)⟩, ?_⟩
  exact (afterBranchBytes g d (addr base 10) (addr base 60) 4 ((machineCount g).toNat ≤ i)).trans
    (afterBranchBytes g c (addr base 6) (addr base 60) 4 (12 < (machineCount g).toNat))

end Quic.RecvPN.RISCV64
