import Proofs.QuicRecvPNRISCV64LeafExit

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 740000

structure InsertGuard (l : Load .linuxRV) (g : Guest) (off i : Nat) (s : RAMMachine) : Prop where
  frame : LeafFrame l g .insert off 166 s
  space : x10.has s g.layout.space.base
  count : x13.has s (machineCount g)
  cap : x14.has s 12
  index : x11.has s (BitVec.ofNat 64 i)
  packet : x12.has s (frameSlot g 120)
  word : liveWord g s (frameSlot g 120) = machinePacket g

def insertEntryEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  let base := Linked.insertEntry l
  [event (addr base 0) 2 (some (addr g.layout.space.base countOffset,8)),
   event (addr base 2) 2 (some (frameSlot g 112,8)),event (addr base 4) 2,event (addr base 6) 4,
   event (addr base 10) 4]

theorem insertEntry {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertEntry l g i s)
    (legal : (machineCount g).toNat ≤ 12) (active : i ≤ (machineCount g).toNat) :
    ∃ t, Fragment l g s (insertEntryEvents l g) [] t ∧ InsertGuard l g 14 i t ∧ bytesAt g t = bytesAt g s := by
  let base := Linked.insertEntry l
  let idx := BitVec.ofNat 64 i
  let a := afterRegister x13 s (addr base 0) 2 (machineCount g)
  let b := afterRegister x11 a (addr base 2) 2 idx
  let c := afterRegister x14 b (addr base 4) 2 12
  let d := afterBranch c (addr base 6) (addr base 84) 4 (12 < (machineCount g).toNat)
  let e := afterBranch d (addr base 10) (addr base 84) 4 ((machineCount g).toNat < i)
  have initial : LeafFrame l g .insert 0 166 s := ⟨head.site,head.stack,head.seen,head.link,head.saved⟩
  have step0 := loadAt (width := 2) loaded head.site x10 x13 72 _ head.space
    (by decide) (by decide) (by decide) rfl (countGrant loaded)
  have cntAddr : g.layout.space.base + sign_extend (m := 64) (72 : BitVec 12) =
      addr g.layout.space.base countOffset := rfl
  have countWord : liveWord g s (addr g.layout.space.base countOffset) = machineCount g := by
    apply liveWordCongr
    intro j lane
    have fit := (spaceWord loaded 72 (by decide) (by decide)).2
    exact head.outside _ (outsideDataWord loaded (widenSpaceFits loaded fit) (by simp) j lane)
  rw [cntAddr, countWord] at step0
  have ha : LeafFrame l g .insert 2 166 a := initial.regular (width := 2) x13 _
    (by simp [x13, ScratchRegister]) (by decide) (by decide) (by decide)
  have aIndex : x11.has a (frameSlot g 112) :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.index
  have zero := zeroImmediate (frameSlot g 112)
  have step1 := loadAt (width := 2) loaded ha.site x11 x11 0 _ aIndex
    (by decide) (by decide) (by decide) rfl (by rw [zero]; exact frameRead loaded 112 (by decide) (by decide))
  rw [zero, show liveWord g a (frameSlot g 112) = liveWord g s (frameSlot g 112) from rfl, head.indexWord] at step1
  have hb : LeafFrame l g .insert 4 166 b := ha.regular (width := 2) x11 _
    (by simp [x11, ScratchRegister]) (by decide) (by decide) (by decide)
  have step2 := liAt (width := 2) loaded hb.site x14 12 (by decide) (by decide) rfl
  have hc : LeafFrame l g .insert 6 166 c := hb.regular (width := 2) x14 12
    (by simp [x14, ScratchRegister]) (by decide) (by decide) (by decide)
  have cCap : x14.has c 12 := afterRegisterKnown _ _ _ _ _ (by decide)
  have cCount : x13.has c (machineCount g) :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (afterRegisterOther x11 x13 a _ 2 idx _ (by decide) (by decide) (by decide)
        (afterRegisterKnown _ _ _ _ _ (by decide)))
  have cIndex : x11.has c idx := afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (afterRegisterKnown _ _ _ _ _ (by decide))
  have cSpace : x10.has c g.layout.space.base :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (afterRegisterOther x11 x10 a _ 2 idx _ (by decide) (by decide) (by decide)
        (afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.space))
  have step3 := branchAt (width := 4) loaded hc.site .lt x14.number x13.number 78 12 (machineCount g)
    (x14.stageRead cCap (by decide)) (x13.stageRead cCount (by decide))
    (addr base 84) (immediateBranch base 6 84 78 (by decide)) (siteAligned loaded .insert 84 (by decide)) (by decide) rfl
  have hd : LeafFrame l g .insert 10 166 d := by
    have out : LeafFrame l g .insert (if 12 < (machineCount g).toNat then 84 else 10) 166 d :=
      hc.branch (width := 4) (dst := 84)
    simpa only [if_neg (by omega : ¬ 12 < (machineCount g).toNat)] using out
  have dIndex : x11.has d idx := afterBranchKnown _ (by decide) (by decide) cIndex
  have dCount : x13.has d (machineCount g) := afterBranchKnown _ (by decide) (by decide) cCount
  have dSpace : x10.has d g.layout.space.base := afterBranchKnown _ (by decide) (by decide) cSpace
  have step4 := branchAt (width := 4) loaded hd.site .lt x13.number x11.number 74 (machineCount g) idx
    (x13.stageRead dCount (by decide)) (x11.stageRead dIndex (by decide))
    (addr base 84) (immediateBranch base 10 84 74 (by decide)) (siteAligned loaded .insert 84 (by decide)) (by decide) rfl
  have idxNat : idx.toNat = i := by simp [idx, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  simp only [Branch.compare, idxNat] at step4
  have he : LeafFrame l g .insert 14 166 e := by
    have out : LeafFrame l g .insert (if (machineCount g).toNat < i then 84 else 14) 166 e :=
      hd.branch (width := 4) (dst := 84)
    simpa only [if_neg (by omega : ¬ (machineCount g).toNat < i)] using out
  have eSpace : x10.has e g.layout.space.base := afterBranchKnown _ (by decide) (by decide) dSpace
  have eCount : x13.has e (machineCount g) := afterBranchKnown _ (by decide) (by decide) dCount
  have eIndex : x11.has e idx := afterBranchKnown _ (by decide) (by decide) dIndex
  have cPacket : x12.has c (frameSlot g 120) :=
    afterRegisterOther x14 x12 b _ 2 12 _ (by decide) (by decide) (by decide)
      (afterRegisterOther x11 x12 a _ 2 idx _ (by decide) (by decide) (by decide)
        (afterRegisterOther x13 x12 s _ 2 _ _ (by decide) (by decide) (by decide) head.packet))
  have dPacket : x12.has d (frameSlot g 120) := afterBranchKnown _ (by decide) (by decide) cPacket
  have dCap : x14.has d 12 := afterBranchKnown _ (by decide) (by decide) cCap
  have packetRead : liveWord g e (frameSlot g 120) = machinePacket g := by
    rw [show liveWord g e (frameSlot g 120) = liveWord g d (frameSlot g 120) from afterBranchWord]
    rw [show liveWord g d (frameSlot g 120) = liveWord g c (frameSlot g 120) from afterBranchWord]
    exact head.packetWord
  exact ⟨e, ((((step0.append step1).append step2).append step3).append step4), ⟨he,eSpace,eCount,
    afterBranchKnown _ (by decide) (by decide) dCap, eIndex,
    afterBranchKnown _ (by decide) (by decide) dPacket,packetRead⟩,
    (afterBranchBytes g d (addr base 10) (addr base 84) 4 ((machineCount g).toNat < i)).trans
      (afterBranchBytes g c (addr base 6) (addr base 84) 4 (12 < (machineCount g).toNat))⟩

end Quic.RecvPN.RISCV64
