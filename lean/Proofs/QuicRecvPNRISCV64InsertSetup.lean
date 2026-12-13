import Proofs.QuicRecvPNRISCV64CallSetup

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1500000

structure InsertCallHead (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  ready : PublishHead l g 162 s
  space : x10.has s g.layout.space.base
  index : x11.has s (frameSlot g 112)
  packet : x12.has s (frameSlot g 120)
  indexWord : liveWord g s (frameSlot g 112) = BitVec.ofNat 64 i
  packetWord : liveWord g s (frameSlot g 120) = machinePacket g
  outside : outsideFrame g s

def insertSetupEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  [event (addr l.actualEntry 152) 2 none (some (frameSlot g 112,8)),
    event (addr l.actualEntry 154) 2 none (some (frameSlot g 120,8)),
    event (addr l.actualEntry 156) 2,event (addr l.actualEntry 158) 2,event (addr l.actualEntry 160) 2]

theorem setupInsert {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertHead l g i s) :
    ∃ t, Fragment l g s (insertSetupEvents l g) [] t ∧ InsertCallHead l g i t := by
  let a := afterStore g s (addr l.actualEntry 152) 2 (frameSlot g 112) (BitVec.ofNat 64 i)
  let b := afterStore g a (addr l.actualEntry 154) 2 (frameSlot g 120) (machinePacket g)
  let c := afterRegister x10 b (addr l.actualEntry 156) 2 g.layout.space.base
  let d := afterRegister x11 c (addr l.actualEntry 158) 2 (frameSlot g 112)
  let t := afterRegister x12 d (addr l.actualEntry 160) 2 (frameSlot g 120)
  have imm112 := frameImmediate g 112 112 (by decide)
  have imm120 := frameImmediate g 120 120 (by decide)
  have write112 := frameWrite loaded 112 (by decide) (by decide)
  have write120 := frameWrite loaded 120 (by decide) (by decide)
  have wIndex := storeAt (width := 2) loaded head.prepared.site x2 x29 112 _ _ head.prepared.sp head.index
    (by decide) (by decide) (by decide) rfl (by rw [imm112]; exact write112)
  rw [imm112] at wIndex
  have ha : PublishHead l g 154 a := head.prepared.publishHead.storeArgument (width := 2) loaded (Or.inl rfl) _
  have aPN : x20.has a (machinePacket g) :=
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.prepared.pn
  have wPN := storeAt (width := 2) loaded ha.site x2 x20 120 _ _ ha.stack aPN
    (by decide) (by decide) (by decide) rfl (by rw [imm120]; exact write120)
  rw [imm120] at wPN
  have hb : PublishHead l g 156 b := ha.storeArgument (width := 2) loaded (Or.inr rfl) _
  have aSpace : x19.has a g.layout.space.base :=
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.prepared.space
  have bSpace : x19.has b g.layout.space.base :=
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) aSpace
  have move := moveAt (width := 2) loaded hb.site x19 x10 _ bSpace (by decide) (by decide) (by decide) rfl
  have hc : PublishHead l g 158 c := hb.withRegister (width := 2) x10 _
    (by simp [x10, Transient, ScratchRegister]) (by decide) (by decide)
  have indexPtr := addiAt (width := 2) loaded hc.site x2 x11 112 _ hc.stack (by decide) (by decide) (by decide) rfl
  rw [imm112] at indexPtr
  have hd : PublishHead l g 160 d := hc.withRegister (width := 2) x11 (frameSlot g 112)
    (by simp [x11, Transient, ScratchRegister]) (by decide) (by decide)
  have pnPtr := addiAt (width := 2) loaded hd.site x2 x12 120 _ hd.stack (by decide) (by decide) (by decide) rfl
  rw [imm120] at pnPtr
  have cSpace : x10.has c g.layout.space.base := afterRegisterKnown _ _ _ _ _ (by decide)
  have dSpace : x10.has d g.layout.space.base :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) cSpace
  have dIndex : x11.has d (frameSlot g 112) := afterRegisterKnown _ _ _ _ _ (by decide)
  have aIndex : liveWord g a (frameSlot g 112) = BitVec.ofNat 64 i := by
    exact argumentValue loaded s _ _ _ (Or.inl rfl) _
  have bIndex := argumentOther loaded a (addr l.actualEntry 154) 2 120 (Or.inr rfl) (machinePacket g)
  have bPacket : liveWord g b (frameSlot g 120) = machinePacket g :=
    argumentValue loaded a _ _ _ (Or.inr rfl) _
  refine ⟨t, ((((wIndex.append wPN).append move).append indexPtr).append pnPtr), ⟨
    hd.withRegister (width := 2) x12 (frameSlot g 120) (by simp [x12, Transient, ScratchRegister]) (by decide) (by decide),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) dSpace,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) dIndex,
    afterRegisterKnown _ _ _ _ _ (by decide), ?_, bPacket, ?_⟩⟩
  · exact bIndex.trans aIndex
  · intro q outside
    have preserve120 := patchByteOutside loaded (stage a (addr l.actualEntry 154) 2) write120
      (machinePacket g) (x := q) (fun j jBound eq => outside (eq.symm ▸ frameSlotMember loaded 120 (by decide) j jBound))
    have preserve112 := patchByteOutside loaded (stage s (addr l.actualEntry 152) 2) write112
      (BitVec.ofNat 64 i) (x := q) (fun j jBound eq => outside (eq.symm ▸ frameSlotMember loaded 112 (by decide) j jBound))
    exact preserve120.trans (preserve112.trans (head.prepared.outside q outside))

end Quic.RecvPN.RISCV64
