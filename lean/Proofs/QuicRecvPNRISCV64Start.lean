import Proofs.QuicRecvPNRISCV64Saves
import Proofs.QuicRecvPNRISCV64Flow

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def machinePacket (g : Guest) : Address := liveWord g g.machine g.layout.packet.base
def machineCount (g : Guest) : Address := liveWord g g.machine (addr g.layout.space.base 72)

theorem initialPacket {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    (machinePacket g).toNat = readWord (entryBytes g) g.layout.packet.base.toNat :=
  wordReadBytes g g.machine _ (packetNoWrap loaded)

theorem initialCount {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    (machineCount g).toNat = readWord (entryBytes g) (g.layout.space.base.toNat + 72) := by
  have bound := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at bound
  have compare := wordReadBytes g g.machine (addr g.layout.space.base 72) (countNoWrap loaded)
  rw [addrNat _ _ (by omega)] at compare
  exact compare

theorem packetUnchanged {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {s : RAMMachine}
    (outside : outsideFrame g s) : liveWord g s g.layout.packet.base = machinePacket g := by
  apply liveWordCongr
  intro i lane
  exact outside _ (outsideDataWord loaded (packetFits loaded) (by simp) i lane)

theorem countUnchanged {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {s : RAMMachine}
    (outside : outsideFrame g s) : liveWord g s (addr g.layout.space.base 72) = machineCount g := by
  apply liveWordCongr
  intro i lane
  exact outside _ (outsideDataWord loaded (widenSpaceFits loaded (spaceWord loaded 72 (by decide) (by decide)).2)
    (by simp) i lane)

structure BodyPrepared (l : Load .linuxRV) (g : Guest) (off : Nat) (s : RAMMachine) : Prop where
  site : AtSite l g .receiver off s
  sp : x2.has s (frameBase g)
  space : x19.has s g.layout.space.base
  pn : x20.has s (machinePacket g)
  ranges : x21.has s (addr g.layout.space.base 80)
  count : x22.has s (machineCount g)
  seen : x24.has s g.layout.seen.base
  saved : ∀ j < 13, wordSaved g s j
  outside : outsideFrame g s

def setupEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  [event (addr l.actualEntry 28) 2, event (addr l.actualEntry 30) 4 (some (g.layout.packet.base,8)),
    event (addr l.actualEntry 34) 2, event (addr l.actualEntry 36) 4,
    event (addr l.actualEntry 40) 4 (some (addr g.layout.space.base 72,8)), event (addr l.actualEntry 44) 2]

theorem prepareBody {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {s : RAMMachine}
    (head : SpillHead l g 13 s) :
    ∃ t, Fragment l g s (setupEvents l g) [] t ∧ BodyPrepared l g 46 t ∧ x5.has t 12 := by
  have space : x10.has s g.layout.space.base :=
    (head.entryRegs .x10 (by decide) (by decide) (by decide)).trans loaded.stateArg
  have pnPtr : x11.has s g.layout.packet.base :=
    (head.entryRegs .x11 (by decide) (by decide) (by decide)).trans loaded.pnArg
  have seenPtr : x12.has s g.layout.seen.base :=
    (head.entryRegs .x12 (by decide) (by decide) (by decide)).trans loaded.seenArg
  let a := afterRegister x19 s (addr l.actualEntry 28) 2 g.layout.space.base
  have step0 := moveAt (off := 28) (width := 2) loaded head.atSite x10 x19 _ space (by decide) (by decide) (by decide) rfl
  have site0 : AtSite l g .receiver 30 a := head.atSite.afterRegister (width := 2) x19 (g.layout.space.base) (by simp [x19, Transient, ScratchRegister])
  have pnPtr0 : x11.has a g.layout.packet.base := afterRegisterOther x19 x11 s _ 2 _ _ (by decide) (by decide) (by decide) pnPtr
  have packetWord : g.layout.packet.base + sign_extend (m := 64) (0 : BitVec 12) = g.layout.packet.base := by
    change g.layout.packet.base + 0#64 = g.layout.packet.base
    exact BitVec.add_zero _
  have readPN := loadAt (width := 4) loaded site0 x11 x20 0 _ pnPtr0 (by decide) (by decide)
    (by decide) rfl (by rw [packetWord]; exact packetRead loaded)
  rw [packetWord] at readPN
  have v : liveWord g a g.layout.packet.base = machinePacket g := packetUnchanged loaded head.outside
  rw [v] at readPN
  let b := afterRegister x20 a (addr l.actualEntry 30) 4 (machinePacket g)
  have site1 : AtSite l g .receiver 34 b := site0.afterRegister (width := 4) x20 (machinePacket g) (by simp [x20, Transient, ScratchRegister])
  have seenPtr0 : x12.has a g.layout.seen.base := afterRegisterOther x19 x12 s _ 2 _ _ (by decide) (by decide) (by decide) seenPtr
  have seenPtr1 : x12.has b g.layout.seen.base := afterRegisterOther x20 x12 a _ 4 _ _ (by decide) (by decide) (by decide) seenPtr0
  let c := afterRegister x24 b (addr l.actualEntry 34) 2 g.layout.seen.base
  have step2 := moveAt (width := 2) loaded site1 x12 x24 _ seenPtr1 (by decide) (by decide) (by decide) rfl
  have site2 : AtSite l g .receiver 36 c := site1.afterRegister (width := 2) x24 (g.layout.seen.base) (by simp [x24, Transient, ScratchRegister])
  have spaceA : x19.has a g.layout.space.base := afterRegisterKnown _ _ _ _ _ (by decide)
  have spaceB : x19.has b g.layout.space.base := afterRegisterOther x20 x19 a _ 4 _ _ (by decide) (by decide) (by decide) spaceA
  have spaceC : x19.has c g.layout.space.base := afterRegisterOther x24 x19 b _ 2 _ _ (by decide) (by decide) (by decide) spaceB
  let d := afterRegister x21 c (addr l.actualEntry 36) 4 (addr g.layout.space.base 80)
  have step3 := addiAt (width := 4) loaded site2 x19 x21 80 _ spaceC (by decide) (by decide) (by decide) rfl
  have site3 : AtSite l g .receiver 40 d := site2.afterRegister (width := 4) x21 (addr g.layout.space.base 80) (by simp [x21, Transient, ScratchRegister])
  have spaceD : x19.has d g.layout.space.base := afterRegisterOther x21 x19 c _ 4 _ _ (by decide) (by decide) (by decide) spaceC
  have countWord : liveWord g d (addr g.layout.space.base 72) = machineCount g := countUnchanged loaded head.outside
  have readCount := loadAt (width := 4) loaded site3 x19 x22 72 _ spaceD (by decide) (by decide) (by decide) rfl
    (spaceRead loaded 72 (by decide) (by decide))
  change Fragment l g d [event (addr l.actualEntry 40) 4 (some (addr g.layout.space.base 72,8))] []
    (afterRegister x22 d (addr l.actualEntry 40) 4 (liveWord g d (addr g.layout.space.base 72))) at readCount
  rw [countWord] at readCount
  let e := afterRegister x22 d (addr l.actualEntry 40) 4 (machineCount g)
  have site4 : AtSite l g .receiver 44 e := site3.afterRegister (width := 4) x22 (machineCount g) (by simp [x22, Transient, ScratchRegister])
  let t := afterRegister x5 e (addr l.actualEntry 44) 2 12
  have step5 := liAt (width := 2) loaded site4 x5 12 (by decide) (by decide) rfl
  have site5 : AtSite l g .receiver 46 t := site4.afterRegister (width := 2) x5 (12) (by simp [x5, Transient, ScratchRegister])
  have sequence := ((((step0.append readPN).append step2).append step3).append readCount).append step5
  refine ⟨t, sequence, ⟨site5, ?_, ?_, ?_, ?_, ?_, ?_, head.saved, head.outside⟩,
    afterRegisterKnown _ _ _ _ _ (by decide)⟩
  all_goals
    repeat' first | apply afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) | clear sequence
    first | exact head.atFrame | exact afterRegisterKnown _ _ _ _ _ (by decide) | assumption

end Quic.RecvPN.RISCV64
