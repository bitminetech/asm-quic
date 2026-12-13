import Proofs.QuicRecvPNRISCV64Below
import Proofs.QuicRecvPNRISCV64CallSetup

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 350000

def bridgeAdjacent (g : Guest) (i : Nat) : Prop := upperWord g (i + 1) + 1 = machinePacket g

noncomputable instance (g : Guest) (i : Nat) : Decidable (bridgeAdjacent g i) :=
  inferInstanceAs (Decidable (upperWord g (i + 1) + 1 = machinePacket g))

structure BridgeHead (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  publish : PublishHead l g 112 s
  oldLo : x30.has s (lowerWord g (i + 1))
  space : x19.has s g.layout.space.base
  cell : x5.has s (slot g i)
  next : x29.has s (BitVec.ofNat 64 (i + 1))

theorem slotStep (g : Guest) (i h : Nat) : addr (slot g i) (16 + h) = addr (slot g (i + 1)) h := by
  rw [← addrPlus]
  have advance : addr (slot g i) 16 = slot g (i + 1) := by
    unfold slot
    rw [addrPlus]
    exact congrArg (addr g.layout.space.base) (by omega)
  rw [advance]

def bridgeTestEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  [event (addr l.actualEntry 98) 4 (some (slot g (i + 1),8)),
   event (addr l.actualEntry 102) 4 (some (addr (slot g (i + 1)) 8,8)),
   event (addr l.actualEntry 106) 2,event (addr l.actualEntry 108) 4]

theorem bridgeTest {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {before s : RAMMachine} (head : BelowHead l g 98 i before s) (bound : i + 1 < 12) :
    ∃ t, Fragment l g s (bridgeTestEvents l g i) [] t ∧ bytesAt g t = bytesAt g s ∧
      if bridgeAdjacent g i then BridgeHead l g i t else PublishHead l g 166 t := by
  let loAddr := slot g (i + 1)
  let hiAddr := addr loAddr 8
  let lo := lowerWord g (i + 1)
  let hi := upperWord g (i + 1)
  let a := afterRegister x30 s (addr l.actualEntry 98) 4 lo
  let b := afterRegister x31 a (addr l.actualEntry 102) 4 hi
  let c := afterRegister x31 b (addr l.actualEntry 106) 2 (hi + 1)
  let t := afterBranch c (addr l.actualEntry 108) (addr l.actualEntry 166) 4 (¬ bridgeAdjacent g i)
  have loEquation : slot g i + sign_extend (m := 64) (16 : BitVec 12) = loAddr := by
    change addr (slot g i) (16 + 0) = _
    simpa only [addr, BitVec.add_zero] using slotStep g i 0
  have hiEquation : slot g i + sign_extend (m := 64) (24 : BitVec 12) = hiAddr :=
    slotStep g i 8
  have loRead := loadAt (width := 4) loaded head.publish.site x5 x30 16 _ head.cell
    (by decide) (by decide) (by decide) rfl (by
      rw [loEquation]
      simpa only [loAddr, addr, BitVec.add_zero] using slotRead loaded (i + 1) 0 bound (Or.inl rfl))
  rw [loEquation, head.lowerNext bound] at loRead
  have p : PublishHead l g 102 a := head.publish.withRegister (width := 4) x30 lo
    (by simp [x30, Transient, ScratchRegister]) (by decide) (by decide)
  have aCell : x5.has a (slot g i) :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.cell
  have hiRead := loadAt (width := 4) loaded p.site x5 x31 24 _ aCell
    (by decide) (by decide) (by decide) rfl (by rw [hiEquation]; exact slotRead loaded (i + 1) 8 bound (Or.inr rfl))
  rw [hiEquation, show liveWord g a hiAddr = liveWord g s hiAddr from rfl, head.upperNext bound] at hiRead
  have q : PublishHead l g 106 b := p.withRegister (width := 4) x31 hi
    (by simp [x31, Transient, ScratchRegister]) (by decide) (by decide)
  have bHi : x31.has b hi := afterRegisterKnown _ _ _ _ _ (by decide)
  have increment := addiAt (width := 2) loaded q.site x31 x31 1 _ bHi
    (by decide) (by decide) (by decide) rfl
  have r : PublishHead l g 108 c := q.withRegister (width := 2) x31 (hi + 1)
    (by simp [x31, Transient, ScratchRegister]) (by decide) (by decide)
  have cHi : x31.has c (hi + 1) := afterRegisterKnown _ _ _ _ _ (by decide)
  have preserved (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nnext : r.reg ≠ .nextPC)
      (not30 : r.reg ≠ x30.reg) (not31 : r.reg ≠ x31.reg) (known : r.has s v) : r.has c v :=
    afterRegisterOther _ _ _ _ _ _ _ npc nnext not31
      (afterRegisterOther _ _ _ _ _ _ _ npc nnext not31
        (afterRegisterOther _ _ _ _ _ _ _ npc nnext not30 known))
  have cPN : x20.has c (machinePacket g) := preserved _ _ (by decide) (by decide) (by decide) (by decide) head.packet
  have compare := branchAt (width := 4) loaded r.site .ne x31.number x20.number 58 (hi + 1) (machinePacket g)
    (x31.stageRead cHi (by decide)) (x20.stageRead cPN (by decide))
    (addr l.actualEntry 166) (immediateBranch l.actualEntry 108 166 58 (by decide))
    (siteAligned loaded .receiver 166 (by decide)) (by decide) rfl
  have site : AtSite l g .receiver (if ¬ bridgeAdjacent g i then 166 else 112) t :=
    afterBranchSite (dst := 166) (width := 4) r.site
  have out : PublishHead l g (if ¬ bridgeAdjacent g i then 166 else 112) t :=
    ⟨site, afterBranchKnown _ (by decide) (by decide) r.stack,
      afterBranchKnown _ (by decide) (by decide) r.seen, by
        intro j valid v known
        have unchanged : liveWord g t (frameSlot g (8 * j)) = liveWord g c (frameSlot g (8 * j)) := afterBranchWord
        exact unchanged.trans (r.saved j valid v known)⟩
  refine ⟨t, ((loRead.append hiRead).append increment).append compare, ?_, ?_⟩
  · funext k
    unfold bytesAt
    rw [show liveByte g t (BitVec.ofNat 64 k) = liveByte g c (BitVec.ofNat 64 k) from afterBranchByte]
    rfl
  · by_cases adjacent : bridgeAdjacent g i
    · have nn : ¬ ¬ bridgeAdjacent g i := fun not => not adjacent
      rw [if_pos adjacent]
      have tHead : PublishHead l g 112 t := by simpa only [if_neg nn] using out
      have aLo : x30.has a lo := afterRegisterKnown _ _ _ _ _ (by decide)
      have bLo : x30.has b lo := afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) aLo
      have cLo : x30.has c lo := afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) bLo
      exact ⟨tHead, afterBranchKnown _ (by decide) (by decide) cLo,
        afterBranchKnown _ (by decide) (by decide) (preserved _ _ (by decide) (by decide) (by decide) (by decide) head.space),
        afterBranchKnown _ (by decide) (by decide) (preserved _ _ (by decide) (by decide) (by decide) (by decide) head.cell),
        afterBranchKnown _ (by decide) (by decide) (preserved _ _ (by decide) (by decide) (by decide) (by decide) head.next)⟩
    · rw [if_neg adjacent]
      simpa only [if_pos adjacent] using out

end Quic.RecvPN.RISCV64
