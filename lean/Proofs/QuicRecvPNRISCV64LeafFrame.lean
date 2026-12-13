import Proofs.QuicRecvPNRISCV64RemoveLink

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 300000

structure LeafFrame (l : Load .linuxRV) (g : Guest) (im : Image) (off link : Nat) (s : RAMMachine) : Prop where
  site : AtSite l g im off s
  stack : x2.has s (frameBase g)
  seen : x24.has s g.layout.seen.base
  returnPC : x1.has s (addr l.actualEntry link)
  saved : ∀ j < 13, wordSaved g s j

theorem LeafFrame.regular {l : Load .linuxRV} {g : Guest} {im : Image} {off width link : Nat} {s : RAMMachine}
    (head : LeafFrame l g im off link s) (r : GPR) (value : Address) (scratch : ScratchRegister r.reg)
    (sp : x2.reg ≠ r.reg) (seen : x24.reg ≠ r.reg) (keepLink : x1.reg ≠ r.reg) :
    LeafFrame l g im (off + width) link (afterRegister r s (addr (im.base l) off) width value) :=
  ⟨head.site.afterRegister (width := width) r value (Or.inl scratch),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) sp head.stack,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) seen head.seen,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) keepLink head.returnPC, head.saved⟩

theorem LeafFrame.branch {l : Load .linuxRV} {g : Guest} {im : Image} {off dst width link : Nat} {s : RAMMachine}
    (head : LeafFrame l g im off link s) {taken : Prop} [Decidable taken] :
    LeafFrame l g im (if taken then dst else off + width) link
      (afterBranch s (addr (im.base l) off) (addr (im.base l) dst) width taken) := by
  refine ⟨afterBranchSite head.site, afterBranchKnown _ (by decide) (by decide) head.stack,
    afterBranchKnown _ (by decide) (by decide) head.seen,
    afterBranchKnown _ (by decide) (by decide) head.returnPC, ?_⟩
  intro j bound v known
  rw [afterBranchWord]
  exact head.saved j bound v known

theorem LeafFrame.store {l : Load .linuxRV} {g : Guest} {im : Image} {off width link : Nat} {s : RAMMachine}
    (head : LeafFrame l g im off link s) (loaded : Loaded l g)
    (address value : Address) (grant : MayWrite g address) (data : Fits g.layout.space address 8) :
    LeafFrame l g im (off + width) link (afterStore g s (addr (im.base l) off) width address value) := by
  refine ⟨head.site.afterStore (width := width) loaded _ _ grant,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.stack,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.seen,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.returnPC, ?_⟩
  intro j bound v known
  change liveWord g (patchWord (stage s (addr (im.base l) off) width) (g.physicalAt address) value) _ = v
  rw [patchWordOff loaded _ grant value (frameDataApart loaded data (by simp) _ (by omega))]
  exact head.saved j bound v known

theorem LeafFrame.jump {l : Load .linuxRV} {g : Guest} {im : Image} {off dst width link : Nat} {s : RAMMachine}
    (head : LeafFrame l g im off link s) :
    LeafFrame l g im dst link (afterJump s (addr (im.base l) off) (addr (im.base l) dst) width) :=
  ⟨afterJumpSite head.site, afterJumpKnown _ (by decide) (by decide) head.stack,
    afterJumpKnown _ (by decide) (by decide) head.seen,
    afterJumpKnown _ (by decide) (by decide) head.returnPC,head.saved⟩

theorem LeafFrame.returned {l : Load .linuxRV} {g : Guest} {im : Image} {off width link : Nat} {s : RAMMachine}
    (head : LeafFrame l g im off link s) :
    PublishHead l g link (afterJump s (addr (im.base l) off) (addr l.actualEntry link) width) := by
  refine ⟨⟨finalFrame (framePut (stageFrame head.site.frame _ _) .nextPC _ (by simp [Transient, ScratchRegister])) _,
      read_put _ _ _⟩, afterJumpKnown _ (by decide) (by decide) head.stack,
    afterJumpKnown _ (by decide) (by decide) head.seen,head.saved⟩

theorem afterBranchBytes (g : Guest) (s : RAMMachine) (pc target : Address) (width : Nat) (taken : Prop)
    [Decidable taken] : bytesAt g (afterBranch s pc target width taken) = bytesAt g s := by
  funext q
  unfold bytesAt
  rw [afterBranchByte]

end Quic.RecvPN.RISCV64
