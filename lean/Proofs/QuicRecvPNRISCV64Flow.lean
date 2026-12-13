import Proofs.QuicRecvPNRISCV64One

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1600000

inductive Branch where
  | lt | ge | eq | ne

def Branch.compare : Branch → Address → Address → Prop
  | .lt => fun a b => a.toNat < b.toNat
  | .ge => fun a b => b.toNat ≤ a.toNat
  | .eq => Eq
  | .ne => Ne

instance (kind : Branch) (a b : Address) : Decidable (kind.compare a b) := by
  cases kind <;> unfold Branch.compare <;> infer_instance

def Branch.op : Branch → bop
  | .lt => .BLTU
  | .ge => .BGEU
  | .eq => .BEQ
  | .ne => .BNE

def afterBranch (s : RAMMachine) (pc target : Address) (width : Nat) (taken : Prop) [Decidable taken] :
    RAMMachine := put (branchAfter (stage s pc width) target taken) .PC (if taken then target else addr pc width)

def afterJump (s : RAMMachine) (pc target : Address) (width : Nat) : RAMMachine :=
  put (put (stage s pc width) .nextPC target) .PC target

def afterLinked (s : RAMMachine) (pc target : Address) (width : Nat) : RAMMachine :=
  put (put (put (stage s pc width) .nextPC target) .x1 (addr pc width)) .PC target

theorem branchAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (kind : Branch) (lhs rhs : regidx) (imm : BitVec 13) (a b : Address)
    (left : let q := stage s (addr (im.base l) off) width; (rX_bits lhs).run q = .ok a q)
    (right : let q := stage s (addr (im.base l) off) width; (rX_bits rhs).run q = .ok b q)
    (target : Address) (destination : addr (im.base l) off + sign_extend imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (site : off ∈ im.code.starts)
    (row : im.atInstruction off = some (width, .BTYPE (imm,rhs,lhs,kind.op))) :
    Fragment l g s [event (addr (im.base l) off) width] []
      (afterBranch s (addr (im.base l) off) target width (kind.compare a b)) := by
  let pc := addr (im.base l) off
  let q := stage s pc width
  have dec := decodeSite loaded head.frame im off site head.pc row
  have pcStage : q.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans dec.atPC
  have effect : (scalar (.BTYPE (imm,rhs,lhs,kind.op))).run q =
      .ok (.Retire_Success ()) (branchAfter q target (kind.compare a b)) := by
    rw [← destination]
    have al : Sail.BitVec.access (pc+sign_extend imm) 0 = 0#1 := by rw [show pc+sign_extend imm = _ from destination]; exact aligned
    have zca := compressedFrame loaded (stageFrame head.frame pc width)
    cases kind with
    | lt => exact branchLT q pc imm lhs rhs a b pcStage left right al zca
    | ge => exact branchGE q pc imm lhs rhs a b pcStage left right al zca
    | eq => exact branchEQ q pc imm lhs rhs a b pcStage left right al zca
    | ne => exact branchNE q pc imm lhs rhs a b pcStage left right al zca
  have atNext : (branchAfter q target (kind.compare a b)).regs.get? .nextPC =
      some (if kind.compare a b then target else addr pc width) := by
    unfold branchAfter
    split
    · exact read_put _ _ _
    · exact read_put _ _ _
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched
    (observeScalar dec.atPC True.intro) effect atNext).fragment

theorem jumpAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s) (imm : BitVec 21)
    (target : Address) (destination : addr (im.base l) off + sign_extend imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .JAL (imm,.Regidx 0))) :
    Fragment l g s [event (addr (im.base l) off) width] [] (afterJump s (addr (im.base l) off) target width) := by
  let pc := addr (im.base l) off
  let q := stage s pc width
  have dec := decodeSite loaded head.frame im off site head.pc row
  have pcStage : q.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans dec.atPC
  have effect := jumpEffect imm pcStage (read_put s .nextPC (addr pc width))
    (destination.symm ▸ aligned) (compressedFrame loaded (stageFrame head.frame pc width)) (zeroWrite _ _)
  change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put q .nextPC (pc + sign_extend imm)) at effect
  rw [destination] at effect
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched
    (observeScalar dec.atPC True.intro) effect (read_put _ _ _)).fragment

theorem linkedAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s) (imm : BitVec 21)
    (target : Address) (destination : addr (im.base l) off + sign_extend imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .JAL (imm,.Regidx 1))) :
    let pc := addr (im.base l) off
    let t := afterLinked s pc target width
    Fragment l g s [event pc width] (callsAt l g (.JAL (imm,.Regidx 1)) (event pc width) t) t := by
  let pc := addr (im.base l) off
  let q := stage s pc width
  have dec := decodeSite loaded head.frame im off site head.pc row
  have pcStage : q.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans dec.atPC
  have effect := jumpEffect imm pcStage (read_put s .nextPC (addr pc width))
    (destination.symm ▸ aligned) (compressedFrame loaded (stageFrame head.frame pc width)) (x1.writes _ _)
  change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put (put q .nextPC (pc + sign_extend imm)) .x1 (addr pc width)) at effect
  rw [destination] at effect
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched (observeScalar dec.atPC True.intro)
    effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))).fragment

theorem returnAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (target : Address) (known : x1.has s target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .JALR (0,.Regidx 1,.Regidx 0))) :
    Fragment l g s [event (addr (im.base l) off) width] [] (afterJump s (addr (im.base l) off) target width) := by
  let pc := addr (im.base l) off
  let q := stage s pc width
  have dec := decodeSite loaded head.frame im off site head.pc row
  have frame := stageFrame head.frame pc width
  have effect := run_link_return q target (addr pc width) (x1.stageKnown known (by decide))
    (read_put _ _ _) aligned (compressedFrame loaded frame) (landingFrame loaded frame)
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched
    (observeScalar dec.atPC True.intro) effect (read_put _ _ _)).fragment

theorem afterBranchKnown (r : GPR) {s : RAMMachine} {v pc target : Address} {width : Nat}
    {taken : Prop} [Decidable taken] (notPC : r.reg ≠ .PC) (notNext : r.reg ≠ .nextPC)
    (known : r.has s v) : r.has (afterBranch s pc target width taken) v := by
  unfold afterBranch GPR.has
  rw [read_put_other _ _ _ _ notPC]
  unfold branchAfter
  split
  · rw [read_put_other _ _ _ _ notNext]
    exact r.stageKnown known notNext
  · exact r.stageKnown known notNext

theorem afterBranchWord {g : Guest} {s : RAMMachine} {a pc target : Address} {width : Nat}
    {taken : Prop} [Decidable taken] :
    liveWord g (afterBranch s pc target width taken) a = liveWord g s a := by
  unfold afterBranch branchAfter
  split <;> rfl

theorem afterBranchByte {g : Guest} {s : RAMMachine} {a pc target : Address} {width : Nat}
    {taken : Prop} [Decidable taken] :
    liveByte g (afterBranch s pc target width taken) a = liveByte g s a := by
  unfold afterBranch branchAfter
  split <;> rfl

theorem afterBranchSite {l : Load .linuxRV} {g : Guest} {im : Image} {off dst width : Nat} {s : RAMMachine}
    (head : AtSite l g im off s) {taken : Prop} [Decidable taken] :
    AtSite l g im (if taken then dst else off+width)
      (afterBranch s (addr (im.base l) off) (addr (im.base l) dst) width taken) := by
  have f := stageFrame head.frame (addr (im.base l) off) width
  unfold afterBranch branchAfter
  by_cases yes : taken
  · simp only [if_pos yes]
    exact ⟨finalFrame (framePut f .nextPC _ (by simp [Transient, ScratchRegister])) _, read_put _ _ _⟩
  · simp only [if_neg yes]
    refine ⟨finalFrame f _, ?_⟩
    rw [read_put, addrPlus]

theorem afterJumpSite {l : Load .linuxRV} {g : Guest} {im : Image} {off dst width : Nat} {s : RAMMachine}
    (head : AtSite l g im off s) :
    AtSite l g im dst (afterJump s (addr (im.base l) off) (addr (im.base l) dst) width) :=
  ⟨finalFrame (framePut (stageFrame head.frame _ _) .nextPC _ (by simp [Transient, ScratchRegister])) _,
    read_put _ _ _⟩

theorem afterLinkedSite {l : Load .linuxRV} {g : Guest} {im callee : Image} {off dst width : Nat} {s : RAMMachine}
    (head : AtSite l g im off s) :
    AtSite l g callee dst (afterLinked s (addr (im.base l) off) (addr (callee.base l) dst) width) :=
  ⟨finalFrame (framePut (framePut (stageFrame head.frame _ _) .nextPC _ (by simp [Transient, ScratchRegister]))
    .x1 _ (by simp [Transient])) _, read_put _ _ _⟩

theorem afterJumpKnown (r : GPR) {s : RAMMachine} {v pc target : Address} {width : Nat}
    (notPC : r.reg ≠ .PC) (notNext : r.reg ≠ .nextPC) (known : r.has s v) :
    r.has (afterJump s pc target width) v := by
  unfold GPR.has afterJump
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext]
  exact r.stageKnown known notNext

end Quic.RecvPN.RISCV64
