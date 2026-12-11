import Proofs.QuicCrxTouchesRISCV64Registers
import Proofs.QuicCrxTouchesScan

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Reference.CrxTouches (Interval result)

def putPC (m : RAMMachine) (pc : Address) : RAMMachine := put (put m .nextPC pc) .PC pc

def setAndAdvance (s : RAMMachine) (base : Address) (site width : Nat)
    (d : Arg) (value : Address) : RAMMachine :=
  put (d.put (sequential s base site width) value) .PC (sitePC base site + BitVec.ofNat 64 width)

def SameEnvironment (s t : RAMMachine) : Prop :=
  t.mem = s.mem ∧ ∀ reg, reg ≠ .PC → reg ≠ .nextPC → (∀ arg : Arg, reg ≠ arg.reg) →
    t.regs.get? reg = s.regs.get? reg

theorem sameRefl (s : RAMMachine) : SameEnvironment s s :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem SameEnvironment.trans {s t u : RAMMachine} (first : SameEnvironment s t)
    (second : SameEnvironment t u) : SameEnvironment s u := by
  exact ⟨second.1.trans first.1, fun r p n a => (second.2 r p n a).trans (first.2 r p n a)⟩

theorem setAndAdvance_preserves (s : RAMMachine) (base : Address) (site width : Nat)
    (d : Arg) (value : Address) : SameEnvironment s (setAndAdvance s base site width d value) := by
  refine ⟨rfl, ?_⟩
  intro reg hpc hn ha
  unfold setAndAdvance Arg.put sequential
  rw [read_put_other _ _ _ _ hpc, read_put_other _ _ _ _ (ha d), read_put_other _ _ _ _ hn]

theorem putPC_preserves (s : RAMMachine) (pc : Address) : SameEnvironment s (putPC s pc) := by
  refine ⟨rfl, ?_⟩
  intro reg hpc hn _
  unfold putPC
  rw [read_put_other _ _ _ _ hpc, read_put_other _ _ _ _ hn]

theorem setAndAdvance_pc (s : RAMMachine) (base : Address) (site width : Nat)
    (d : Arg) (value : Address) :
    (setAndAdvance s base site width d value).regs.get? .PC = some (sitePC base (site+width)) := by
  unfold setAndAdvance
  have next : sitePC base site + BitVec.ofNat 64 width = sitePC base (site+width) := by
    simp [sitePC, BitVec.ofNat_add, BitVec.add_assoc]
  rw [next]
  exact read_put _ _ _

theorem putPC_pc (s : RAMMachine) (pc : Address) : (putPC s pc).regs.get? .PC = some pc :=
  read_put _ _ _

theorem setAndAdvance_new (s : RAMMachine) (base : Address) (site width : Nat) (d : Arg) (v : Address) :
    d.has (setAndAdvance s base site width d v) v :=
  Arg.afterPC _ _ d v (Arg.put_has _ _ _)

theorem setAndAdvance_other (s : RAMMachine) (base : Address) (site width : Nat)
    {d q : Arg} (value previous : Address) (neq : d ≠ q) (h : q.has s previous) :
    q.has (setAndAdvance s base site width d value) previous :=
  Arg.afterPC _ _ q previous (Arg.put_other _ _ _ neq (Arg.afterNext _ _ q previous h))

theorem putPC_retains (s : RAMMachine) (pc : Address) (d : Arg) (v : Address) (had : d.has s v) :
    d.has (putPC s pc) v := Arg.afterPC _ _ d v (Arg.afterNext _ _ d v had)

theorem addiRegister {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site : Nat}
    (ready : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 12) (src dst : Arg)
    (image : expandedAt site = some (2, .ITYPE (imm, r src.index, r dst.index, .ADDI)))
    (x : Address) (value : src.has s x) :
    retire.run s = .ok true (setAndAdvance s base site 2 dst (x + sign_extend imm)) := by
  refine addiStep ready here imm _ _ image x _
    (Arg.read _ _ _ (Arg.afterNext _ _ _ _ value)) (Arg.write _ _ _) ?_
  exact dst.unchanged _ _ .nextPC _ (by cases dst <;> decide) (stageNext _ _ _ _)

theorem addiZero {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site : Nat}
    (ready : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 12) (dst : Arg)
    (image : expandedAt site = some (2, .ITYPE (imm, r 0, r dst.index, .ADDI))) :
    retire.run s = .ok true (setAndAdvance s base site 2 dst (sign_extend imm)) := by
  have zero : (0 : Address) + sign_extend imm = sign_extend imm := by simp
  rw [← zero]
  refine addiStep ready here imm _ _ image 0 _ rfl (Arg.write _ _ _) ?_
  exact dst.unchanged _ _ .nextPC _ (by cases dst <;> decide) (stageNext _ _ _ _)

structure LoadRAM (mapping : LinuxMapping) (s : RAMMachine) (a : Address) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s =
    .ok (.Virtaddr a) s
  flags : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ s.regs.get? .cur_privilege = some .User ∧
    (translationMode .User).run s = .ok mode s
  ram : OrdinaryRead mapping s a 8 (.Load .Data)
  aligned : a.toNat % 8 = 0

theorem loadRegister {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site width : Nat}
    (ready : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 12)
    (src dst : Arg)
    (image : expandedAt site = some (width, .LOAD (imm, r src.index, r dst.index, false, 8)))
    (x offset : Address) (immSign : sign_extend imm = offset) (value : src.has s x)
    (grant : LoadRAM mapping (sequential s base site width) (x + offset)) :
    retire.run s = .ok true (setAndAdvance s base site width dst (mappedBytes mapping (x + offset) 8)) := by
  refine loadStep ready here imm _ _ image x offset immSign
    (Arg.read _ _ _ (Arg.afterNext _ _ _ _ value)) grant.unmasked grant.flags grant.ram
    grant.aligned _ (Arg.write _ _ _) ?_
  exact dst.unchanged _ _ .nextPC _ (by cases dst <;> decide) (stageNext _ _ _ _)

private theorem doubleNext (s : RAMMachine) (first second : Address) :
    put (put s .nextPC first) .nextPC second = put s .nextPC second := by
  unfold put
  congr 1
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases h : reg = .nextPC
  · subst reg
    simp
  · simp [Std.ExtDHashMap.get?_insert, Ne.symm h]

theorem branchLTRegisters {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site : Nat}
    (ready : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 13) (lhs rhs : Arg)
    (image : expandedAt site = some (4, .BTYPE (imm, r rhs.index, r lhs.index, .BLTU)))
    (x y : Address) (lo : lhs.has s x) (hi : rhs.has s y)
    (alignedDelta : Sail.BitVec.access (sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (sequential s base site 4) =
      .ok true (sequential s base site 4)) :
    retire.run s = .ok true
      (putPC s (if x.toNat < y.toNat then sitePC base site + sign_extend (m := 64) imm
        else sitePC base site + 4)) := by
  have step := branchLTStep ready here imm _ _ image x y
    (Arg.read _ _ _ (Arg.afterNext _ _ _ _ lo)) (Arg.read _ _ _ (Arg.afterNext _ _ _ _ hi))
    (align_delta _ _ ready.aligned alignedDelta) compressed
  dsimp only at step
  by_cases h : x.toNat < y.toNat
  · rw [if_pos h, if_pos h] at step
    rw [if_pos h, step]
    unfold putPC sequential
    rw [doubleNext]
  · rw [if_neg h, if_neg h] at step
    rw [if_neg h, step]
    rfl

theorem branchEQRegister {mapping : LinuxMapping} {base : Address} {s : RAMMachine}
    (ready : Ready mapping base s 10) (n : Address) (value : Arg.a3.has s n)
    (compressed : (currentlyEnabled .Ext_Zca).run (sequential s base 10 2) =
      .ok true (sequential s base 10 2)) :
    retire.run s = .ok true (putPC s (if n = 0 then sitePC base 34 else sitePC base 12)) := by
  have step := branchEQStep ready n (Arg.read _ _ _ (Arg.afterNext _ _ _ _ value)) compressed
  have target : sitePC base 10 + 24 = sitePC base 34 := by simp [sitePC, BitVec.add_assoc]
  have next : sitePC base 10 + 2 = sitePC base 12 := by simp [sitePC, BitVec.add_assoc]
  dsimp only at step
  rw [target, next] at step
  by_cases h : n = 0
  · rw [if_pos h, if_pos h] at step
    rw [if_pos h, step]
    unfold putPC sequential
    rw [doubleNext]
  · rw [if_neg h, if_neg h] at step
    rw [if_neg h, step]
    unfold putPC sequential
    erw [next]

end Quic.CrxTouches.RISCV64
