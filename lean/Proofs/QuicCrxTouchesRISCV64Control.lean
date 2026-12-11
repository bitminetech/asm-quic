import Proofs.QuicCrxTouchesRISCV64Blocks

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

abbrev r : BitVec 5 → regidx := .Regidx

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 site

def sequential (s : RAMMachine) (base : Address) (site width : Nat) : RAMMachine :=
  put s .nextPC (sitePC base site + BitVec.ofNat 64 width)

structure Ready (mapping : LinuxMapping) (base : Address) (m : RAMMachine) (site : Nat) : Prop where
  pc : m.regs.get? .PC = some (sitePC base site)
  aligned : Sail.BitVec.access (sitePC base site) 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m
  landing : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m
  fetch : InitialFetchGranules mapping m (sitePC base site) (halfword site) (halfword (site + 2))

theorem retireSite {mapping : LinuxMapping} {base : Address} {s t : RAMMachine}
    {site width : Nat} {ins : instruction} {next : Address}
    (here : site ∈ sites) (entry : Ready mapping base s site)
    (decode : expandedAt site = some (width, ins))
    (effect : (executeExpanded ins).run (sequential s base site width) = .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put t .PC next) := by
  have loaded := fetch_decode mapping s (sitePC base site) site here entry.pc entry.aligned
    entry.compressed entry.landing entry.fetch
  rw [decode] at loaded
  exact retire_of_fetchDecode _ _ _ _ _ _ entry.pc loaded effect atNext

theorem stagePC (s : RAMMachine) (base : Address) (site width : Nat)
    (pc : s.regs.get? .PC = some (sitePC base site)) :
    (sequential s base site width).regs.get? .PC = some (sitePC base site) :=
  (read_put_other _ _ _ _ (by decide)).trans pc

theorem stageNext (s : RAMMachine) (base : Address) (site width : Nat) :
    (sequential s base site width).regs.get? .nextPC = some (sitePC base site + BitVec.ofNat 64 width) :=
  read_put _ _ _

theorem addiStep {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site : Nat}
    (entry : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 12)
    (src dst : regidx) (got : expandedAt site = some (2, .ITYPE (imm, src, dst, .ADDI)))
    (x : Address) (t : RAMMachine)
    (read : (rX_bits src).run (sequential s base site 2) = .ok x (sequential s base site 2))
    (write : (wX_bits dst (x + sign_extend imm)).run (sequential s base site 2) = .ok () t)
    (next : t.regs.get? .nextPC = some (sitePC base site + 2)) :
    retire.run s = .ok true (put t .PC (sitePC base site + 2)) := by
  refine retireSite here entry got ?_ next
  change (execute_ITYPE imm src dst .ADDI).run _ = _
  simp only [execute_ITYPE, run_bind, read, run_pure]
  erw [write]
  rfl

theorem branchLTStep {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site : Nat}
    (entry : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 13)
    (lhs rhs : regidx) (got : expandedAt site = some (4, .BTYPE (imm, rhs, lhs, .BLTU)))
    (x y : Address)
    (left : (rX_bits lhs).run (sequential s base site 4) = .ok x (sequential s base site 4))
    (right : (rX_bits rhs).run (sequential s base site 4) = .ok y (sequential s base site 4))
    (aligned : Sail.BitVec.access (sitePC base site + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (sequential s base site 4) =
      .ok true (sequential s base site 4)) :
    let stage := sequential s base site 4
    let target := sitePC base site + sign_extend (m := 64) imm
    let t := if x.toNat < y.toNat then put stage .nextPC target else stage
    let next := if x.toNat < y.toNat then target else sitePC base site + 4
    retire.run s = .ok true (put t .PC next) := by
  dsimp only
  refine retireSite here entry got ?_ ?_
  · exact branchLT (sequential s base site 4) _ imm lhs rhs x y (stagePC _ _ _ _ entry.pc)
      left right aligned compressed
  · split <;> first | exact read_put _ _ _ | exact stageNext _ _ _ _

theorem branchEQStep {mapping : LinuxMapping} {base : Address} {s : RAMMachine}
    (entry : Ready mapping base s 10) (count : Address)
    (left : (rX_bits (r 13)).run (sequential s base 10 2) = .ok count (sequential s base 10 2))
    (compressed : (currentlyEnabled .Ext_Zca).run (sequential s base 10 2) =
      .ok true (sequential s base 10 2)) :
    let stage := sequential s base 10 2
    let target := sitePC base 10 + 24
    let t := if count = 0 then put stage .nextPC target else stage
    let next := if count = 0 then target else sitePC base 10 + 2
    retire.run s = .ok true (put t .PC next) := by
  dsimp only
  refine retireSite (by decide : 10 ∈ sites) entry (rfl : expandedAt 10 =
    some (2, .BTYPE (24, r 0, r 13, .BEQ))) ?_ ?_
  · exact branchEQ (sequential s base 10 2) _ 24 (r 13) (r 0) count 0
      (stagePC _ _ _ _ entry.pc) left rfl (align_delta _ _ entry.aligned (by decide)) compressed
  · split <;> first | exact read_put _ _ _ | exact stageNext _ _ _ _

theorem returnStep {mapping : LinuxMapping} {base : Address} {s : RAMMachine}
    (entry : Ready mapping base s 38) (target : Address)
    (link : (sequential s base 38 2).regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (sequential s base 38 2) =
      .ok true (sequential s base 38 2))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (sequential s base 38 2) =
      .ok false (sequential s base 38 2)) :
    retire.run s = .ok true (put (put (sequential s base 38 2) .nextPC target) .PC target) := by
  refine retireSite (by decide : 38 ∈ sites) entry (rfl : expandedAt 38 =
    some (2, .JALR (0, r 1, r 0))) ?_ (read_put _ _ _)
  exact run_link_return _ _ _ link (stageNext _ _ _ _) aligned compressed landing

theorem loadStep {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {site width : Nat}
    (entry : Ready mapping base s site) (here : site ∈ sites) (imm : BitVec 12)
    (src dst : regidx) (got : expandedAt site = some (width, .LOAD (imm, src, dst, false, 8)))
    (pointer off : Address) (immSign : sign_extend imm = off)
    (source : (rX_bits src).run (sequential s base site width) = .ok pointer (sequential s base site width))
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run
      (sequential s base site width) = .ok (.Virtaddr (pointer + off)) (sequential s base site width))
    (flags : ∃ status mode,
      (sequential s base site width).regs.get? .mstatus = some status ∧
      _get_Mstatus_MPRV status = 0#1 ∧
      (sequential s base site width).regs.get? .cur_privilege = some .User ∧
      (translationMode .User).run (sequential s base site width) = .ok mode (sequential s base site width))
    (ram : OrdinaryRead mapping (sequential s base site width) (pointer + off) 8 (.Load .Data))
    (aligned : (pointer + off).toNat % 8 = 0) (t : RAMMachine)
    (write : (wX_bits dst (mappedBytes mapping (pointer + off) 8)).run
      (sequential s base site width) = .ok () t)
    (next : t.regs.get? .nextPC = some (sitePC base site + BitVec.ofNat 64 width)) :
    retire.run s = .ok true (put t .PC (sitePC base site + BitVec.ofNat 64 width)) := by
  refine retireSite here entry got ?_ next
  change (execute_LOAD imm src dst false 8).run _ = _
  rw [readWord mapping _ pointer imm off src dst immSign source unmasked flags ram aligned,
    run_bind, write]
  rfl

theorem storeStep {mapping : LinuxMapping} {base : Address} {s : RAMMachine}
    (entry : Ready mapping base s 34) (pointer physical value : Address)
    (rp : (rX_bits (r 12)).run (sequential s base 34 2) = .ok pointer (sequential s base 34 2))
    (rd : (rX_bits (r 11)).run (sequential s base 34 2) = .ok value (sequential s base 34 2))
    (ram : OrdinaryWordWrite (sequential s base 34 2) pointer physical)
    (aligned : pointer.toNat % 8 = 0) :
    retire.run s = .ok true
      (put (patchWord (sequential s base 34 2) physical value) .PC (sitePC base 34 + 2)) := by
  refine retireSite (by decide : 34 ∈ sites) entry (rfl : expandedAt 34 =
    some (2, .STORE (0, r 11, r 12, 8))) ?_ ?_
  · exact storeWord _ pointer physical value (r 12) (r 11) rp rd ram aligned
  · exact stageNext _ _ _ _

end Quic.CrxTouches.RISCV64
