import Proofs.QuicShellCloseRISCV64Fetch

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r ReadGrant read9 read10 read18 read19 write9 write10 write18
  write19 add_immediate executeLoad run_store_word alignedOffset wordRegs)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u v : RAMMachine}

theorem grantRead {key : Key} {initial : RAMMachine} {p off value : Address}
    (e : Loaded c l key initial) (f : Stable c initial s) (reg : regidx)
    (src : (rX_bits reg).run s = .ok p s)
    (g : ReadGrant s (p + off) value) (align : (p + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s := by
  obtain ⟨mapping, access, eq⟩ := g.access
  obtain ⟨bits,status,mp⟩ := g.mstatus
  obtain ⟨mode,trans⟩ := g.mode
  rw [← eq]
  exact registerWordRead reg src g.unmasked bits mode status mp
    ((f.controls .cur_privilege (by decide)).trans e.privilege) trans access align


theorem moveCtx (t : RAMMachine) (x : Word) (h : t.regs.get? .x10 = some x) :
    (executeSite (.C_MV (r 9,r 10))).run t = .ok (.Retire_Success ()) (put t .x9 x) := by
  change (execute_RTYPE (r 10) (r 0) (r 9) .ADD).run t = _
  have zero : (rX_bits (r 0)).run t = .ok (0#64) t := rfl
  simp only [execute_RTYPE,run_bind,zero,read10 t _ h,BitVec.zero_add,write9,run_pure]
  rfl

theorem setNumber (t : RAMMachine) :
    (executeSite (.ITYPE (57,r 0,r 17,.ADDI))).run t =
      .ok (.Retire_Success ()) (put t .x17 (57#64)) := by
  exact add_immediate 57 (r 0) (r 17) 0 rfl rfl

theorem cursor (t : RAMMachine) (x : Word) (h : t.regs.get? .x9 = some x) :
    (executeSite (.ITYPE (16,r 9,r 19,.ADDI))).run t =
      .ok (.Retire_Success ()) (put t .x19 (x+16)) :=
  add_immediate 16 _ _ x (read9 t x h) (write19 t _)

theorem bump (t : RAMMachine) (x : Word) (h : t.regs.get? .x19 = some x) :
    (executeSite (.ITYPE (40,r 19,r 19,.ADDI))).run t =
      .ok (.Retire_Success ()) (put t .x19 (x+40)) :=
  add_immediate 40 _ _ x (read19 t x h) (write19 t _)

theorem decrement (t : RAMMachine) (x : Word) (h : t.regs.get? .x18 = some x) :
    (executeSite (.C_ADDI (-1,r 18))).run t =
      .ok (.Retire_Success ()) (put t .x18 (x-1)) := by
  rw [BitVec.sub_eq_add_neg]
  exact add_immediate (-1) _ _ x (read18 t x h) (write18 t _)

theorem loadCount (e : Loaded c l p s) (h : Stable c s t) (ctx : t.regs.get? .x9 = some p.ctx) :
    (executeSite (.LOAD (8,r 9,r 18,false,8))).run t =
      .ok (.Retire_Success ()) (put t .x18 (word t (c.physical 8))) := by
  apply executeLoad _ _ (r 9) (r 18) 8 _ _ (write18 t _)
  exact grantRead e h _ (read9 _ _ ctx) (e.contextRead _ h 8 (by unfold AlignedWord;decide))
    (alignedOffset _ 8 e.geometry.aligned (by decide))

theorem loadFD (e : Loaded c l p s) (h : Stable c s t) (i : Nat) (hi : i < 4)
    (ptr : t.regs.get? .x19 = some (p.slot i)) :
    (executeSite (.LOAD (0,r 19,r 10,false,8))).run t =
      .ok (.Retire_Success ()) (put t .x10 (word t (c.physical (16 + 40 * i)))) := by
  apply executeLoad _ _ (r 19) (r 10) 0 _ _ (write10 t _)
  apply grantRead e h _ (read19 _ _ ptr)
  · rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero]
    exact e.contextRead _ h _ (by unfold AlignedWord;omega)
  · rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero]
    exact alignedOffset _ _ e.geometry.aligned (by omega)

theorem storeCount (e : Loaded c l p s) (h : Stable c s t) (ctx : t.regs.get? .x9 = some p.ctx) :
    (executeSite (.STORE (8,r 0,r 9,8))).run t =
      .ok (.Retire_Success ()) (patchWord t (c.physical 8) 0) :=
  run_store_word (r 0) 8 (e.contextWrite t h 8 (.inl rfl))
    (alignedOffset _ 8 e.geometry.aligned (by decide)) _ (read9 _ _ ctx) rfl rfl

theorem storeReport (e : Loaded c l p s) (h : Stable c s t) (i : Nat) (hi : i < 4)
    (ptr : t.regs.get? .x19 = some (p.slot i)) (x : Word) (ret : t.regs.get? .x10 = some x) :
    (executeSite (.STORE (8,r 10,r 19,8))).run t =
      .ok (.Retire_Success ()) (patchWord t (c.physical (24 + 40 * i)) x) := by
  apply run_store_word (r 10) 8 (e.contextWrite t h _ (.inr ⟨i,hi,rfl⟩))
    (alignedOffset _ _ e.geometry.aligned (by omega)) _ (read19 _ _ ptr) _ (read10 _ _ ret)
  change plus p.ctx (16 + 40 * i) + BitVec.ofNat 64 8 = _
  rw [advancePC,show 16 + 40 * i + 8 = 24 + 40 * i by omega]


theorem branchBEQ (s : RAMMachine) (pc : Address) (imm : BitVec 13) (x : Word)
    (atPC : s.regs.get? .PC = some pc) (count : s.regs.get? .x18 = some x)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r 0) (r 18) .BEQ).run s =
      .ok (.Retire_Success ()) (if x = 0#64 then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  simp only [execute_BTYPE,run_bind,read18 s x count,zero,run_pure]
  by_cases hx : x = 0#64 <;> simp [hx,run_read s .PC pc atPC,jump,RETIRE_SUCCESS]

theorem branchBNE (s : RAMMachine) (pc : Address) (imm : BitVec 13) (x : Word)
    (atPC : s.regs.get? .PC = some pc) (count : s.regs.get? .x18 = some x)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r 0) (r 18) .BNE).run s =
      .ok (.Retire_Success ()) (if x ≠ 0#64 then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  simp only [execute_BTYPE,run_bind,read18 s x count,zero,run_pure]
  by_cases hx : x = 0#64 <;> simp [hx,run_read s .PC pc atPC,jump,RETIRE_SUCCESS]

end Quic.ShellClose.RISCV64
