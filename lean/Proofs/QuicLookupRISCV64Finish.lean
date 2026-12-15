import Proofs.QuicLookupRISCV64Setup

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
variable {k : TableKind} {s t : RAMMachine}

open Quic.StreamLoss.RVBody (executeBody Site)
variable {c : Call k}
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Quic.HeapFree.RISCV64 (mappedRead reg)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

theorem loadWord (c : Call k) (st : stable c.g s)
    (imm : BitVec 12) (rs : regidx) (rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g.d.b (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0)
    (dest : (wX_bits rd (mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 8)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨ram,unmasked,_⟩ := c.grants.loads s st _ 8 scope
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.grants.translation s st
  have user := (c.grants.controls s st).2.2.2.1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]


variable (c : Call k) {es : List Obs}

theorem linkAligned : Sail.BitVec.access c.g.d.b.ret 0 = 0#1 := by
  rw [c.g.d.resume,c.g.d.l.callIdentity,c.g.d.call,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  have good : (Linked.sites .linuxRV k).all (fun e =>
      decide (Sail.BitVec.access (atByte (BitVec.ofNat 64 e.pc + 0) 4) 0 = 0#1)) = true := by
    cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp good _ c.g.d.incoming)

def restore (t : RAMMachine) := write c t (pos k 34) .x1 c.g.d.b.ret
def unwind (t : RAMMachine) := write c (restore c t) (pos k 36) .x2 (c.g.d.b.low+16)
def finish (t : RAMMachine) :=
  setReg (setReg (phase c (unwind c t) (pos k 38)) .nextPC c.g.d.b.ret) .PC c.g.d.b.ret
def ending := [ev k c.g.d.b (pos k 32),ev k c.g.d.b (pos k 34),ev k c.g.d.b (pos k 36)]

theorem restoreRun (h : Ran c (launch c) t es) :
    Route c t [ev k c.g.d.b (pos k 32)] (restore c t) ∧ Kept c (restore c t) := by
  obtain ⟨kept,saved,sp⟩ := afterCall c h
  have pc : t.regs.get? .PC = some (c.g.d.b.resume .linuxRV k) := h.effects.2.2.2.2.1
  rw [(destination c).2] at pc
  let q := phase c t (pos k 34)
  have good := kept.phaseAt (pos k 34)
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.b.low q := by
    have got : q.regs.get? .x2 = some c.g.d.b.low := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine ⟨tick (i := pos k 32) (t := setReg q .x1 c.g.d.b.ret) (ix k 12)
    (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide) pc kept.st
    (pos k 34) (by cases k <;> decide +kernel) _ ?_ ?_ (by intro a n bad;cases k <;> cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x1 _ (by simp)).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [sp];rfl
  · intro a n eq
    have eq' : some (c.g.d.b.low+8,8) = some (a,n) := by cases k <;> exact eq
    cases eq';exact (high c).2
  · have effect := loadWord (t := setReg q .x1 c.g.d.b.ret) c good.st 8 _ (.Regidx 1) _ rd
      ⟨.inr rfl,(high c).1.1,.inr (.inr (high c).2)⟩ (high c).1.1 (by
        have same : mappedBytes (mapping c.g q) (c.g.d.b.low+8) 8 = c.g.d.b.ret := saved
        erw [same];rfl)
    cases k <;> exact effect

theorem unwindRun (h : Ran c (launch c) t es) (good : Kept c (restore c t)) :
    Route c (restore c t) [ev k c.g.d.b (pos k 34)] (unwind c t) ∧ Kept c (unwind c t) := by
  let q := phase c (restore c t) (pos k 36)
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.b.low q := by
    have got : q.regs.get? .x2 = some c.g.d.b.low := by
      simp (disch := decide) only [q,restore,write,phase,setReg,read_put_other,(afterCall c h).2.2]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  exact quiet (j := ix k 13) (r := .x2) (op := .C_ADDI (16,.Regidx 2))
    (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide)
    (by cases k <;> decide +kernel) (by cases k <;> rfl) (by intro a b;cases k <;> rfl)
    (by simp [scratch]) (read_put _ _ _) good (add_immediate 16 (.Regidx 2) (.Regidx 2) _ rd rfl)

theorem exitRun (h : Ran c (launch c) t es) :
    Route c t (ending c) (finish c t) ∧ ABI c (finish c t) := by
  obtain ⟨a,f⟩ := restoreRun c h
  obtain ⟨b,g⟩ := unwindRun c h f
  let q := phase c (unwind c t) (pos k 38)
  have good := g.phaseAt (pos k 38)
  have link : q.regs.get? .x1 = some c.g.d.b.ret := by
    simp (disch := decide) only [q,unwind,restore,write,phase,setReg,read_put_other,read_put]
  have last : Route c (unwind c t) [ev k c.g.d.b (pos k 36)] (finish c t) := by
    refine tick (i := pos k 36) (t := setReg q .nextPC c.g.d.b.ret) (ix k 14)
      (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide) (read_put _ _ _) g.st
      (pos k 38) (by cases k <;> decide +kernel) _ (by cases k <;> rfl)
      (by intro a n bad;cases k <;> cases bad) (by intro a n bad;cases k <;> cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    have effect := run_link_return q _ (atByte c.g.d.b.entry (pos k 38)) link (read_put _ _ _)
      (linkAligned c) zca lpad
    cases k <;> exact effect
  refine ⟨.append (.append a b) last,read_put _ _ _,?_⟩
  intro r no
  by_cases ra : r = .x1
  · subst r
    simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,read_put,c.grants.link]
  by_cases sp : r = .x2
  · subst r
    simp (disch := decide) only [finish,unwind,write,phase,setReg,read_put_other,read_put,c.grants.sp]
  exact ((good.set .nextPC c.g.d.b.ret (by simp [scratch])).set .PC c.g.d.b.ret
    (by simp [scratch])).regs r no ra sp

theorem total (k : TableKind) : Total (model k) := by
  intro arg
  let c : Call k := arg
  have ready := admit c (launched c)
  obtain ⟨t,xs,h⟩ := invoke ready
  obtain ⟨path,abi⟩ := exitRun c h
  have whole : Route c c.g.s (trace k c.g.d.b xs) (finish c t) := by
    have combined := (((setupRun c).1).append h.path).append path
    cases k <;> exact combined
  refine ⟨finish c t,trace k c.g.d.b xs,⟨whole.first,abi.1⟩,whole,⟨xs,h.nested,rfl⟩,
    ?_,abi,(afterCall c h).1.outside,?_,?_⟩
  · have small := h.small
    have bounds : ∀ (kk : TableKind) (b : Buffers), (trace kk b xs).length ≤ limit .linuxRV kk := by
      intro kk b
      cases kk <;> simp [trace,limit,Linked.offsets,Linked.branch,Slot.Registered.retireSites] <;> omega
    exact bounds _ _
  · change (finish c t).regs.get? .x10 = some 0
    simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,h.effects.2.2.2.1]
  · intro i hi
    change t.mem[(c.g.physical (atByte c.g.d.b.output i)).toNat]? =
      some (((c.g.d.v.answer) >>> (8 * i)).setWidth 8)
    rw [c.grants.writeLinear _ (dst c) i hi,ready.agrees.answer]
    exact h.bytes.1 i hi

theorem equal (k : TableKind) : Quic.Baseline.Equal (requirements (model k)) :=
  baseline _ Slot.RISCV64.equal (total k)

end Quic.Lookup.RVBody
