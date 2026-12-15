import Proofs.QuicDropSpaceRecordsX86Safe
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

structure Header (c : Call os) (m : Mem) : Prop where
  records : m.readSize .q (connection c.key+2192) = w c.a.r.records
  capacity : m.readSize .q (connection c.key+2200) = w c.a.r.capacity
  head : m.readSize .q (connection c.key+2208) = w c.a.r.head
  count : m.readSize .q (connection c.key+2216) = w c.a.r.count

theorem Context.geometry (h : Context c d 6 m) (hr : ring d c.a.q = c.a.r) : Header c m := by
  have parts : readWord d (c.a.q.connection+2192) = c.a.r.records ∧
      readWord d (c.a.q.connection+2200) = c.a.r.capacity ∧
      readWord d (c.a.q.connection+2208) = c.a.r.head ∧
      readWord d (c.a.q.connection+2216) = c.a.r.count := by
    have ηr : c.a.r = Ring.mk c.a.r.records c.a.r.capacity c.a.r.head c.a.r.count := rfl
    unfold ring at hr
    exact Ring.mk.inj (hr.trans ηr)
  exact ⟨(h.header (i := 2192) (by decide)).trans (congrArg w parts.1),
    (h.header (i := 2200) (by decide)).trans (congrArg w parts.2.1),
    (h.header (i := 2208) (by decide)).trans (congrArg w parts.2.2.1),
    (h.header (i := 2216) (by decide)).trans (congrArg w parts.2.2.2)⟩


theorem cmpB (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

theorem cmpAE (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (¬ a.toNat < b.toNat) := by
  change (!(Cc.eval .b (Flags.sub .q a b f))) = _
  rw [cmpB,decide_not]

theorem cmpNE (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, ← BitVec.toNat_inj]
  bv_omega


theorem testWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+30) (bx : s.regs.rbx = connection k) :
    walk k (guardRows k) s (along k (guardRows k) s) := by
  simp (config := {decide := true}) [guardRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,bx]

theorem tested (h : Ready c i d s) (hr : ring d c.a.q = c.a.r) (hi : i ≤ c.a.r.count) :
    ∃ t, Route c.a.b.base s (events (guardRows c.key)) t ∧ Loop c i d t ∧
      t.rip = c.a.b.base + (if c.a.r.count ≤ i then 163 else 39) := by
  let t := along c.key (guardRows c.key) s
  have path := testWalk c.key s h.pc h.rbx
  obtain ⟨run,next⟩ := h.toLoop.go path (guardSafe c) rfl rfl rfl rfl rfl rfl
  refine ⟨t,run,next,?_⟩
  change (if Cc.eval .ae (Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx+2216)) s.flags)
    then c.a.b.base+163 else c.a.b.base+39) = _
  have count := c.valid.small.2.2
  rw [h.rbx,(h.mem.geometry hr).count,h.idx,cmpAE,wn count,wn (n := i) (by omega)]
  by_cases le : c.a.r.count ≤ i <;> simp [le]

end Quic.DropSpaceRecords.X86_64
