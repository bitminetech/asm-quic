import Proofs.QuicDropSpaceRecordsX86Steps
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

open Registered (liveMask spaceMask spaceBound)

structure Seen (c : Call os) (i : Nat) (d : Bytes) (s : Cpu) : Prop extends Loop c (i+1) d s where
  loc : s.regs.rax+16 = atInfo c.key i
  row : s.regs.r13 = w (info d c.a.r i)

theorem liveFlag (x : Nat) (u : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q (w x &&& 0x1000000) u f) = !(live x) := by
  rw [← liveMask]
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,bne]

theorem observeRow (h : Loop c i d s) (hi : i < c.a.r.count)
    (pc : s.rip = c.a.b.base+65) (slot : s.mem.readSize .q (out c.key) = w (position c.a.r i)) :
    ∃ t, Route c.a.b.base s (events (probeRows c.key i)) t ∧ Seen c i d t ∧
      t.rip = c.a.b.base + (if live (info d c.a.r i) then 89 else 30) := by
  let t := along c.key (probeRows c.key i) s
  have path := probeWalk c.key s pc i h.sp slot h.r15
  obtain ⟨run,ok,stable⟩ := h.toLive.go path (probeSafe c i)
  have outp : s.regs.rsp+40 = out c.key := by rw [h.sp];simp [out,BitVec.add_assoc]
  have pos : s.mem.readSize .q (s.regs.rsp+40)+s.regs.r15+16 = atInfo c.key i := by
    rw [outp,slot,h.r15];exact infoAddr c.key i
  have val : s.mem.readSize .q (s.mem.readSize .q (s.regs.rsp+40)+s.regs.r15+16) =
      w (info d c.a.r i) := by
    rw [pos];exact h.mem.load (c.valid.info hi)
  have next : t.regs.r12 = w (i+1) := by
    change s.regs.r12+1 = _
    rw [h.idx];exact (BitVec.ofNat_add _ _).symm
  refine ⟨t,run,⟨⟨⟨⟨h.mem,ok,stable,h.sp⟩,h.rbx,h.rbp,h.r15⟩,next⟩,pos,val⟩,?_⟩
  have flag : ∀ (u : Bool) (f : Flags), (if Cc.eval .e (Flags.logic .q
      (s.mem.readSize .q (s.mem.readSize .q (s.regs.rsp+40)+s.regs.r15+16) &&& 0x1000000) u f)
      then c.a.b.base+30 else c.a.b.base+89) =
      c.a.b.base + (if live (info d c.a.r i) then 89 else 30) := by
    intro u f
    rw [val,liveFlag]
    cases live (info d c.a.r i) <;> rfl
  exact flag s.undefBit.1 (Flags.inc .q s.regs.r12 s.flags)

theorem compareSpace (h : Seen c i d s) (pc : s.rip = c.a.b.base+89) :
    ∃ t, Route c.a.b.base s (events (selectRows c.key)) t ∧ Seen c i d t ∧
      t.rip = c.a.b.base + (if packetSpace (info d c.a.r i) = c.a.q.space then 107 else 30) := by
  let t := along c.key (selectRows c.key) s
  obtain ⟨run,next⟩ := h.toLoop.go (selectWalk c.key s pc) (selectSafe c) rfl rfl rfl rfl rfl rfl
  refine ⟨t,run,⟨next,h.loc,h.row⟩,?_⟩
  let y := shr {s with regs := s.regs.set .rcx s.regs.r13} 16
  let f := (logic y .d (y.regs.rcx &&& 255)).flags
  change (if Cc.eval .ne (Flags.sub .q ((s.regs.r13 >>> (16 : Nat)) &&& 255#64) s.regs.rbp f)
    then c.a.b.base+30 else c.a.b.base+107) = _
  have small := c.valid.layout.spaceBound
  rw [cmpNE,h.row,h.rbp,spaceMask (n := info d c.a.r i) (readBound _ _),wn (spaceBound _),wn (n := c.a.q.space) (by omega)]
  by_cases eq : packetSpace (info d c.a.r i) = c.a.q.space <;> simp [eq]


end Quic.DropSpaceRecords.X86_64
