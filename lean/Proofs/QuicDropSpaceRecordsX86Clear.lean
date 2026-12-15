import Proofs.QuicDropSpaceRecordsX86Probe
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

open Registered (retireMask flightMask)

theorem flightFlag (x : Nat) (u : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .b ((w x >>> (24 : Nat)) &&& 4#64) u f) = !(inFlight x) := by
  rw [← flightMask]
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,BitVec.and_assoc]

theorem clearRecord (h : Seen c i d s) (pc : s.rip = c.a.b.base+107) (hi : i < c.a.r.count)
    (isLive : live (info d c.a.r i) = true) :
    ∃ t, Route c.a.b.base s (events (clearRows c.key i)) t ∧
      Loop c (i+1) (writeWord d (c.a.r.infoOffset i) (retire (info d c.a.r i))) t ∧
      t.regs.r13 = w (info d c.a.r i) ∧
      t.rip = c.a.b.base + (if inFlight (info d c.a.r i) then 133 else 30) := by
  let t := along c.key (clearRows c.key i) s
  have path := clearWalk c.key s pc i h.loc
  obtain ⟨run,ok,st⟩ := h.toLive.go path (clearSafe c hi)
  have bound : info d c.a.r i < 2^64 := readBound _ _
  have small : retire (info d c.a.r i) < 2^64 := by unfold retire;omega
  have ctx : Context c (writeWord d (c.a.r.infoOffset i) (retire (info d c.a.r i))) 6 t.mem := by
    change Context _ _ _ (s.mem.writeSize .q (s.regs.rax+16) (s.regs.r13 &&& 0xfffffffffeffffff#64))
    rw [h.loc,h.row,retireMask bound isLive]
    exact h.mem.store (c.valid.info hi) small
  refine ⟨t,run,⟨⟨⟨ctx,ok,st,h.sp⟩,h.rbx,h.rbp,h.r15⟩,h.idx⟩,h.row,?_⟩
  have flag : ∀ (u : Bool) (f : Flags), (if Cc.eval .e (Flags.logic .b
      ((s.regs.r13 >>> (24 : Nat)) &&& 4#64) u f)
      then c.a.b.base+30 else c.a.b.base+133) =
      c.a.b.base + (if inFlight (info d c.a.r i) then 133 else 30) := by
    intro u f
    rw [h.row,flightFlag]
    cases inFlight (info d c.a.r i) <;> rfl
  let y := logic s .q (s.regs.r13 &&& 0xfffffffffeffffff)
  let z := shr {y with regs := y.regs.set .rcx s.regs.r13} 24
  exact flag z.undefBit.1 z.flags


end Quic.DropSpaceRecords.X86_64
