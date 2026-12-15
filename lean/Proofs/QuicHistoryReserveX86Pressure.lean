import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Descriptor

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

local instance (a : Input) : Decidable (pressure a) := by unfold pressure;infer_instance

theorem checkRoom (h : Invariant c .bounded c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if ¬ pressure c.d.a then 444 else 112) t ∧
      Registers c t .pressure ∧ Route c s (events os c.d.key .trailer) t := by
  obtain ⟨a,ha,ra,first⟩ := pointers h
  obtain ⟨b,hb,regs,rax,read⟩ := readDescriptor ha ra
  obtain ⟨state,slots,ptr,old,cap,len,conn,sent⟩ := regs
  obtain ⟨p,hp⟩ := loadLocal .rcx 0 4 (by decide) hb 25 (by decide) rfl rfl rfl
  let q := {b with regs := b.regs.set .rcx (localWord c b 0), rip := Offset c.d.b.entry 100}
  let z := {q with regs := {q.regs with rcx := q.regs.rcx-q.regs.rax}, flags := Flags.sub .q q.regs.rcx q.regs.rax q.flags, rip := q.rip+3}
  let u := {z with flags := Flags.sub .q z.regs.rbx z.regs.rcx z.flags, rip := z.rip+3}
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have sub : Route c q [cpu c.d.key 100 3 none none] z := by
    refine tick (i := 26) (op := ⟨.bin .sub .q (.reg .rcx) (.reg .rax),3⟩)
      (by decide) rfl hp.1.live hp.1.code.caller rfl rfl ?_ ?_
    · simp [Safe]
    · have live : q.ms = none := hp.1.live
      simp [z,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.subResult]
  have pz : z.rip = Offset c.d.b.entry 103 := offPlus _ 100 3
  have cmp : Route c z [cpu c.d.key 103 3 none none] u := by
    refine tick (i := 27) (op := ⟨.bin .cmp .q (.reg .rbx) (.reg .rcx),3⟩)
      (by decide) pz hp.1.live hp.1.code.caller rfl ?_ ?_ ?_
    · change (z.rip,3,none,none) = (_ : Access)
      rw [pz];rfl
    · simp [Safe]
    · have live : z.ms = none := hp.1.live
      simp [u,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,mask]
  have hu : At c c.d.a.readByte 106 u := by
    refine ⟨⟨hb.1.view,hb.1.code,hb.1.frame,hb.1.live,hb.1.sp,hb.1.ambient⟩,?_⟩
    change z.rip+3 = _;rw [pz];exact offPlus _ 103 3
  obtain ⟨last,ht⟩ := longJump (yes := 444) .be 332 (¬ pressure c.d.a) hu
    28 (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide) (by
      change Cc.eval .be (Flags.sub .q b.regs.rbx (localWord c b 0 - b.regs.rax) z.flags) = true ↔ _
      rw [belowEqual,slots,cap,rax];exact pressureTest c.d (slotLimit c.data))
  have path := Route.append first (Route.append read (p.cons (sub.cons (cmp.cons last))))
  exact ⟨_,ht,⟨state,slots,ptr,old,cap,len,conn,sent⟩,path⟩

theorem room (fits : ¬ pressure c.d.a)
    (h : Invariant c .bounded c.d.a.readByte s) :
    Reaches c s .trailer .success c.d.a.readByte := by
  obtain ⟨t,ht,_,path⟩ := checkRoom h
  rw [if_pos fits] at ht
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ path trivial

theorem full (tight : pressure c.d.a)
    (h : Invariant c .bounded c.d.a.readByte s) :
    Reaches c s .trailer .pressure c.d.a.readByte := by
  obtain ⟨t,ht,rt,path⟩ := checkRoom h
  rw [if_neg (fun no => no tight)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial

end Quic.HistoryReserve.X86_64
