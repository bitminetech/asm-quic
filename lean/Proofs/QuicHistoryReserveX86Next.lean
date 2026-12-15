import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Found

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

theorem nextSlot {i : Nat} (hi : i < c.d.a.ring.length) (skip : qualified c.d.a.ring[i] = false)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    Reaches c s (.ringNext i) (.ring (i+1)) c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := ringGate hi h
  rw [if_neg (by rw [skip];decide)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := regs
  let x := b.regs.r10 + 128
  let a := {b with regs := {b.regs with r10 := x}, flags := Flags.add .q b.regs.r10 128 b.flags, rip := b.rip+7}
  let q := {a with flags := Flags.sub .q a.regs.r10 a.regs.r12 a.flags, rip := a.rip+3}
  let v := Offset c.d.b.state (c.d.key.g.slot (i+1))
  let u := {q with regs := {q.regs with r10 := v}, rip := q.rip+4}
  let z := {u with regs := {u.regs with r11 := u.regs.r11-1}, flags := Flags.dec .q u.regs.r11 u.flags, rip := u.rip+3}
  have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
  have pb := hb.2
  have p1 : Route c b [cpu c.d.key 169 7 none none] a := by
    refine tick (i := 44) (op := ⟨.bin .add .q (.reg .r10) (.imm 128),7⟩)
      (by decide) pb hb.1.live hb.1.code.caller rfl ?_ ?_ ?_
    · change (b.rip,7,none,none) = (_ : Access)
      rw [pb];rfl
    · simp [Safe]
    · have live : b.ms = none := hb.1.live
      simp [a,x,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pa : a.rip = Offset c.d.b.entry 176 := by
    change b.rip + 7 = _;rw [pb];exact offPlus _ 169 7
  have p2 : Route c a [cpu c.d.key 176 3 none none] q := by
    refine tick (i := 45) (op := ⟨.bin .cmp .q (.reg .r10) (.reg .r12),3⟩)
      (by decide) pa hb.1.live hb.1.code.caller rfl ?_ ?_ ?_
    · change (a.rip,3,none,none) = (_ : Access)
      rw [pa];rfl
    · simp [Safe]
    · have live : a.ms = none := hb.1.live
      simp [q,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pq : q.rip = Offset c.d.b.entry 179 := by
    change a.rip + 3 = _;rw [pa];exact offPlus _ 176 3
  have p3 : Route c q [cpu c.d.key 179 4 none none] u := by
    refine tick (i := 46) (op := ⟨.cmov .e .q .r10 (.reg .r8),4⟩)
      (by decide) pq hb.1.live hb.1.code.caller rfl ?_ ?_ ?_
    · change (q.rip,4,none,none) = (_ : Access)
      rw [pq];rfl
    · simp [Safe]
    · have live : q.ms = none := hb.1.live
      have eq : (if Cc.eval .e q.flags then q.regs.r8 else q.regs.r10) = v := by
        change (if Cc.eval .e (Flags.sub .q (b.regs.r10+128) b.regs.r12 a.flags) then b.regs.r8 else b.regs.r10 + 128) = _
        simp only [cmpFlag,ptr,r₃,base,slotWrap c.d hi]
        exact slotStep c.d hi
      simp [u,eq,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pu : u.rip = Offset c.d.b.entry 183 := by
    change q.rip + 4 = _;rw [pq];exact offPlus _ 179 4
  have p4 : Route c u [cpu c.d.key 183 3 none none] z := by
    refine tick (i := 47) (op := ⟨.un .dec .q (.reg .r11),3⟩)
      (by decide) pu hb.1.live hb.1.code.caller rfl ?_ ?_ ?_
    · change (u.rip,3,none,none) = (_ : Access)
      rw [pu];rfl
    · simp [Safe]
    · have live : u.ms = none := hb.1.live
      simp [z,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pz : z.rip = Offset c.d.b.entry 186 := by
    change u.rip + 3 = _;rw [pu];exact offPlus _ 183 3
  have hz : At c c.d.a.readByte 186 z :=
    ⟨⟨hb.1.view,hb.1.code,hb.1.frame,hb.1.live,hb.1.sp,hb.1.ambient⟩,pz⟩
  obtain ⟨last,ht⟩ := jumpAt (yes := 142) (-46) hz 48 (by decide) rfl rfl
    (by unfold Offset;bv_omega) (by decide)
  let t := {z with rip := Offset c.d.b.entry 142}
  have path : Route c s (events os c.d.key (.ringNext i)) t :=
    .append first (p1.cons (p2.cons (p3.cons (p4.cons last))))
  have dec : b.regs.r11 - 1 = BitVec.ofNat 64 (c.d.key.g.ring.length - (i+1)) := by
    rw [cnt];exact slotDec c.d hi
  exact finishBlock (t := t) ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆,base,rfl,dec,src⟩ path trivial

end Quic.HistoryReserve.X86_64
