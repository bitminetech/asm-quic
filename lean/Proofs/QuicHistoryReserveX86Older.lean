import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86ScanTime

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

theorem update218 {data : Bytes} (h : At c data 218 s) :
    let z := localWord c s 16
    let t := {spill c s (8+16) (z+24) with flags := Flags.add .q z 24 s.flags, rip := Offset c.d.b.entry 224}
    let access := some (Offset (frame c.d.b).base 24,8)
    Route c s [cpu c.d.key 218 6 access access] t ∧ At c data 224 t := by
  have f := localSlot os (i := 16) (by decide) (by decide)
  have adj : Offset (frame c.d.b).base 24 = Offset (fp c.d.b) 16 := by
    simp only [Offset,frame,fp];bv_omega
  have ready := h.1.spilled f (localWord c s 16+24)
  dsimp only
  rw [adj]
  refine ⟨tick (i := 56) (op := ⟨.bin .add .q (.mem {base := some .rsp,disp := 16}) (.imm 24),6⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨fun _ z => by cases z;exact Or.inr (Or.inr (localSafe c (by decide))),
      fun _ z => by cases z;rw [localEq];exact Or.inr (spillSafe c f)⟩
  · have inc : s.rip + 6#64 = Offset c.d.b.entry 224 := by rw [h.2];exact offPlus _ 218 6
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    unfold spill
    rw [← localEq]
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.readMem,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,
      Size.mask,mask,Ea.addr,Ea.offset,Regs.get,h.1.sp,Flags.addResult,Flags.subResult,
      localWord,inc,Offset]

theorem update224 {data : Bytes} (h : At c data 224 s) :
    let z := localWord c s 8
    let t := {spill c s (8+8) (z-1) with flags := Flags.dec .q z s.flags, rip := Offset c.d.b.entry 229}
    let access := some (Offset (frame c.d.b).base 16,8)
    Route c s [cpu c.d.key 224 5 access access] t ∧ At c data 229 t := by
  have f := localSlot os (i := 8) (by decide) (by decide)
  have adj : Offset (frame c.d.b).base 16 = Offset (fp c.d.b) 8 := by
    simp only [Offset,frame,fp];bv_omega
  have ready := h.1.spilled f (localWord c s 8-1)
  dsimp only
  rw [adj]
  refine ⟨tick (i := 57) (op := ⟨.un .dec .q (.mem {base := some .rsp,disp := 8}),5⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨fun _ z => by cases z;exact Or.inr (Or.inr (localSafe c (by decide))),
      fun _ z => by cases z;rw [localEq];exact Or.inr (spillSafe c f)⟩
  · have inc : s.rip + 5#64 = Offset c.d.b.entry 229 := by rw [h.2];exact offPlus _ 224 5
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    unfold spill
    rw [← localEq]
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.readMem,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,
      Size.mask,mask,Ea.addr,Ea.offset,Regs.get,h.1.sp,Flags.addResult,Flags.subResult,
      localWord,inc,Offset]

private theorem advanceSource {low i : Nat}
    (hb : At c c.d.a.readByte 218 s) (regs : Registers c s (.history low i)) :
    ∃ a, At c c.d.a.readByte 224 a ∧
      a.regs = s.regs ∧ localWord c a 0 = localWord c s 0 ∧ localWord c a 8 = localWord c s 8 ∧
      localWord c a 16 = Offset c.d.b.state (c.d.key.g.old+24*(i+1)) ∧
      Route c s [cpu c.d.key 218 6 (some (Offset (frame c.d.b).base 24,8))
        (some (Offset (frame c.d.b).base 24,8))] a := by
  obtain ⟨_,_,_,_,_,_,src,_⟩ := regs
  obtain ⟨p,h⟩ := update218 hb
  let v := localWord c s 16 + 24
  have f := localSlot os (i := 16) (by decide) (by decide)
  refine ⟨_,h,rfl,localOther c s v f (i := 0) (by decide) (by unfold Separate;decide),
    localOther c s v f (i := 8) (by decide) (by unfold Separate;decide),?_,p⟩
  refine (localWritten c s 16 v f).trans ?_
  unfold v;rw [src];exact ptrNext _ _ _

private theorem jumpBack {data : Bytes} (h : At c data 229 s) :
    Route c s [cpu c.d.key 229 2 none none] {s with rip := Offset c.d.b.entry 199} := by
  refine tick (i := 58) (op := ⟨.jmp (.rel (-32)),2⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
  · change (s.rip,2,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · have dest : s.rip + 2#64 + 18446744073709551584#64 = Offset c.d.b.entry 199 := by
      rw [h.2];unfold Offset;bv_omega
    have canon : canonical (Offset c.d.b.entry 199) = true := canonicalAt c 199 (by decide)
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,Cpu.setRipChecked,dest,canon]

theorem older {i low : Nat} (hi : i < c.d.a.history.entries.length)
    (before : c.d.a.history.entries[i].time < low) (small : low < 2^64)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    Reaches c s (.older i) (.history low (i+1)) c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := testTime hi small h
  rw [if_neg (Nat.not_le.mpr before)] at hb
  obtain ⟨a,h₁,rs,cap0,cnt0,next,p₁⟩ := advanceSource hb regs
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  obtain ⟨p₂,h₂⟩ := update224 h₁
  let w := localWord c a 8 - 1
  let q := {spill c a (8+8) w with flags := Flags.dec .q (localWord c a 8) a.flags, rip := Offset c.d.b.entry 229}
  let t := {q with rip := Offset c.d.b.entry 199}
  have p₃ := jumpBack h₂
  have g := localSlot os (i := 8) (by decide) (by decide)
  have cap := (localOther c a w g (i := 0) (by decide) (by unfold Separate;decide)).trans (cap0.trans r₅)
  have ptr := (localOther c a w g (i := 16) (by decide) (by unfold Separate;decide)).trans next
  have cnt : localWord c t 8 = BitVec.ofNat 64 (c.d.key.g.times.length-(i+1)) := by
    refine (localWritten c a 8 w g).trans ?_
    unfold w;rw [cnt0,r₆];exact timeNext c.d hi
  have path : Route c s (events os c.d.key (.older i)) t := .append first (p₁.cons (p₂.cons p₃))
  rw [← rs] at r₁ r₂ r₃ r₄ lo
  exact finishBlock (t := t) ⟨⟨h₂.1.view,h₂.1.code,h₂.1.frame,h₂.1.live,h₂.1.sp,h₂.1.ambient⟩,
    rfl,r₁,r₂,r₃,r₄,cap,cnt,ptr,lo⟩ path trivial

end Quic.HistoryReserve.X86_64
