import Proofs.QuicHistoryReserveRing
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Older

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

theorem jumpAt {data : Bytes} {j yes : Nat} (o : Address) (h : At c data j s)
    (idx : Nat) (hj : idx < encodings.length) (pc : off ⟨idx,hj⟩ = j)
    (dec : inst ⟨idx,hj⟩ = ⟨.jmp (.rel o),2⟩)
    (target : Offset c.d.b.entry j + 2#64 + o = Offset c.d.b.entry yes) (valid : yes < 468) :
    let t := {s with rip := Offset c.d.b.entry yes}
    Route c s [cpu c.d.key j 2 none none] t ∧ At c data yes t := by
  subst j
  refine ⟨tick hj h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,2,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · have canon : canonical (Offset c.d.b.entry yes) = true := canonicalAt c yes valid
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,Cpu.setRipChecked,h.2,target,canon]

def ringTest (k : Public) := [cpu k 142 3 none none,cpu k 145 2 none none]

theorem testRing {i : Nat} (hi : i ≤ c.d.a.ring.length)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if i = c.d.a.ring.length then 188 else 147) t ∧
      Registers c t (.ring i) ∧ Route c s (ringTest c.d.key) t := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := h
  let b := {s.undefBit.2 with flags := Flags.logic .q s.regs.r11 s.undefBit.1 s.undefBit.2.flags, rip := s.rip+3}
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have mid : Route c s [cpu c.d.key 142 3 none none] b := by
    refine tick (i := 35) (op := ⟨.bin .test .q (.reg .r11) (.reg .r11),3⟩)
      (by decide) pc ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (s.rip,3,none,none) = (_ : Access)
      rw [pc];rfl
    · simp [Safe]
    · have live : s.ms = none := ready.live
      simp [b,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,mask,Cpu.undefBit]
  have flag : Cc.eval .e b.flags = true ↔ i = c.d.a.ring.length := by
    have z : Cc.eval .e b.flags = (s.regs.r11 == 0) := by
      simp [b,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    rw [z,beq_iff_eq,cnt,noSlots c.d hi]
  have pb : b.rip = Offset c.d.b.entry 145 := by
    change s.rip + 3 = _
    rw [show s.rip = Offset c.d.b.entry 142 from pc]
    unfold Offset;bv_omega
  let pos := if i = c.d.a.ring.length then 188 else 147
  let t := {b with rip := Offset c.d.b.entry pos}
  have last : Route c b [cpu c.d.key 145 2 none none] t := by
    refine tick (i := 36) (op := ⟨.jcc .e 41,2⟩) (by decide) pb ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (b.rip,2,none,none) = (_ : Access)
      rw [pb];rfl
    · simp [Safe]
    · have live : b.ms = none := ready.live
      have yes : b.rip+2#64+41#64 = Offset c.d.b.entry 188 := by rw [pb];unfold Offset;bv_omega
      have no : b.rip+2#64 = Offset c.d.b.entry 147 := by rw [pb];unfold Offset;bv_omega
      have canon : canonical (Offset c.d.b.entry 188) = true := canonicalAt c 188 (by decide)
      by_cases ok : i = c.d.a.ring.length
      · simp [t,pos,step,Cpu.stopped,live,Op.lockIllegal,flag.mpr ok,Cpu.setRipChecked,yes,canon,ok]
      · have f := Bool.eq_false_iff.mpr (mt flag.mp ok)
        simp [t,pos,step,Cpu.stopped,live,Op.lockIllegal,f,Cpu.setRip,no,ok]
  exact ⟨t,⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,
    rfl⟩,⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩,mid.cons last⟩

theorem endRing (empty : Registered.cutoff c.d.a.ring = none)
    (h : Invariant c (.ring c.d.a.ring.length) c.d.a.readByte s) :
    Reaches c s .ringEnd .count c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := testRing (Nat.le_refl _) h
  rw [if_pos rfl] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,_,_,_,_,src⟩ := regs
  obtain ⟨zero,old⟩ := ringStop c.d empty
  have f := localSlot os (i := 8) (by decide) (by decide)
  let q := {spill c b (8+8) 0 with rip := Offset c.d.b.entry 197}
  have p : Route c b [cpu c.d.key 188 9 none (some (Offset (frame c.d.b).base 16,8))] q := by
    have adj : Offset (frame c.d.b).base 16 = Offset (fp c.d.b) 8 := by
      simp only [Offset,frame,fp];bv_omega
    rw [adj]
    refine tick (i := 49) (op := ⟨.mov .q (.mem {base := some .rsp,disp := 8}) (.imm 0),9⟩)
      (by decide) hb.2 hb.1.live hb.1.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,hb.1.sp,hb.2,Offset]
      try rfl
    · exact ⟨(fun _ z => by cases z),fun _ z => by cases z;rw [localEq];exact Or.inr (spillSafe c f)⟩
    · have inc : b.rip + 9#64 = Offset c.d.b.entry 197 := by rw [hb.2];exact offPlus _ 188 9
      unfold q spill
      rw [← localEq]
      simp [step,Cpu.stopped,hb.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,Value.trunc,Size.mask,Ea.addr,Ea.offset,Regs.get,hb.1.sp,
        inc,Offset]
  have ready := hb.1.spilled f 0
  have hq : At c c.d.a.readByte 197 q :=
    ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  obtain ⟨last,ht⟩ := jumpAt (yes := 231) 32 hq 50 (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide)
  have path : Route c s (events os c.d.key .ringEnd) {q with rip := Offset c.d.b.entry 231} :=
    .append first (p.cons last)
  have cap := (localOther c b 0 f (i := 0) (by decide) (by unfold Separate;decide)).trans r₅
  have ptr := (localOther c b 0 f (i := 16) (by decide) (by unfold Separate;decide)).trans (src.trans old)
  exact finishBlock (t := {q with rip := Offset c.d.b.entry 231})
    ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,cap,(localWritten c b 8 0 f).trans zero,ptr⟩ path trivial

end Quic.HistoryReserve.X86_64
