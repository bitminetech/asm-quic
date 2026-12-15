import Proofs.QuicHistoryReserveTime
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Count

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

open Quic.CrxTouches.X86_64 (jumpTaken jumpSkipped carry)

theorem aboveEqual (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = true ↔ b.toNat ≤ a.toNat := by
  change (!Cc.eval .b (Flags.sub .q a b f)) = true ↔ _
  rw [carry];simp

theorem emptyCmp {data : Bytes} (P : Prop) [Decidable P] (h : At c data 199 s)
    (eq : localWord c s 8 = 0 ↔ P) :
    let t := {s with flags := Flags.sub .q (localWord c s 8) 0 s.flags, rip := Offset c.d.b.entry (if P then 231 else 207)}
    Route c s [cpu c.d.key 199 6 (some (Offset (frame c.d.b).base 16,8)) none,
      cpu c.d.key 205 2 none none] t ∧ At c data (if P then 231 else 207) t := by
  let b := {s with flags := Flags.sub .q (localWord c s 8) 0 s.flags, rip := Offset c.d.b.entry 205}
  have first : Route c s [cpu c.d.key 199 6 (some (Offset (frame c.d.b).base 16,8)) none] b := by
    have adj : Offset (frame c.d.b).base 16 = Offset (fp c.d.b) 8 := by
      simp only [Offset,frame,fp];bv_omega
    rw [adj]
    refine tick (i := 51) (op := ⟨.bin .cmp .q (.mem {base := some .rsp,disp := 8}) (.imm 0),6⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
      try rfl
    · exact ⟨fun _ z => by cases z;exact Or.inr (Or.inr (localSafe c (by decide))),fun _ z => by cases z⟩
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      have inc : s.rip + 6#64 = Offset c.d.b.entry 205 := by rw [h.2];exact offPlus _ 199 6
      simp [b,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,Size.mask,mask,inc,Cpu.readMem,Ea.addr,Ea.offset,
        Regs.get,h.1.sp,localWord,Offset]
      try rfl
  have flag : Cc.eval .e b.flags = true ↔ P := (cmpFlag _ _ _).trans eq
  refine ⟨first.cons (tick (i := 52) (op := ⟨.jcc .e 24,2⟩)
    (by decide) rfl h.1.live h.1.code.caller rfl rfl ?_ ?_),
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [Safe]
  · by_cases ok : P
    · rw [if_pos ok]
      exact jumpTaken b h.1.live .e 24 _ (flag.mpr ok)
        (by change Offset c.d.b.entry 205 + 2 + 24 = Offset c.d.b.entry 231;unfold Offset;bv_omega)
        (canonicalAt c 231 (by decide))
    · rw [if_neg ok]
      exact jumpSkipped b h.1.live .e 24 _ (Bool.eq_false_iff.mpr (mt flag.mp ok)) (offPlus _ 205 2)

theorem timeCmp {data : Bytes} {j : Nat} (P : Prop) [Decidable P] (h : At c data 212 s)
    (addr : s.regs.rax + 8#64 = Offset c.d.b.state j) (fit : Span c.d j 8)
    (eq : s.regs.rdx.toNat ≤ (word data j).toNat ↔ P) :
    let t := {s with flags := Flags.sub .q (word data j) s.regs.rdx s.flags, rip := Offset c.d.b.entry (if P then 231 else 218)}
    Route c s [cpu c.d.key 212 4 (some (Offset c.d.b.state j,8)) none,
      cpu c.d.key 216 2 none none] t ∧ At c data (if P then 231 else 218) t := by
  let b := {s with flags := Flags.sub .q (word data j) s.regs.rdx s.flags, rip := Offset c.d.b.entry 216}
  have first : Route c s [cpu c.d.key 212 4 (some (Offset c.d.b.state j,8)) none] b := by
    refine tick (i := 54) (op := ⟨.bin .cmp .q (.mem {base := some .rax,disp := 8}) (.reg .rdx),4⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,h.2,addr]
      try rfl
    · exact ⟨fun _ z => by cases z;exact Or.inl (fit.access (by decide)),fun _ z => by cases z⟩
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      have inc : s.rip + 4#64 = Offset c.d.b.entry 216 := by rw [h.2];exact offPlus _ 212 4
      simp [b,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,Size.mask,mask,inc,Cpu.readMem,Ea.addr,Ea.offset,
        Regs.get,addr,stateLoad h.1.view.state fit.fit,word]
  have flag : Cc.eval .ae b.flags = true ↔ P := (aboveEqual _ _ _).trans eq
  refine ⟨first.cons (tick (i := 55) (op := ⟨.jcc .ae 13,2⟩)
    (by decide) rfl h.1.live h.1.code.caller rfl rfl ?_ ?_),
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [Safe]
  · by_cases ok : P
    · rw [if_pos ok]
      exact jumpTaken b h.1.live .ae 13 _ (flag.mpr ok)
        (by change Offset c.d.b.entry 216 + 2 + 13 = Offset c.d.b.entry 231;unfold Offset;bv_omega)
        (canonicalAt c 231 (by decide))
    · rw [if_neg ok]
      exact jumpSkipped b h.1.live .ae 13 _ (Bool.eq_false_iff.mpr (mt flag.mp ok)) (offPlus _ 216 2)

variable {i low : Nat}

theorem testEnd (hi : i ≤ c.d.a.history.entries.length)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if i = c.d.a.history.entries.length then 231 else 207) t ∧
      Registers c t (.history low i) ∧ Route c s (events os c.d.key .endHistory) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  have hs : At c c.d.a.readByte 199 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := emptyCmp (i = c.d.a.history.entries.length) hs (by rw [r₆];exact noTimes c.d hi)
  exact ⟨_,hp,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩,p⟩

theorem endHistory (hit : Registered.cutoff c.d.a.ring = some low)
    (skip : (geometry c.d.l).skipped = c.d.a.history.entries.length)
    (h : Invariant c (.history low c.d.a.history.entries.length) c.d.a.readByte s) :
    Reaches c s .endHistory .count c.d.a.readByte := by
  obtain ⟨t,ht,regs,route⟩ := testEnd (Nat.le_refl _) h
  rw [if_pos rfl] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,_⟩ := regs
  obtain ⟨cnt,ptr⟩ := timeStop c.d hit skip
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆.trans cnt,src.trans ptr⟩ route trivial

theorem testTime (hi : i < c.d.a.history.entries.length) (small : low < 2^64)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if low ≤ c.d.a.history.entries[i].time then 231 else 218) t ∧
      Registers c t (.history low i) ∧ Route c s (events os c.d.key (.cutoff i)) t := by
  obtain ⟨b,hb,regs,first⟩ := testEnd (Nat.le_of_lt hi) h
  rw [if_neg (Nat.ne_of_lt hi)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  obtain ⟨p,hp⟩ := loadLocal .rax 16 5 (by decide) hb 53 (by decide) rfl rfl rfl
  obtain ⟨q,hq⟩ := timeCmp (low ≤ c.d.a.history.entries[i].time) hp
    (by change localWord c b 16 + 8 = _;rw [src];exact offPlus _ _ 8) (timeSpan c.d hi)
    (by change b.regs.rdx.toNat ≤ _ ↔ _;rw [lo];exact timeTest c.d hi small)
  refine ⟨_,hq,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩,?_⟩
  simp only [events,offPlus]
  exact Route.append first (p.cons q)

theorem atCutoff (hit : Registered.cutoff c.d.a.ring = some low) (hi : i < c.d.a.history.entries.length)
    (ge : low ≤ c.d.a.history.entries[i].time) (small : low < 2^64) (skip : (geometry c.d.l).skipped = i)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    Reaches c s (.cutoff i) .count c.d.a.readByte := by
  obtain ⟨t,ht,regs,route⟩ := testTime hi small h
  rw [if_pos ge] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,_⟩ := regs
  obtain ⟨cnt,ptr⟩ := timeStop c.d hit skip
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆.trans cnt,src.trans ptr⟩ route trivial

end Quic.HistoryReserve.X86_64
