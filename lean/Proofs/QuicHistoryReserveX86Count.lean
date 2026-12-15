import Proofs.QuicHistoryReserveTestCount
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Acquired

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

open Quic.CrxTouches.X86_64 (jumpTaken jumpSkipped above)

theorem belowEqual (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = true ↔ a.toNat ≤ b.toNat := by
  have eq (g : Flags) : Cc.eval .be g = !Cc.eval .a g := by simp [Cc.eval]
  rw [eq,above]
  simp

def addCount (c : Call os) (s : Cpu) : Cpu :=
  let v := localWord c s 8
  {s with regs := {s.regs with rdi := s.regs.rdi+v}, flags := Flags.add .q s.regs.rdi v s.flags, rip := Offset c.d.b.entry 239}

theorem countAdd {data : Bytes} (h : At c data 234 s) :
    Route c s [cpu c.d.key 234 5 (some (Offset (frame c.d.b).base 16,8)) none] (addCount c s) ∧
    At c data 239 (addCount c s) := by
  have adj : Offset (frame c.d.b).base 16 = Offset (fp c.d.b) 8 := by
    simp only [Offset,frame,fp];bv_omega
  rw [adj]
  refine ⟨tick (i := 60) (op := ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsp,disp := 8}),5⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨fun _ z => by cases z;exact Or.inr (Or.inr (localSafe c (by decide))),fun _ z => by cases z⟩
  · have inc : s.rip + 5#64 = Offset c.d.b.entry 239 := by rw [h.2];exact offPlus _ 234 5
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.readMem,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Value.trunc,
      Size.mask,mask,Value.writeView,Regs.set,Ea.addr,Ea.offset,Regs.get,h.1.sp,Flags.addResult,
      addCount,localWord,inc,Offset]
    try rfl

theorem countCmp {data : Bytes} (P : Prop) [Decidable P] (h : At c data 244 s)
    (eq : s.regs.rdi.toNat ≤ (localWord c s 0).toNat ↔ P) :
    let t := {s with flags := Flags.sub .q s.regs.rdi (localWord c s 0) s.flags, rip := Offset c.d.b.entry (if P then 327 else 250)}
    Route c s [cpu c.d.key 244 4 (some (Offset (frame c.d.b).base 8,8)) none,
      cpu c.d.key 248 2 none none] t ∧ At c data (if P then 327 else 250) t := by
  let b := {s with flags := Flags.sub .q s.regs.rdi (localWord c s 0) s.flags, rip := Offset c.d.b.entry 248}
  have first : Route c s [cpu c.d.key 244 4 (some (Offset (frame c.d.b).base 8,8)) none] b := by
    have adj : Offset (frame c.d.b).base 8 = Offset (fp c.d.b) 0 := by
      simp only [Offset,frame,fp];bv_omega
    rw [adj]
    refine tick (i := 62) (op := ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rsp}),4⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
      try rfl
    · exact ⟨fun _ z => by cases z;exact Or.inr (Or.inr (localSafe c (by decide))),fun _ z => by cases z⟩
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      have inc : s.rip + 4#64 = Offset c.d.b.entry 248 := by rw [h.2];exact offPlus _ 244 4
      simp [b,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,Size.mask,mask,inc,Cpu.readMem,Ea.addr,Ea.offset,
        Regs.get,h.1.sp,localWord,Offset]
      try rfl
  have flag : Cc.eval .be b.flags = true ↔ P := (belowEqual _ _ _).trans eq
  refine ⟨first.cons (tick (i := 63) (op := ⟨.jcc .be 77,2⟩)
    (by decide) rfl h.1.live h.1.code.caller rfl rfl ?_ ?_),
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [Safe]
  · by_cases ok : P
    · rw [if_pos ok]
      exact jumpTaken b h.1.live .be 77 _ (flag.mpr ok)
        (by change Offset c.d.b.entry 248 + 2 + 77 = Offset c.d.b.entry 327;unfold Offset;bv_omega)
        (canonicalAt c 327 (by decide))
    · rw [if_neg ok]
      exact jumpSkipped b h.1.live .be 77 _ (Bool.eq_false_iff.mpr (mt flag.mp ok)) (offPlus _ 248 2)

theorem countBlock (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes)
    (h : Invariant c .count c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if stays c.d then 327 else 250) t ∧
      Registers c t (.compare (payload c.d.a.historyBlock) c.d.a.history.capacity) ∧
      Registers c t .allocate ∧ Route c s (events os c.d.key .count) t := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,src⟩ := h
  have h0 : At c c.d.a.readByte 231 s := ⟨ready,pc⟩
  obtain ⟨first,h1⟩ := moveAt .rdi .rbx h0 59 (by decide) rfl rfl (x := s.regs.rbx) rfl rfl
  let b := addCount c {s with regs := s.regs.set .rdi s.regs.rbx, rip := Offset c.d.b.entry 234}
  obtain ⟨second,h2⟩ := countAdd h1
  have sum : b.regs.rdi = BitVec.ofNat 64 (c.d.key.g.slots+c.d.key.g.count) := by
    change s.regs.rbx + localWord c s 8 = _
    rw [r₂,r₆,BitVec.ofNat_add]
  have f := localSlot os (i := 24) (by decide) (by decide)
  obtain ⟨third,h3⟩ := spillAt .r13 24 h2 61 (by decide) rfl rfl f (x := s.regs.r13) rfl
  have cap := (localOther c b s.regs.r13 f (i := 0) (by decide) (by unfold Separate;decide)).trans r₅
  have cnt := (localOther c b s.regs.r13 f (i := 8) (by decide) (by unfold Separate;decide)).trans r₆
  have ptr := (localOther c b s.regs.r13 f (i := 16) (by decide) (by unfold Separate;decide)).trans src
  obtain ⟨last,ht⟩ := countCmp (stays c.d) h3 (by
    change b.regs.rdi.toNat ≤ (localWord c (spill c b (8+24) s.regs.r13) 0).toNat ↔ _
    rw [sum,cap];exact capacityTest c.d small)
  exact ⟨_,ht,⟨r₁,r₃,r₄,cnt,(localWritten c b 24 s.regs.r13 f).trans r₄,cap,ptr⟩,
    ⟨r₁,r₂,r₃,r₄,cap,cnt,ptr,sum⟩,first.cons (second.cons (third.cons last))⟩

theorem keep (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes) (fits : ¬ needsReplacement c.d.a)
    (h : Invariant c .count c.d.a.readByte s) :
    Reaches c s .count (.compare (payload c.d.a.historyBlock) c.d.a.history.capacity) c.d.a.readByte := by
  obtain ⟨t,ht,rt,_,route⟩ := countBlock small h
  rw [if_pos ((staysIff c.d).mpr fits)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ route trivial

theorem grow (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes) (need : needsReplacement c.d.a)
    (h : Invariant c .count c.d.a.readByte s) :
    Reaches c s .count .allocate c.d.a.readByte := by
  obtain ⟨t,ht,_,rt,route⟩ := countBlock small h
  rw [if_neg (fun hs => ((staysIff c.d).mp hs) need)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ route trivial

end Quic.HistoryReserve.X86_64
