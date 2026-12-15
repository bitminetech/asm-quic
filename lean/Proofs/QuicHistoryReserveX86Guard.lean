import Proofs.QuicHistoryReserveGuard
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Init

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

theorem longJump {j yes : Nat} {data : Bytes} (cc : Cc) (disp : Val) (P : Prop) [Decidable P]
    (h : At c data j s) (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.jcc cc disp,6⟩)
    (target : Offset c.d.b.entry j + 6#64 + disp = Offset c.d.b.entry yes)
    (valid : yes < 468) (flag : cc.eval s.flags = true ↔ P) :
    let t := {s with rip := Offset c.d.b.entry (if P then yes else j+6)}
    Route c s [cpu c.d.key j 6 none none] t ∧ At c data (if P then yes else j+6) t := by
  subst j
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,6,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · have canon : canonical (Offset c.d.b.entry yes) = true := canonicalAt c yes valid
    have no : s.rip + 6#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+6) := by rw [h.2];exact offPlus _ _ 6
    by_cases ok : P
    · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,flag.mpr ok,Cpu.setRipChecked,h.2,target,canon,ok]
    · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,Bool.eq_false_iff.mpr (mt flag.mp ok),Cpu.setRip,no,ok]

theorem heapGuard (h : Invariant c .nonzero c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if c.d.a.heap.bytes < c.d.a.requestSlots then 448 else 43) t ∧
      Registers c t .bounded ∧ Route c s (events os c.d.key .heapSize) t := by
  obtain ⟨ready,pc,state,slots,req⟩ := h
  have hs : At c c.d.a.readByte 30 s := ⟨ready,pc⟩
  let v := word c.d.a.readByte 952
  let b := {s with flags := Flags.sub .q s.regs.rbx v s.flags, rip := Offset c.d.b.entry 37}
  have addr : s.regs.r15 + 952#64 = Offset c.d.b.state 952 := by rw [state];rfl
  have span := heapSpan c.d
  have first : Route c s [cpu c.d.key 30 7 (some (Offset c.d.b.state 952,8)) none] b := by
    refine tick (i := 11) (op := ⟨.bin .cmp .q (.reg .rbx) (.mem {base := some .r15,disp := 952}),7⟩)
      (by decide) hs.2 ready.live ready.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,hs.2,addr]
      try rfl
    · exact ⟨fun _ z => by cases z;exact Or.inl (span.access (by decide)),fun _ z => by cases z⟩
    · have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
      have inc : s.rip + 7#64 = Offset c.d.b.entry 37 := by rw [hs.2];exact offPlus _ 30 7
      simp [b,step,Cpu.stopped,ready.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,Size.mask,mask,inc,Cpu.readMem,Ea.addr,Ea.offset,
        Regs.get,addr,stateLoad ready.view.state span.fit,v,word]
  have hb : At c c.d.a.readByte 37 b :=
    ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  obtain ⟨last,ht⟩ := longJump (yes := 448) .a 405 (c.d.a.heap.bytes < c.d.a.requestSlots) hb
    12 (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide) (by
      change Cc.eval .a (Flags.sub .q s.regs.rbx v s.flags) = true ↔ _
      rw [Quic.CrxTouches.X86_64.above,decide_eq_true_eq,slots];exact oversized c.d (slotLimit c.data))
  exact ⟨_,ht,⟨state,slots,req⟩,first.cons last⟩

theorem large (big : c.d.a.heap.bytes < c.d.a.requestSlots)
    (h : Invariant c .nonzero c.d.a.readByte s) :
    Reaches c s .heapSize .failure c.d.a.readByte := by
  obtain ⟨t,ht,_,path⟩ := heapGuard h
  rw [if_pos big] at ht
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ path trivial

theorem bounded (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes)
    (h : Invariant c .nonzero c.d.a.readByte s) :
    Reaches c s .heapSize .bounded c.d.a.readByte := by
  obtain ⟨t,ht,rt,path⟩ := heapGuard h
  rw [if_neg (Nat.not_lt.mpr small)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial

end Quic.HistoryReserve.X86_64
