import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Capacity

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

private theorem numerator {data : Bytes} {want : Nat} (h : At c data 301 s)
    (regs : Header c s want) (range : 6 ≤ want ∧ want ≤ 40) :
    ∃ u, At c data 313 u ∧ Header c u want ∧ u.regs.rax = ((1 : Val) <<< want)-16 ∧
      Route c s [cpu c.d.key 301 5 none none,cpu c.d.key 306 3 none none,cpu c.d.key 309 4 none none] u := by
  have ord := regs.2.2.2.2.2.2
  let a := {s with regs := {s.regs with rax := 1}, rip := s.rip+5}
  let b := shifted a want
  let u := {b with regs := {b.regs with rax := b.regs.rax-16}, flags := Flags.sub .q b.regs.rax 16 b.flags, rip := b.rip+4}
  have pc0 : s.rip = Offset c.d.b.entry 301 := h.2
  have p0 : Route c s [cpu c.d.key 301 5 none none] a := by
    refine tick (i := 75) (op := one)
      (by decide) pc0 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (s.rip,5,none,none) = (_ : Access)
      rw [pc0];rfl
    · simp [Safe]
    · exact one_effect s h.1.live
  have pc1 : a.rip = Offset c.d.b.entry 306 := by
    change s.rip+5 = _
    rw [pc0];unfold Offset;bv_omega
  have p1 : Route c a [cpu c.d.key 306 3 none none] b := by
    refine tick (i := 76) (op := power)
      (by decide) pc1 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (a.rip,3,none,none) = (_ : Access)
      rw [pc1];rfl
    · simp [Safe]
    · exact shift_effect a want range ord rfl h.1.live
  have pc2 : b.rip = Offset c.d.b.entry 309 := by
    change a.rip+3 = _
    rw [pc1];unfold Offset;bv_omega
  have p2 : Route c b [cpu c.d.key 309 4 none none] u := by
    refine tick (i := 77) (op := subtract)
      (by decide) pc2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (b.rip,4,none,none) = (_ : Access)
      rw [pc2];rfl
    · simp [Safe]
    · exact subtract_effect b h.1.live
  have pc3 : u.rip = Offset c.d.b.entry 313 := by
    change b.rip+4 = _
    rw [pc2];unfold Offset;bv_omega
  exact ⟨u,⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,pc3⟩,
    regs,rfl,p0.cons (p1.cons p2)⟩

private theorem quotient {data : Bytes} {want : Nat} (h : At c data 313 u)
    (regs : Header c u want) (range : 6 ≤ want ∧ want ≤ 40) (val : u.regs.rax = ((1 : Val) <<< want)-16) :
    ∃ z, At c data 323 z ∧ Header c z 24 ∧ z.regs.rax = BitVec.ofNat 64 (payloadCapacity want) ∧
      Route c u [cpu c.d.key 313 2 none none,cpu c.d.key 315 5 none none,cpu c.d.key 320 3 none none] z := by
  obtain ⟨state,trailer,old,count,ptr,src,_⟩ := regs
  have pc3 : u.rip = Offset c.d.b.entry 313 := h.2
  let q := cleared u
  let v := {q with regs := {q.regs with rcx := 24}, rip := q.rip+5}
  let z := divided v want
  have p3 : Route c u [cpu c.d.key 313 2 none none] q := by
    refine tick (i := 78) (op := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩)
      (by decide) pc3 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (u.rip,2,none,none) = (_ : Access)
      rw [pc3];rfl
    · simp [Safe]
    · exact clearRdx u h.1.live
  have pc4 : q.rip = Offset c.d.b.entry 315 := by
    change u.rip+2 = _
    rw [pc3];unfold Offset;bv_omega
  have p4 : Route c q [cpu c.d.key 315 5 none none] v := by
    refine tick (i := 79) (op := ⟨.mov .d (.reg .rcx) (.imm 24),5⟩)
      (by decide) pc4 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (q.rip,5,none,none) = (_ : Access)
      rw [pc4];rfl
    · simp [Safe]
    · have live : q.ms = none := h.1.live
      simp [v,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Value.trunc,Size.mask,Value.writeView,Regs.set]
  have pc5 : v.rip = Offset c.d.b.entry 320 := by
    change q.rip+5 = _
    rw [pc4];unfold Offset;bv_omega
  have p5 : Route c v [cpu c.d.key 320 3 none none] z := by
    refine tick (i := 80) (op := ⟨.muldiv .div .q (.reg .rcx),3⟩)
      (by decide) pc5 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (v.rip,3,none,none) = (_ : Access)
      rw [pc5];rfl
    · simp [Safe]
    · exact divCapacity v range h.1.live val rfl rfl
  have pc6 : z.rip = Offset c.d.b.entry 323 := by
    change v.rip+3 = _
    rw [pc5];unfold Offset;bv_omega
  exact ⟨z,⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,pc6⟩,
    ⟨state,trailer,old,count,ptr,src,rfl⟩,rfl,p3.cons (p4.cons p5)⟩

theorem computeCapacity {base want order : Nat} (ok : selection c.d.l.resources = some (want,order,base))
    {data : Bytes} (h : At c data 301 s) (regs : Header c s want) :
    ∃ t, Invariant c (.compare (payload (some (blockFor c.d.a base want))) (payloadCapacity want)) data t ∧
      Route c s (capacityEvents c.d.key) t := by
  have range := headerRange ok
  obtain ⟨u,hu,ru,num,pre⟩ := numerator h regs range
  obtain ⟨z,hz,rz0,val,mid⟩ := quotient hu ru range num
  obtain ⟨state,trailer,old,count,ptr,src,_⟩ := rz0
  have pc6 : z.rip = Offset c.d.b.entry 323 := hz.2
  let x := BitVec.ofNat 64 (payloadCapacity want)
  let t := {spill c z (8+0) x with rip := z.rip+4}
  have f := localSlot os (i := 0) (by decide) (by decide)
  have addrEq : slot c.d.b os.profile (8+0) = Offset (frame c.d.b).base 8 := by
    unfold slot;rw [stackFrame];rfl
  have p6 : Route c z [cpu c.d.key 323 4 none (some (Offset (frame c.d.b).base 8,8))] t := by
    refine tick (i := 81) (op := storeOp .rax .rsp 0 4)
      (by decide) pc6 hz.1.live hz.1.code.caller rfl ?_ ?_ ?_
    · have eq : z.regs.rsp = Offset (frame c.d.b).base 8 := by
        rw [← addrEq,← localEq];change z.regs.rsp = _;rw [hz.1.sp];simp [Offset]
      simp [observe,storeOp,Ea.addr,Ea.offset,Regs.get,pc6,eq]
      try rfl
    · exact ⟨(fun _ hit => by cases hit),(fun _ hit => by cases hit;exact Or.inr (addrEq ▸ spillSafe c f))⟩
    · have wr := storeWord z .rax .rsp 0 4 hz.1.live
      rw [show z.regs.get .rsp = fp c.d.b from hz.1.sp,
        show fp c.d.b + 0 = slot c.d.b os.profile (8+0) from localEq c 0] at wr
      rw [show z.regs.get .rax = x from val] at wr
      exact wr
  have rz : Ready c data z :=
    ⟨hz.1.view,hz.1.code,hz.1.frame,hz.1.live,hz.1.sp,hz.1.ambient⟩
  have ready := rz.spilled f x
  refine ⟨t,⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,?_,
    state,trailer,old,(localOther c z x f (i := 8) (by decide) (by unfold Separate;decide)).trans count,
    (localOther c z x f (i := 24) (by decide) (by unfold Separate;decide)).trans (ptr.trans (replyWord ok)),
    localWritten c z 0 x f,
    (localOther c z x f (i := 16) (by decide) (by unfold Separate;decide)).trans src⟩,
    Route.append pre (Route.append mid p6)⟩
  change z.rip+4 = Offset c.d.b.entry 327
  rw [pc6];unfold Offset;bv_omega

theorem acquiredBlock {base want order : Nat} (ok : selection c.d.l.resources = some (want,order,base))
    (h : Invariant c .allocated ((response c.d.a).after c.d.a.readByte) s) :
    Reaches c s .returned
      (.compare (payload (some (blockFor c.d.a base want))) (payloadCapacity want))
      ((response c.d.a).after c.d.a.readByte) := by
  obtain ⟨q,hq,regs,val,head⟩ := readReply h
  rw [if_neg (by rw [ok];simp)] at hq
  obtain ⟨u,hu,ru,mid⟩ := readHeader ok hq regs val
  obtain ⟨t,ht,last⟩ := computeCapacity ok hu ru
  have pick : c.d.key.pick = some (want,order,base) := (publicSelection c.d.l).trans ok
  have route : Route c s (events os c.d.key .returned) t := by
    unfold events;rw [pick]
    have path := Route.append head (Route.append mid last)
    exact path
  exact finishBlock ht route trivial


end Quic.HistoryReserve.X86_64
