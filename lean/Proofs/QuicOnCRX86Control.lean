import Proofs.QuicOnCRX86Events
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.DerTime.X86_64 (different unsignedGE unsignedHi)

set_option linter.unusedVariables false

theorem doStart (e : Loaded load a)
    (h0 : a.b.first ≤ 131072)
    (h1 : a.b.stop ≤ 131072) :
    Follow a (.start) (if a.b.stop ≤ a.b.first then .reject else .context) := by
  intro s state
  have p4 : At a s 9 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rrsi⟩ : s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first := state.regs
  have r4op := site4 e p4
  let u5 := op4c39ce s
  have p5 : At a u5 12 := by
    refine ⟨?_,by exact p4.live,by exact Framed.extend (t := u5) p4.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  have r5op := site5 e p5
  have run := r4op.append (r5op)
  have bit : Cc.ae.eval u5.flags = decide (a.b.stop ≤ a.b.first) := by
    change Cc.ae.eval (Flags.sub .q (s.regs.rsi) (s.regs.r9) s.flags) = _
    rw [unsignedGE,(show s.regs.rsi = BitVec.ofNat 64 (a.b.first) from rrsi),(show s.regs.r9 = BitVec.ofNat 64 (a.b.stop) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u5 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.b.stop ≤ a.b.first then 450 else 18)}
  have eq : op0f83b0010000 u5 = t := by
    unfold op0f83b0010000 t
    rw [bit,p5.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 12 + 6+(432) =
        a.b.entry + BitVec.ofNat 64 450 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 450) (by decide),if_true]
    by_cases b : a.b.stop ≤ a.b.first <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p4.pc,p5.pc] using run
  by_cases b : a.b.stop ≤ a.b.first
  · rw [if_pos b]
    refine ⟨⟨?_,p5.live,p5.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop ≤ a.b.first then 450 else 18) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p5.live,p5.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rrsi⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop ≤ a.b.first then 450 else 18) = _
    rw [if_neg b]
    rfl

theorem doBadContext (e : Loaded load a) {c : Nat} :
    Follow a (.badContext c) (.size c illegal) := by
  intro s state
  have p10 : At a s 36 := state.pc
  have f := state.fixed
  obtain ⟨rr11,rr9,rrsi⟩ : s.regs.r11 = BitVec.ofNat 64 c ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first := state.regs
  have r10op := site10 e p10
  let u11 := op48c7c02f010000 s
  have p11 : At a u11 43 := by
    refine ⟨?_,by exact p10.live,by exact Framed.extend (t := u11) p10.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have run := r10op
  refine ⟨u11,?_,p11,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr11,rfl,rr9,rrsi⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p10.pc] using run

theorem doReady (e : Loaded load a) {base z v : Nat} :
    Follow a (.ready base z v) (.loop base z base v) := by
  intro s state
  have p27 : At a s 108 := state.pc
  have f := state.fixed
  obtain ⟨rr8,rr10,rrax⟩ : s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 z ∧
    s.regs.rax = BitVec.ofNat 64 v := state.regs
  have r27op := site27 e p27
  let u28 := op4d89d1 s
  have p28 : At a u28 111 := by
    refine ⟨?_,by exact p27.live,by exact Framed.extend (t := u28) p27.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have r28op := site28 e p28
  let u29 := op4c89c6 u28
  have p29 : At a u29 114 := by
    refine ⟨?_,by exact p28.live,by exact Framed.extend (t := u29) p28.frame (MemoryFrame.refl _ _)⟩
    change u28.rip + 3 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have run := r27op.append (r28op)
  refine ⟨u29,?_,p29,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr8,rr10,rr8,rrax⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p27.pc,p28.pc] using run

theorem doKeep (e : Loaded load a) {z base v n : Nat} :
    Follow a (.keep z base v n) (.next z base v n) := by
  intro s state
  have p74 : At a s 311 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rrax,rr10⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r74op := site74 e p74 (by rw [p74.pc,BitVec.add_assoc,BitVec.add_assoc]; exact canonicalAt e (i := 436) (by decide))
  let u75 := opeb7b s
  have p75 : At a u75 436 := by
    refine ⟨?_,by exact p74.live,by exact Framed.extend (t := u75) p74.frame (MemoryFrame.refl _ _)⟩
    change s.rip+2+(123) = _
    rw [p74.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r74op
  refine ⟨u75,?_,p75,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p74.pc] using run

theorem doNext (e : Loaded load a) {z base v n : Nat} :
    Follow a (.next z base v n) (.loop n z base v) := by
  intro s state
  have p105 : At a s 436 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rrax,rr10⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r105op := site105 e p105
  let u106 := op4c89d6 s
  have p106 : At a u106 439 := by
    refine ⟨?_,by exact p105.live,by exact Framed.extend (t := u106) p105.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl
  have r106op := site106 e p106 (by rw [p106.pc,BitVec.add_assoc,BitVec.add_assoc]; exact canonicalAt e (i := 114) (by decide))
  let u107 := ope9b6feffff u106
  have p107 : At a u107 114 := by
    refine ⟨?_,by exact p106.live,by exact Framed.extend (t := u107) p106.frame (MemoryFrame.refl _ _)⟩
    change u106.rip+5+(-330) = _
    rw [p106.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r105op.append (r106op)
  refine ⟨u107,?_,p107,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr10,rr9,rr8,rrax⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p105.pc,p106.pc] using run

theorem doComplete (e : Loaded load a) {v : Nat}
    (h0 : v ≤ 131072) :
    Follow a (.complete v) (if v ≠ 1 then .publish v else .reject) := by
  intro s state
  have p107 : At a s 444 := state.pc
  have f := state.fixed
  have rrax : s.regs.rax = BitVec.ofNat 64 v := state.regs
  have r107op := site107 e p107
  let u108 := op4883f801 s
  have p108 : At a u108 448 := by
    refine ⟨?_,by exact p107.live,by exact Framed.extend (t := u108) p107.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 4 = _
    rw [p107.pc,BitVec.add_assoc]
    rfl
  have r108op := site108 e p108
  have run := r107op.append (r108op)
  have bit : Cc.ne.eval u108.flags = decide (v ≠ 1) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.rax) (BitVec.ofNat 64 (1)) s.flags) = _
    rw [different,(show s.regs.rax = BitVec.ofNat 64 (v) from rrax)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u108 with rip := (buffers a).entry + BitVec.ofNat 64 (if v ≠ 1 then 457 else 450)}
  have eq : op7507 u108 = t := by
    unfold op7507 t
    rw [bit,p108.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 448 + 2+(7) =
        a.b.entry + BitVec.ofNat 64 457 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 457) (by decide),if_true]
    by_cases b : v ≠ 1 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p107.pc,p108.pc] using run
  by_cases b : v ≠ 1
  · rw [if_pos b]
    refine ⟨⟨?_,p108.live,p108.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,rrax⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v ≠ 1 then 457 else 450) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p108.live,p108.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v ≠ 1 then 457 else 450) = _
    rw [if_neg b]
    rfl

theorem doSkip (e : Loaded load a) {i z base v k n : Nat}
    (h0 : v ≤ 131072) :
    Follow a (.skip i z base v k n) (if v = illegal then .next z base v n else .beginScan i z base v k n) := by
  intro s state
  have p46 : At a s 188 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r46op := site46 e p46
  let u47 := op483d2f010000 s
  have p47 : At a u47 194 := by
    refine ⟨?_,by exact p46.live,by exact Framed.extend (t := u47) p46.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 6 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have r47op := site47 e p47
  have run := r46op.append (r47op)
  have alert : illegal = 303 := rfl
  have bit : Cc.e.eval u47.flags = decide (v = illegal) := by
    change Cc.e.eval (Flags.sub .q (s.regs.rax) (BitVec.ofNat 64 (303)) s.flags) = _
    rw [eqCompare,(show s.regs.rax = BitVec.ofNat 64 (v) from rrax)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega),alert]
  let t := {u47 with rip := (buffers a).entry + BitVec.ofNat 64 (if v = illegal then 436 else 200)}
  have eq : op0f84ec000000 u47 = t := by
    unfold op0f84ec000000 t
    rw [bit,p47.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 194 + 6+(236) =
        a.b.entry + BitVec.ofNat 64 436 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 436) (by decide),if_true]
    by_cases b : v = illegal <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p46.pc,p47.pc] using run
  by_cases b : v = illegal
  · rw [if_pos b]
    refine ⟨⟨?_,p47.live,p47.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = illegal then 436 else 200) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p47.live,p47.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = illegal then 436 else 200) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
