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

theorem doLoop (e : Loaded load a) {i z base v : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072) :
    Follow a (.loop i z base v) (if i = z then .complete v else .test i z base v) := by
  intro s state
  have p29 : At a s 114 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v := state.regs
  have r29op := site29 e p29
  let u30 := op4c39ce s
  have p30 : At a u30 117 := by
    refine ⟨?_,by exact p29.live,by exact Framed.extend (t := u30) p29.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have r30op := site30 e p30
  have run := r29op.append (r30op)
  have bit : Cc.e.eval u30.flags = decide (i = z) := by
    change Cc.e.eval (Flags.sub .q (s.regs.rsi) (s.regs.r9) s.flags) = _
    rw [eqCompare,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi),(show s.regs.r9 = BitVec.ofNat 64 (z) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u30 with rip := (buffers a).entry + BitVec.ofNat 64 (if i = z then 444 else 123)}
  have eq : op0f8441010000 u30 = t := by
    unfold op0f8441010000 t
    rw [bit,p30.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 117 + 6+(321) =
        a.b.entry + BitVec.ofNat 64 444 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 444) (by decide),if_true]
    by_cases b : i = z <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p29.pc,p30.pc] using run
  by_cases b : i = z
  · rw [if_pos b]
    refine ⟨⟨?_,p30.live,p30.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,rrax⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i = z then 444 else 123) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p30.live,p30.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i = z then 444 else 123) = _
    rw [if_neg b]
    rfl

theorem doExactLen (e : Loaded load a) {base z v : Nat}
    (h0 : z ≤ 131072)
    (h1 : a.b.stop ≤ 131072) :
    Follow a (.exactLen base z v) (if z = a.b.stop then .ready base z v else .trailing base z) := by
  intro s state
  have p24 : At a s 96 := state.pc
  have f := state.fixed
  obtain ⟨rr8,rr10,rrax,rr9⟩ : s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 z ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop := state.regs
  have r24op := site24 e p24
  let u25 := op4d39ca s
  have p25 : At a u25 99 := by
    refine ⟨?_,by exact p24.live,by exact Framed.extend (t := u25) p24.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have r25op := site25 e p25
  have run := r24op.append (r25op)
  have bit : Cc.e.eval u25.flags = decide (z = a.b.stop) := by
    change Cc.e.eval (Flags.sub .q (s.regs.r10) (s.regs.r9) s.flags) = _
    rw [eqCompare,(show s.regs.r10 = BitVec.ofNat 64 (z) from rr10),(show s.regs.r9 = BitVec.ofNat 64 (a.b.stop) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u25 with rip := (buffers a).entry + BitVec.ofNat 64 (if z = a.b.stop then 108 else 101)}
  have eq : op7407 u25 = t := by
    unfold op7407 t
    rw [bit,p25.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 99 + 2+(7) =
        a.b.entry + BitVec.ofNat 64 108 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 108) (by decide),if_true]
    by_cases b : z = a.b.stop <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p24.pc,p25.pc] using run
  by_cases b : z = a.b.stop
  · rw [if_pos b]
    refine ⟨⟨?_,p25.live,p25.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr8,rr10,rrax⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z = a.b.stop then 108 else 101) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p25.live,p25.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr8,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z = a.b.stop then 108 else 101) = _
    rw [if_neg b]
    rfl

theorem doTrailing (e : Loaded load a) {base z : Nat} :
    Follow a (.trailing base z) (.ready base z 1) := by
  intro s state
  have p26 : At a s 101 := state.pc
  have f := state.fixed
  obtain ⟨rr8,rr10⟩ : s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 z := state.regs
  have r26op := site26 e p26
  let u27 := op48c7c001000000 s
  have p27 : At a u27 108 := by
    refine ⟨?_,by exact p26.live,by exact Framed.extend (t := u27) p26.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  have run := r26op
  refine ⟨u27,?_,p27,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr8,rr10,rfl⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p26.pc] using run

theorem doBeginScan (e : Loaded load a) {i z base v k n : Nat} :
    Follow a (.beginScan i z base v k n) (.scan i z base v k n base) := by
  intro s state
  have p48 : At a s 200 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r48op := site48 e p48
  let u49 := op4c89c5 s
  have p49 : At a u49 203 := by
    refine ⟨?_,by exact p48.live,by exact Framed.extend (t := u49) p48.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have run := r48op
  refine ⟨u49,?_,p49,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10,rr8⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p48.pc] using run

theorem doScan (e : Loaded load a) {i z base v k n p : Nat}
    (h0 : p ≤ 131072)
    (h1 : i ≤ 131072) :
    Follow a (.scan i z base v k n p) (if p = i then .place i z base v k n else .prior i z base v k n p) := by
  intro s state
  have p49 : At a s 203 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10,rrbp⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p := state.regs
  have r49op := site49 e p49
  let u50 := op4839f5 s
  have p50 : At a u50 206 := by
    refine ⟨?_,by exact p49.live,by exact Framed.extend (t := u50) p49.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 3 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have r50op := site50 e p50
  have run := r49op.append (r50op)
  have bit : Cc.e.eval u50.flags = decide (p = i) := by
    change Cc.e.eval (Flags.sub .q (s.regs.rbp) (s.regs.rsi) s.flags) = _
    rw [eqCompare,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp),(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u50 with rip := (buffers a).entry + BitVec.ofNat 64 (if p = i then 263 else 208)}
  have eq : op7437 u50 = t := by
    unfold op7437 t
    rw [bit,p50.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 206 + 2+(55) =
        a.b.entry + BitVec.ofNat 64 263 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 263) (by decide),if_true]
    by_cases b : p = i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p49.pc,p50.pc] using run
  by_cases b : p = i
  · rw [if_pos b]
    refine ⟨⟨?_,p50.live,p50.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p = i then 263 else 208) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p50.live,p50.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10,rrbp⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p = i then 263 else 208) = _
    rw [if_neg b]
    rfl

theorem doPlace (e : Loaded load a) {i z base v k n : Nat}
    (h0 : v ≤ 131072) :
    Follow a (.place i z base v k n) (if v = 1 then .next z base v n else .typeOf i z base v k n) := by
  intro s state
  have p64 : At a s 263 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r64op := site64 e p64
  let u65 := op4883f801 s
  have p65 : At a u65 267 := by
    refine ⟨?_,by exact p64.live,by exact Framed.extend (t := u65) p64.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have r65op := site65 e p65
  have run := r64op.append (r65op)
  have bit : Cc.e.eval u65.flags = decide (v = 1) := by
    change Cc.e.eval (Flags.sub .q (s.regs.rax) (BitVec.ofNat 64 (1)) s.flags) = _
    rw [eqCompare,(show s.regs.rax = BitVec.ofNat 64 (v) from rrax)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u65 with rip := (buffers a).entry + BitVec.ofNat 64 (if v = 1 then 436 else 273)}
  have eq : op0f84a3000000 u65 = t := by
    unfold op0f84a3000000 t
    rw [bit,p65.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 267 + 6+(163) =
        a.b.entry + BitVec.ofNat 64 436 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 436) (by decide),if_true]
    by_cases b : v = 1 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p64.pc,p65.pc] using run
  by_cases b : v = 1
  · rw [if_pos b]
    refine ⟨⟨?_,p65.live,p65.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = 1 then 436 else 273) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p65.live,p65.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = 1 then 436 else 273) = _
    rw [if_neg b]
    rfl

theorem doTypeOf (e : Loaded load a) {i z base v k n : Nat}
    (h0 : k ≤ 131072) :
    Follow a (.typeOf i z base v k n) (if k = 13 then .sig i z base n else .limit z base v k n) := by
  intro s state
  have p66 : At a s 273 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r66op := site66 e p66
  let u67 := op4883f90d s
  have p67 : At a u67 277 := by
    refine ⟨?_,by exact p66.live,by exact Framed.extend (t := u67) p66.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 4 = _
    rw [p66.pc,BitVec.add_assoc]
    rfl
  have r67op := site67 e p67
  have run := r66op.append (r67op)
  have bit : Cc.e.eval u67.flags = decide (k = 13) := by
    change Cc.e.eval (Flags.sub .q (s.regs.rcx) (BitVec.ofNat 64 (13)) s.flags) = _
    rw [eqCompare,(show s.regs.rcx = BitVec.ofNat 64 (k) from rrcx)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u67 with rip := (buffers a).entry + BitVec.ofNat 64 (if k = 13 then 313 else 279)}
  have eq : op7422 u67 = t := by
    unfold op7422 t
    rw [bit,p67.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 277 + 2+(34) =
        a.b.entry + BitVec.ofNat 64 313 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 313) (by decide),if_true]
    by_cases b : k = 13 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p66.pc,p67.pc] using run
  by_cases b : k = 13
  · rw [if_pos b]
    refine ⟨⟨?_,p67.live,p67.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if k = 13 then 313 else 279) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p67.live,p67.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rrcx,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if k = 13 then 313 else 279) = _
    rw [if_neg b]
    rfl

theorem doLimit (e : Loaded load a) {z base v k n : Nat}
    (h0 : k ≤ 131072) :
    Follow a (.limit z base v k n) (if 57 < k then .next z base v n else .mask z base v k n) := by
  intro s state
  have p68 : At a s 279 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rrax,rrcx,rr10⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r68op := site68 e p68
  let u69 := op4883f939 s
  have p69 : At a u69 283 := by
    refine ⟨?_,by exact p68.live,by exact Framed.extend (t := u69) p68.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have r69op := site69 e p69
  have run := r68op.append (r69op)
  have bit : Cc.a.eval u69.flags = decide (57 < k) := by
    change Cc.a.eval (Flags.sub .q (s.regs.rcx) (BitVec.ofNat 64 (57)) s.flags) = _
    rw [unsignedHi,(show s.regs.rcx = BitVec.ofNat 64 (k) from rrcx)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u69 with rip := (buffers a).entry + BitVec.ofNat 64 (if 57 < k then 436 else 289)}
  have eq : op0f8793000000 u69 = t := by
    unfold op0f8793000000 t
    rw [bit,p69.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 283 + 6+(147) =
        a.b.entry + BitVec.ofNat 64 436 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 436) (by decide),if_true]
    by_cases b : 57 < k <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p68.pc,p69.pc] using run
  by_cases b : 57 < k
  · rw [if_pos b]
    refine ⟨⟨?_,p69.live,p69.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if 57 < k then 436 else 289) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p69.live,p69.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rrcx,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if 57 < k then 436 else 289) = _
    rw [if_neg b]
    rfl

theorem doMiss (e : Loaded load a) {z base n p : Nat} :
    Follow a (.miss z base n p) (.scheme z base n p) := by
  intro s state
  have p91 : At a s 375 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rr10,rrbp⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p := state.regs
  have r91op := site91 e p91
  let u92 := op48c7c028010000 s
  have p92 : At a u92 382 := by
    refine ⟨?_,by exact p91.live,by exact Framed.extend (t := u92) p91.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have run := r91op
  refine ⟨u92,?_,p92,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10,rrbp,rfl⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p91.pc] using run

theorem doLast (e : Loaded load a) {z base n : Nat} :
    Follow a (.last z base n) (.next z base mismatch n) := by
  intro s state
  have p101 : At a s 418 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rr10,rrax⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rax = BitVec.ofNat 64 mismatch := state.regs
  have r101op := site101 e p101 (by rw [p101.pc,BitVec.add_assoc,BitVec.add_assoc]; exact canonicalAt e (i := 436) (by decide))
  let u102 := opeb10 s
  have p102 : At a u102 436 := by
    refine ⟨?_,by exact p101.live,by exact Framed.extend (t := u102) p101.frame (MemoryFrame.refl _ _)⟩
    change s.rip+2+(16) = _
    rw [p101.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r101op
  refine ⟨u102,?_,p102,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p101.pc] using run

theorem doFound (e : Loaded load a) {z base n : Nat} :
    Follow a (.found z base n) (.next z base 0 n) := by
  intro s state
  have p102 : At a s 420 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rr10⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r102op := site102 e p102
  let u103 := op48c7c000000000 s
  have p103 : At a u103 427 := by
    refine ⟨?_,by exact p102.live,by exact Framed.extend (t := u103) p102.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p102.pc,BitVec.add_assoc]
    rfl
  have r103op := site103 e p103 (by rw [p103.pc,BitVec.add_assoc,BitVec.add_assoc]; exact canonicalAt e (i := 436) (by decide))
  let u104 := opeb07 u103
  have p104 : At a u104 436 := by
    refine ⟨?_,by exact p103.live,by exact Framed.extend (t := u104) p103.frame (MemoryFrame.refl _ _)⟩
    change u103.rip+2+(7) = _
    rw [p103.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r102op.append (r103op)
  refine ⟨u104,?_,p104,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rfl,rr10⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p102.pc,p103.pc] using run

theorem doDuplicate (e : Loaded load a) {z base n : Nat} :
    Follow a (.duplicate z base n) (.next z base illegal n) := by
  intro s state
  have p104 : At a s 429 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rr10⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r104op := site104 e p104
  let u105 := op48c7c02f010000 s
  have p105 : At a u105 436 := by
    refine ⟨?_,by exact p104.live,by exact Framed.extend (t := u105) p104.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p104.pc,BitVec.add_assoc]
    rfl
  have run := r104op
  refine ⟨u105,?_,p105,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rfl,rr10⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p104.pc] using run

theorem doReject (e : Loaded load a) :
    Follow a (.reject) (.publish malformed) := by
  intro s state
  have p109 : At a s 450 := state.pc
  have f := state.fixed
  have r109op := site109 e p109
  let u110 := op48c7c032010000 s
  have p110 : At a u110 457 := by
    refine ⟨?_,by exact p109.live,by exact Framed.extend (t := u110) p109.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 7 = _
    rw [p109.pc,BitVec.add_assoc]
    rfl
  have run := r109op
  refine ⟨u110,?_,p110,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,rfl⟩
  simpa only [observe,events,List.cons_append,List.nil_append,p109.pc] using run

end Quic.OnCR.X86_64
