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

theorem doContext (e : Loaded load a) {other : Bytes} {c : Nat}
    (h0 : one a.b.stop (wire a) other a.b.first c) :
    Follow a (.context) (if c = 0 then .size c missing else .badContext c) := by
  intro s state
  have p6 : At a s 18 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rrsi⟩ : s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first := state.regs
  have boundc := h0.1
  have readc := h0.2.1
  have smallc := octet_small (wire a) a.b.first
  rw [readc] at smallc
  have ok6 : a.b.first < a.b.stop := by omega
  have src6 : s.regs.rdi = a.b.packet := f.src
  have adr6 : s.regs.rdi + s.regs.rsi = ptr a.b (a.b.first) := by
    rw [src6,(show s.regs.rsi = BitVec.ofNat 64 (a.b.first) from rrsi)]
    rfl
  have r6op := site6 e p6
  let u7 := op4c0fb61c37 s
  have p7 : At a u7 23 := by
    refine ⟨?_,by exact p6.live,by exact Framed.extend (t := u7) p6.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 5 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  have word6 : u7.regs.r11 = ((wire a (a.b.first)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rsi)) = _
    rw [adr6,getByte e p6.frame ok6]
  rw [widen,readc] at word6
  have r7op := site7 e p7
  let u8 := op48c7c06d010000 u7
  have p8 : At a u8 30 := by
    refine ⟨?_,by exact p7.live,by exact Framed.extend (t := u8) p7.frame (MemoryFrame.refl _ _)⟩
    change u7.rip + 7 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  have r8op := site8 e p8
  let u9 := op4983fb00 u8
  have p9 : At a u9 34 := by
    refine ⟨?_,by exact p8.live,by exact Framed.extend (t := u9) p8.frame (MemoryFrame.refl _ _)⟩
    change u8.rip + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  have r9op := site9 e p9
  have run := r6op.append (r7op.append (r8op.append (r9op)))
  have bit : Cc.e.eval u9.flags = decide (c = 0) := by
    change Cc.e.eval (Flags.sub .q (u8.regs.r11) (BitVec.ofNat 64 (0)) u8.flags) = _
    rw [eqCompare,(show u8.regs.r11 = BitVec.ofNat 64 (c) from word6)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u9 with rip := (buffers a).entry + BitVec.ofNat 64 (if c = 0 then 43 else 36)}
  have eq : op7407 u9 = t := by
    unfold op7407 t
    rw [bit,p9.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 34 + 2+(7) =
        a.b.entry + BitVec.ofNat 64 43 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 43) (by decide),if_true]
    by_cases b : c = 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p6.pc,p7.pc,p8.pc,p9.pc,src6,(show s.regs.rsi = BitVec.ofNat 64 (a.b.first) from rrsi)] using run
  by_cases b : c = 0
  · rw [if_pos b]
    refine ⟨⟨?_,p9.live,p9.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨word6,rfl,rr9,rrsi⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if c = 0 then 43 else 36) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p9.live,p9.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨word6,rr9,rrsi⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if c = 0 then 43 else 36) = _
    rw [if_neg b]
    rfl

theorem doLength (e : Loaded load a) {other : Bytes} {i base v h : Nat}
    (h0 : base ≤ 131072)
    (h1 : a.b.stop ≤ 131072)
    (h2 : two a.b.stop (wire a) other i h) :
    Follow a (.length i base v) (if a.b.stop < base+h then .reject else .exactLen base (base+h) v) := by
  intro s state
  have p17 : At a s 66 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr8,rrax,rr9⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop := state.regs
  have boundh := h2.1
  have readh := h2.2.1
  have smallh := pair_small (wire a) i
  rw [readh] at smallh
  have ok17 : i < a.b.stop := by omega
  have src17 : s.regs.rdi = a.b.packet := f.src
  have adr17 : s.regs.rdi + s.regs.rsi = ptr a.b (i) := by
    rw [src17,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    rfl
  have r17op := site17 e p17
  let u18 := op4c0fb61437 s
  have p18 : At a u18 71 := by
    refine ⟨?_,by exact p17.live,by exact Framed.extend (t := u18) p17.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 5 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have word17 : u18.regs.r10 = ((wire a (i)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rsi)) = _
    rw [adr17,getByte e p17.frame ok17]
  have r18op := site18 e p18
  let u19 := op49c1e208 u18
  have p19 : At a u19 75 := by
    refine ⟨?_,by exact p18.live,by exact Framed.extend (t := u19) p18.frame (MemoryFrame.refl _ _)⟩
    change u18.rip + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  have word18 : u19.regs.r10 = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 := by
    change u18.regs.r10 <<< 8 = _
    rw [word17]
  have ok19 : i+1 < a.b.stop := by omega
  have src19 : u19.regs.rdi = a.b.packet := f.src
  have adr19 : u19.regs.rdi + u19.regs.rsi + 1#64 = ptr a.b (i+1) := by
    rw [src19,(show u19.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r19op := site19 e p19
  let u20 := op480fb65c3701 u19
  have p20 : At a u20 81 := by
    refine ⟨?_,by exact p19.live,by exact Framed.extend (t := u20) p19.frame (MemoryFrame.refl _ _)⟩
    change u19.rip + 6 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have word19 : u20.regs.rbx = ((wire a (i+1)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u19.mem.readSize .b (u19.regs.rdi + u19.regs.rsi + 1#64)) = _
    rw [adr19,getByte e p19.frame ok19]
  have r20op := site20 e p20
  let u21 := op4901da u20
  have p21 : At a u21 84 := by
    refine ⟨?_,by exact p20.live,by exact Framed.extend (t := u21) p20.frame (MemoryFrame.refl _ _)⟩
    change u20.rip + 3 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  have word20 : u21.regs.r10 = BitVec.ofNat 64 (h) := by
    change u20.regs.r10 + u20.regs.rbx = _
    rw [(show u20.regs.r10 = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 from word18),word19]
    exact (assemble (wire a) (i)).trans (congrArg (BitVec.ofNat 64) readh)
  have r21op := site21 e p21
  let u22 := op4d01c2 u21
  have p22 : At a u22 87 := by
    refine ⟨?_,by exact p21.live,by exact Framed.extend (t := u22) p21.frame (MemoryFrame.refl _ _)⟩
    change u21.rip + 3 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have word21 : u22.regs.r10 = BitVec.ofNat 64 (base+h) := by
    change u21.regs.r10 + u21.regs.r8 = _
    rw [(show u21.regs.r10 = BitVec.ofNat 64 (h) from word20),(show u21.regs.r8 = BitVec.ofNat 64 (base) from rr8)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r22op := site22 e p22
  let u23 := op4d39ca u22
  have p23 : At a u23 90 := by
    refine ⟨?_,by exact p22.live,by exact Framed.extend (t := u23) p22.frame (MemoryFrame.refl _ _)⟩
    change u22.rip + 3 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have r23op := site23 e p23
  have run := r17op.append (r18op.append (r19op.append (r20op.append (r21op.append (r22op.append (r23op))))))
  have bit : Cc.a.eval u23.flags = decide (a.b.stop < base+h) := by
    change Cc.a.eval (Flags.sub .q (u22.regs.r10) (u22.regs.r9) u22.flags) = _
    rw [unsignedHi,(show u22.regs.r10 = BitVec.ofNat 64 (base+h) from word21),(show u22.regs.r9 = BitVec.ofNat 64 (a.b.stop) from rr9)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u23 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < base+h then 450 else 96)}
  have eq : op0f8762010000 u23 = t := by
    unfold op0f8762010000 t
    rw [bit,p23.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 90 + 6+(354) =
        a.b.entry + BitVec.ofNat 64 450 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 450) (by decide),if_true]
    by_cases b : a.b.stop < base+h <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p17.pc,p18.pc,p19.pc,p20.pc,p21.pc,p22.pc,p23.pc,src17,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi),src19,(show u19.regs.rsi = BitVec.ofNat 64 (i) from rrsi)] using run
  by_cases b : a.b.stop < base+h
  · rw [if_pos b]
    refine ⟨⟨?_,p23.live,p23.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < base+h then 450 else 96) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p23.live,p23.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr8,word21,rrax,rr9⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < base+h then 450 else 96) = _
    rw [if_neg b]
    rfl

theorem doPrior (e : Loaded load a) {other : Bytes} {i z base v k n p u : Nat}
    (h0 : k ≤ 131072)
    (h1 : two a.b.stop (wire a) other p u) :
    Follow a (.prior i z base v k n p) (if u = k then .duplicate z base n else .past i z base v k n p) := by
  intro s state
  have p51 : At a s 208 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rrax,rrcx,rr10,rrbp⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p := state.regs
  have boundu := h1.1
  have readu := h1.2.1
  have smallu := pair_small (wire a) p
  rw [readu] at smallu
  have ok51 : p < a.b.stop := by omega
  have src51 : s.regs.rdi = a.b.packet := f.src
  have adr51 : s.regs.rdi + s.regs.rbp = ptr a.b (p) := by
    rw [src51,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    rfl
  have r51op := site51 e p51
  let u52 := op4c0fb61c2f s
  have p52 : At a u52 213 := by
    refine ⟨?_,by exact p51.live,by exact Framed.extend (t := u52) p51.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 5 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  have word51 : u52.regs.r11 = ((wire a (p)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rbp)) = _
    rw [adr51,getByte e p51.frame ok51]
  have r52op := site52 e p52
  let u53 := op49c1e308 u52
  have p53 : At a u53 217 := by
    refine ⟨?_,by exact p52.live,by exact Framed.extend (t := u53) p52.frame (MemoryFrame.refl _ _)⟩
    change u52.rip + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have word52 : u53.regs.r11 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 := by
    change u52.regs.r11 <<< 8 = _
    rw [word51]
  have ok53 : p+1 < a.b.stop := by omega
  have src53 : u53.regs.rdi = a.b.packet := f.src
  have adr53 : u53.regs.rdi + u53.regs.rbp + 1#64 = ptr a.b (p+1) := by
    rw [src53,(show u53.regs.rbp = BitVec.ofNat 64 (p) from rrbp)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r53op := site53 e p53
  let u54 := op480fb65c2f01 u53
  have p54 : At a u54 223 := by
    refine ⟨?_,by exact p53.live,by exact Framed.extend (t := u54) p53.frame (MemoryFrame.refl _ _)⟩
    change u53.rip + 6 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have word53 : u54.regs.rbx = ((wire a (p+1)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u53.mem.readSize .b (u53.regs.rdi + u53.regs.rbp + 1#64)) = _
    rw [adr53,getByte e p53.frame ok53]
  have r54op := site54 e p54
  let u55 := op4901db u54
  have p55 : At a u55 226 := by
    refine ⟨?_,by exact p54.live,by exact Framed.extend (t := u55) p54.frame (MemoryFrame.refl _ _)⟩
    change u54.rip + 3 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  have word54 : u55.regs.r11 = BitVec.ofNat 64 (u) := by
    change u54.regs.r11 + u54.regs.rbx = _
    rw [(show u54.regs.r11 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 from word52),word53]
    exact (assemble (wire a) (p)).trans (congrArg (BitVec.ofNat 64) readu)
  have r55op := site55 e p55
  let u56 := op4939cb u55
  have p56 : At a u56 229 := by
    refine ⟨?_,by exact p55.live,by exact Framed.extend (t := u56) p55.frame (MemoryFrame.refl _ _)⟩
    change u55.rip + 3 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have r56op := site56 e p56
  have run := r51op.append (r52op.append (r53op.append (r54op.append (r55op.append (r56op)))))
  have bit : Cc.e.eval u56.flags = decide (u = k) := by
    change Cc.e.eval (Flags.sub .q (u55.regs.r11) (u55.regs.rcx) u55.flags) = _
    rw [eqCompare,(show u55.regs.r11 = BitVec.ofNat 64 (u) from word54),(show u55.regs.rcx = BitVec.ofNat 64 (k) from rrcx)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u56 with rip := (buffers a).entry + BitVec.ofNat 64 (if u = k then 429 else 235)}
  have eq : op0f84c2000000 u56 = t := by
    unfold op0f84c2000000 t
    rw [bit,p56.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 229 + 6+(194) =
        a.b.entry + BitVec.ofNat 64 429 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 429) (by decide),if_true]
    by_cases b : u = k <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p51.pc,p52.pc,p53.pc,p54.pc,p55.pc,p56.pc,src51,(show s.regs.rbp = BitVec.ofNat 64 (p) from rrbp),src53,(show u53.regs.rbp = BitVec.ofNat 64 (p) from rrbp)] using run
  by_cases b : u = k
  · rw [if_pos b]
    refine ⟨⟨?_,p56.live,p56.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = k then 429 else 235) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p56.live,p56.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rrax,rrcx,rr10,rrbp⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = k then 429 else 235) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
