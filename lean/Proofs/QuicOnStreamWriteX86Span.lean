import Proofs.QuicOnStreamWriteX86Compare

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 220000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def spanLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 87, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 91, 10, []⟩,
   ⟨p.entry + 101, 3, []⟩,
   ⟨p.entry + 104, 3, []⟩,
   ⟨p.entry + 107, 6, []⟩]

theorem higher (l r : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q l r f) = decide (r.toNat < l.toNat) := by
  rw [Quic.RxLimits.X86_64.cmp_a]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,BitVec.lt_def]

theorem span_condition (s : Cpu) {stop : Prop} [Decidable stop]
    {n d : Address} (x : s.regs.rax = n) (y : s.regs.rdx = d)
    (c : stop ↔ d.toNat < n.toNat) : Cc.a.eval (op4839d0 s).flags = decide stop := by
  refine (higher (s.regs.rax) (s.regs.rdx) s.flags).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,c,x,y]

theorem subEq {a b c d : Address} (x : a = b) (y : c = d) : a - c = b - d := by rw [x,y]

def spanLastLog (p : Buffers) : List Event :=
  [⟨p.entry + 107, 6, []⟩]

def spanReadLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 87, 4, [(.read,streamPtr p x + 96,8)]⟩, ⟨p.entry + 91, 10, []⟩]

def spanCalcLog (p : Buffers) : List Event :=
  [⟨p.entry + 101, 3, []⟩,
   ⟨p.entry + 104, 3, []⟩]

theorem span_read (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 87) (nz : a.x.offset ≠ 0) (live : Live a s) :
    ∃ t, Runs a (spanReadLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 101 ∧
      Live a t ∧ t.regs.rcx = BitVec.ofNat 64 a.x.written ∧ t.regs.rdx = 0x3fffffffffffffff#64 := by
  obtain ⟨hit,align,read⟩ := (c.view.transfer e.geometry e.input).written e.geometry nz
  have fit := subvalid e.geometry.state hit
  have p22 := c.atPC (off := 87) pc
  let u23 := op488b4d60 s
  have r22 := site22 e p22
  have p23 : At a u23 91 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := op48baffffffffffffff3f u23
  have r23 := site23 e p23
  have p24 : At a u24 101 := by
    refine ⟨?_,c.live,c.frame⟩
    change u23.rip + 10 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have value : u23.regs.rcx = BitVec.ofNat 64 a.x.written := by
    change s.mem.readSize .q (s.regs.rbp+96) = _
    rw [live.ptr,read_word _ _ fit]; exact read
  have r := r22.append r23
  refine ⟨u24,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,p24.pc,⟨live.ptr,live.count,live.arg⟩,value,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,p22.pc,p23.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,live.ptr,Bool.false_eq_true,if_false,show streamPtr a.b a.x + 0 = streamPtr a.b a.x by bv_omega] at r
  exact r

theorem span_calc {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 101) (hiword : s.regs.rdx = 0x3fffffffffffffff#64) (value : s.regs.rcx = BitVec.ofNat 64 a.x.written) (live : Live a s)
    (criterion : stop ↔ spanFull a.x) :
    ∃ t, Runs a (spanCalcLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 107 ∧
      Live a t ∧ t.regs.rcx = BitVec.ofNat 64 a.x.written ∧ Cc.a.eval t.flags = decide stop := by
  have p24 := c.atPC (off := 101) pc
  let u25 := op4829ca s
  have r24 := site24 e p24
  have p25 : At a u25 104 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op4839d0 u25
  have r25 := site25 e p25
  have p26 : At a u26 107 := by
    refine ⟨?_,c.live,c.frame⟩
    change u25.rip + 3 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.a.eval u26.flags = decide (stop) := by
    have x : u25.regs.rax = BitVec.ofNat 64 a.x.count := live.arg
    have init : s.regs.rdx = 0x3fffffffffffffff#64 := hiword
    have val : s.regs.rcx = BitVec.ofNat 64 a.x.written := value
    have y : u25.regs.rdx = 0x3fffffffffffffff#64 - BitVec.ofNat 64 a.x.written :=
      subEq init val
    exact span_condition u25 x y criterion
  have path := (r24.append r25)
  refine ⟨u26,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,p26.pc,⟨live.ptr,live.count,live.arg⟩,value,bit⟩
  simp only [observe,List.cons_append,List.nil_append,p24.pc,p25.pc] at path
  exact path

theorem span_jump {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 107) (live : Live a s)
    (value : s.regs.rcx = BitVec.ofNat 64 a.x.written) (bit : Cc.a.eval s.flags = decide stop) :
    ∃ t, Runs a (spanLastLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if stop then 253 else 113) ∧
      Live a t ∧ t.regs.rcx = BitVec.ofNat 64 a.x.written := by
  have p26 := c.atPC (off := 107) pc
  have path := site26 e p26
  let dest := if stop then 253 else 113
  let t := {s with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,⟨live.ptr,live.count,live.arg⟩,value⟩
  have eq : op0f878c000000 s = t := by
    unfold op0f878c000000 t dest
    rw [bit,p26.pc]
    simp only [decide_eq_true_eq]
    by_cases h : stop
    · have dst : (buffers a).entry + BitVec.ofNat 64 107 + 6 + 140 =
          a.b.entry + 253 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,reset_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,p26.pc] at path
  exact path

theorem span_test {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 87) (nz : a.x.offset ≠ 0) (live : Live a s)
    (criterion : stop ↔ spanFull a.x) :
    ∃ t, Runs a (spanLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if stop then 253 else 113) ∧
      Live a t ∧ t.regs.rcx = BitVec.ofNat 64 a.x.written := by
  obtain ⟨w,left,q,m0,p0,l0,v0,init⟩ := span_read e c pc nz live
  obtain ⟨u,path,f,m,p,l,v,b⟩ := span_calc e q p0 init v0 l0 criterion
  obtain ⟨t,last,g,n,r,ll,w⟩ := span_jump e f p l v b
  exact ⟨t,(left.append path).append last,g,(n.trans m).trans m0,r,ll,w⟩

end Quic.OnStreamWrite.X86_64
