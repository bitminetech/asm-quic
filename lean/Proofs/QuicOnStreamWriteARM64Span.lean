import Proofs.QuicOnStreamWriteARM64Compare

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 220000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def spanLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 80, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩]

theorem higher (l r : Address) :
    ConditionHolds .HI (AddWithCarry64 l (~~~r) true).2 = decide (r.toNat < l.toNat) := by
  change ConditionHolds .HI (Quic.RxLimits.ARM64.compare l r) = _
  rw [Quic.RxLimits.ARM64.cmp_hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,BitVec.lt_def]

theorem span_condition (s : State) {stop : Prop} [Decidable stop]
    {n d : Address} (x : reg s 24 = n) (y : reg s 11 = d)
    (c : stop ↔ d.toNat < n.toNat) : ConditionHolds .HI (opeb0b031f s).pstate = decide stop := by
  refine (higher (reg s 24) (reg s 11)).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,c,x,y]

theorem subEq {a b c d : Address} (x : a = b) (y : c = d) : a - c = b - d := by rw [x,y]

def spanLastLog (p : Buffers) : List Event :=
  [⟨p.entry + 96, 4, []⟩]

def spanReadLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 80, 4, [(.read,streamPtr p x + 96,8)]⟩]

def spanCalcLog (p : Buffers) : List Event :=
  [⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩]

theorem span_read (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 80) (nz : a.x.offset ≠ 0) (live : Live a s) :
    ∃ t, Runs a (spanReadLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 84 ∧
      Live a t ∧ reg t 9 = BitVec.ofNat 64 a.x.written := by
  obtain ⟨hit,align,read⟩ := (c.view.transfer e.geometry e.input).written e.geometry nz
  have fit := subvalid e.geometry.state hit
  have p20 := c.atPC (off := 80) pc
  let u21 := opf9403289 s
  have r20 := site20 e p20 (by rw [live.ptr]; exact c.frame.read e _ _ (.inr (.inl hit)))
  have p21 : At a u21 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  have value : reg u21 9 = BitVec.ofNat 64 a.x.written := by
    change s.mem.read64 (reg s 20+96) = _
    rw [live.ptr,read_word _ _ fit]; exact read
  refine ⟨u21,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,p21.pc,⟨live.ptr,live.count⟩,value⟩
  simp only [observe,live.ptr] at r20
  exact r20

theorem span_calc {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 84) (value : reg s 9 = BitVec.ofNat 64 a.x.written) (live : Live a s)
    (criterion : stop ↔ spanFull a.x) :
    ∃ t, Runs a (spanCalcLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 96 ∧
      Live a t ∧ reg t 9 = BitVec.ofNat 64 a.x.written ∧ ConditionHolds .HI t.pstate = decide stop := by
  have p21 := c.atPC (off := 84) pc
  let u22 := op92f8000b s
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := opcb09016b u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := opeb0b031f u23
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .HI u24.pstate = decide (stop) := by
    have x : reg u23 24 = BitVec.ofNat 64 a.x.count := live.count
    have init : reg u22 11 = 0x3fffffffffffffff#64 := rfl
    have val : reg u22 9 = BitVec.ofNat 64 a.x.written := value
    have y : reg u23 11 = 0x3fffffffffffffff#64 - BitVec.ofNat 64 a.x.written :=
      subEq init val
    exact span_condition u23 x y criterion
  have path := ((r21.append r22).append r23)
  refine ⟨u24,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,p24.pc,⟨live.ptr,live.count⟩,value,bit⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  exact path

theorem span_jump {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 96) (live : Live a s)
    (value : reg s 9 = BitVec.ofNat 64 a.x.written) (bit : ConditionHolds .HI s.pstate = decide stop) :
    ∃ t, Runs a (spanLastLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if stop then 244 else 100) ∧
      Live a t ∧ reg t 9 = BitVec.ofNat 64 a.x.written := by
  have p24 := c.atPC (off := 96) pc
  have path := site24 e p24
  let dest := if stop then 244 else 100
  let t := {s with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,⟨live.ptr,live.count⟩,value⟩
  have eq : op540004a8 s = t := by
    unfold op540004a8 t dest
    rw [bit,p24.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  exact path

theorem span_test {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 80) (nz : a.x.offset ≠ 0) (live : Live a s)
    (criterion : stop ↔ spanFull a.x) :
    ∃ t, Runs a (spanLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if stop then 244 else 100) ∧
      Live a t ∧ reg t 9 = BitVec.ofNat 64 a.x.written := by
  obtain ⟨w,left,q,m0,p0,l0,v0⟩ := span_read e c pc nz live
  obtain ⟨u,path,f,m,p,l,v,b⟩ := span_calc e q p0 v0 l0 criterion
  obtain ⟨t,last,g,n,r,ll,w⟩ := span_jump e f p l v b
  exact ⟨t,(left.append path).append last,g,(n.trans m).trans m0,r,ll,w⟩

end Quic.OnStreamWrite.ARM64
