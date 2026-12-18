import Proofs.QuicOnStreamWriteX86Span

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

def queueLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 113, 4, [(.read,streamPtr p x + 88,8)]⟩,
   ⟨p.entry + 117, 3, []⟩,
   ⟨p.entry + 120, 7, [(.read,p.state + 144,8)]⟩,
   ⟨p.entry + 127, 3, []⟩,
   ⟨p.entry + 130, 2, []⟩]

theorem queue_condition (s : Cpu) {stop : Prop} [Decidable stop]
    {n d : Address} (x : s.regs.rcx = n) (y : s.regs.rdx = d)
    (c : stop ↔ d.toNat < n.toNat) : Cc.a.eval (op4839d1 s).flags = decide stop := by
  refine (higher (s.regs.rcx) (s.regs.rdx) s.flags).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,c,x,y]

theorem queue_test {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 113) (nz : a.x.offset ≠ 0) (live : Live a s)
    (prior : s.regs.rcx = BitVec.ofNat 64 a.x.written)
    (criterion : stop ↔ queueFull a.x) :
    ∃ t, Runs a (queueLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if stop then 253 else 132) ∧ Live a t := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.base e.geometry nz
  have fit := subvalid e.geometry.state hit
  obtain ⟨here,al,atLimit⟩ := agree.limit e.geometry
  have bound := subvalid e.geometry.state here
  have p27 := c.atPC (off := 113) pc
  let u28 := op482b4d58 s
  have r27 := site27 e p27
  have p28 : At a u28 117 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  let u29 := op4801c1 u28
  have r28 := site28 e p28
  have p29 : At a u29 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change u28.rip + 3 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := op498b9590000000 u29
  have r29 := site29 e p29
  have p30 : At a u30 127 := by
    refine ⟨?_,c.live,c.frame⟩
    change u29.rip + 7 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 := op4839d1 u30
  have r30 := site30 e p30
  have p31 : At a u31 130 := by
    refine ⟨?_,c.live,c.frame⟩
    change u30.rip + 3 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have r31 := site31 e p31
  have st : u29.regs.r13 = a.b.state := c.state
  have base : s.mem.readSize .q (s.regs.rbp+88) = BitVec.ofNat 64 a.x.base := by
    rw [live.ptr,read_word _ _ fit]; exact read
  have limit : u30.regs.rdx = BitVec.ofNat 64 a.x.limit := by
    change u29.mem.readSize .q (u29.regs.r13+144) = _
    rw [st,read_word _ _ bound]; exact atLimit
  have bit : Cc.a.eval u31.flags = decide (stop) := by
    have x : u30.regs.rcx = BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base + BitVec.ofNat 64 a.x.count := by
      change s.regs.rcx - s.mem.readSize .q (s.regs.rbp+88) + s.regs.rax = _
      rw [prior,base,live.arg]
    have y := limit
    exact queue_condition u30 x y criterion
  have path := ((((r27.append r28).append r29).append r30).append r31)
  let dest := if stop then 253 else 132
  let t := {u31 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,⟨live.ptr,live.count,live.arg⟩⟩
  have eq : op7779 u31 = t := by
    unfold op7779 t dest
    rw [bit,p31.pc]
    simp only [decide_eq_true_eq]
    by_cases h : stop
    · have dst : (buffers a).entry + BitVec.ofNat 64 130 + 2 + 121 =
          a.b.entry + 253 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,reset_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p27.pc,p28.pc,p29.pc,p30.pc,p31.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,live.ptr,st,Bool.false_eq_true,if_false,show streamPtr a.b a.x + 0 = streamPtr a.b a.x by bv_omega,show a.b.state + 0 = a.b.state by bv_omega] at path
  exact path

end Quic.OnStreamWrite.X86_64
