import Proofs.QuicOnStreamWriteARM64Span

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

def queueLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 100, 4, [(.read,streamPtr p x + 88,8)]⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, [(.read,p.state + 144,8)]⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, []⟩]

theorem queue_condition (s : State) {stop : Prop} [Decidable stop]
    {n d : Address} (x : reg s 9 = n) (y : reg s 10 = d)
    (c : stop ↔ d.toNat < n.toNat) : ConditionHolds .HI (opeb0a013f s).pstate = decide stop := by
  refine (higher (reg s 9) (reg s 10)).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,c,x,y]

theorem queue_test {stop : Prop} [Decidable stop] (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 100) (nz : a.x.offset ≠ 0) (live : Live a s)
    (prior : reg s 9 = BitVec.ofNat 64 a.x.written)
    (criterion : stop ↔ queueFull a.x) :
    ∃ t, Runs a (queueLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if stop then 244 else 124) ∧ Live a t := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.base e.geometry nz
  have fit := subvalid e.geometry.state hit
  obtain ⟨here,al,atLimit⟩ := agree.limit e.geometry
  have bound := subvalid e.geometry.state here
  have p25 := c.atPC (off := 100) pc
  let u26 := opf9402e8a s
  have r25 := site25 e p25 (by rw [live.ptr]; exact c.frame.read e _ _ (.inr (.inl hit)))
  have p26 : At a u26 104 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 := opcb0a0129 u26
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,c.live,c.frame⟩
    change u26.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op8b180129 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,c.live,c.frame⟩
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have st : reg u28 19 = a.b.state := c.state
  let u29 := opf9404a6a u28
  have r28 := site28 e p28 (by rw [st]; exact c.frame.read e _ _ (.inr (.inl here)))
  have p29 : At a u29 116 := by
    refine ⟨?_,c.live,c.frame⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := opeb0a013f u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change u29.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have r30 := site30 e p30
  have base : reg u26 10 = BitVec.ofNat 64 a.x.base := by
    change s.mem.read64 (reg s 20+88) = _
    rw [live.ptr,read_word _ _ fit]; exact read
  have limit : reg u29 10 = BitVec.ofNat 64 a.x.limit := by
    change u28.mem.read64 (reg u28 19+144) = _
    rw [st,read_word _ _ bound]; exact atLimit
  have bit : ConditionHolds .HI u30.pstate = decide (stop) := by
    have x : reg u29 9 = BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base + BitVec.ofNat 64 a.x.count := by
      change reg s 9 - reg u26 10 + reg s 24 = _
      rw [prior,base,live.count]
    have y := limit
    exact queue_condition u29 x y criterion
  have path := (((((r25.append r26).append r27).append r28).append r29).append r30)
  let dest := if stop then 244 else 124
  let t := {u30 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,⟨live.ptr,live.count⟩⟩
  have eq : op540003e8 u30 = t := by
    unfold op540003e8 t dest
    rw [bit,p30.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,live.ptr,st] at path
  exact path

end Quic.OnStreamWrite.ARM64
