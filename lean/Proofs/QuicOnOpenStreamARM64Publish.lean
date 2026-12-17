import Proofs.QuicOnOpenStreamARM64ActionExit
import Proofs.QuicOnOpenStreamTail

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 790000

def publishLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 152, 4, [(.read,localAt p 128,8)]⟩,
   ⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, [(.read,p.event+16,8)]⟩,
   ⟨p.entry + 164, 4, [(.write,recordBase p x+24,8)]⟩,
   ⟨p.entry + 168, 4, [(.read,p.event+24,8)]⟩,
   ⟨p.entry + 172, 4, [(.write,recordBase p x+32,8)]⟩]

theorem publish_scope (e : Loaded load a) (room : 24+a.x.count+40 ≤ a.x.capacity) :
    Scoped os.profile a.b (publishLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  have cell := (temp_position e (d := 128) (by decide) (by decide)).1
  obtain ⟨h1,a1⟩ := eventCell e.geometry 16 (by decide) (by decide)
  obtain ⟨h2,a2⟩ := eventCell e.geometry 24 (by decide) (by decide)
  obtain ⟨out1,b1,_⟩ := recordCell e.geometry e.input room 24 (by decide) (by decide)
  obtain ⟨out2,b2,_⟩ := recordCell e.geometry e.input room 32 (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl h1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl out1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl h2))) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl out2))) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (no : a.x.opened = none) (k : Publish a s) :
    ∃ t, Runs a (publishLog a.b a.x) s t ∧ Finishing a t := by
  have c := k.held
  have room := k.room
  have cell := (temp_position e (d := 128) (by decide) (by decide)).1
  obtain ⟨h1,a1⟩ := eventCell e.geometry 16 (by decide) (by decide)
  obtain ⟨h2,a2⟩ := eventCell e.geometry 24 (by decide) (by decide)
  obtain ⟨out1,b1,_⟩ := recordCell e.geometry e.input room 24 (by decide) (by decide)
  obtain ⟨out2,b2,_⟩ := recordCell e.geometry e.input room 32 (by decide) (by decide)
  have fit0 : (frameBase a.b+128).toNat+8 ≤ 2^64 := cell.fit
  have fit1 : (a.b.event+16).toNat+8 ≤ 2^64 := subvalid e.geometry.event h1
  have fit2 : (a.b.event+24).toNat+8 ≤ 2^64 := subvalid e.geometry.event h2
  have out := k.data.output room
  have loc : a.b.output os.profile = frameBase a.b + 128 := by
    unfold Buffers.output Buffers.appendArg;rw [BitVec.add_assoc];cases os <;> rfl
  rw [loc] at out
  have p38 := c.atPC (off := 152) k.pc
  let u39 := opf94043e9 s
  have r38 := site38 e p38 (aligned_sp e c.sp)
    (by rw [c.sp];exact c.frame.read e _ _ (.inr (.inr (.inr cell.read))))
  have p39 : At a u39 156 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 := op8b0902a9 u39
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,c.live,c.frame⟩
    change u39.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl

  have offset : reg u39 9 = BitVec.ofNat 64 (24+a.x.count) := by
    change s.mem.read64 (s.sp+128) = _
    rw [c.sp,read_word _ _ fit0];exact out
  have base : reg u40 9 = recordBase a.b a.x := by
    change reg u39 21 + reg u39 9 = _
    rw [offset];exact congrArg (· + _) c.actions
  have ev1 : reg u40 23 = a.b.event := c.event
  let u41 := opf9400aea u40
  have r40 := site40 e p40 (by rw [ev1];exact p40.frame.read e _ _ (.inl h1))
  have p41 : At a u41 164 := by
    refine ⟨?_,c.live,c.frame⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have data1 : reg u41 10 = a.x.handle := by
    change u40.mem.read64 (reg u40 23+16) = _
    rw [ev1,read_word _ _ fit1]
    exact k.data.eventWord e.geometry (n := bytes s.mem) (fun _ _ => rfl) 16 (by decide)
  have base1 : reg u41 9 = recordBase a.b a.x := base
  let u42 := opf9000d2a u41
  have r41 := site41 e p41 (by rw [base1];exact p41.frame.write e _ _ (.inr (.inl out1)))
  obtain ⟨f1,m1⟩ := store_at e p41.frame (t := u42) (w := a.x.handle)
    (v := recordBase a.b a.x+24) (.inl out1) (by rw [← base1,← data1] <;> rfl)
  have p42 : At a u42 168 := by
    refine ⟨?_,c.live,by unfold Framed; change MemoryFrame _ _ u42.mem;exact f1⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have ev2 : reg u42 23 = a.b.event := c.event
  let u43 := opf9400eea u42
  have r42 := site42 e p42 (by rw [ev2];exact p42.frame.read e _ _ (.inl h2))
  have p43 : At a u43 172 := by
    refine ⟨?_,c.live,by unfold Framed; change MemoryFrame _ _ u42.mem;exact f1⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have data2 : reg u43 10 = (BitVec.ofNat 64 a.x.tag) := by
    change u42.mem.read64 (reg u42 23+24) = _
    rw [ev2,read_word _ _ fit2]
    exact k.data.eventWord e.geometry (list_store out1 m1) 24 (by decide)
  have base2 : reg u43 9 = recordBase a.b a.x := base
  let u44 := opf900112a u43
  have r43 := site43 e p43 (by rw [base2];exact p43.frame.write e _ _ (.inr (.inl out2)))
  obtain ⟨f2,m2⟩ := store_at e p43.frame (t := u44) (w := (BitVec.ofNat 64 a.x.tag))
    (v := recordBase a.b a.x+32) (.inl out2) (by rw [← base2,← data2] <;> rfl)
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,f2⟩
    change u43.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have pair := m2.trans (congrArg (fun b => written b (recordBase a.b a.x+32)
    (BitVec.ofNat 64 a.x.tag)) m1)
  obtain ⟨keep,status,state,actions⟩ := published k.data e.geometry e.input no room pair
  have spill : Spill (saveBase a.b) (saved a) (bytes u44.mem) := by
    intro i hi
    exact (keep.stack e.geometry (save_cell e i hi)).trans (c.spill i hi)
  refine ⟨u44,?_,⟨f2,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,p44.pc,k.value.trans status.symm,state,actions⟩
  have run := (((((r38.append r39).append r40).append r41).append r42).append r43)
  simp only [observe,List.cons_append,List.nil_append,ev1,ev2,base1,base2,c.sp] at run
  exact run

end Quic.OnOpenStream.ARM64
