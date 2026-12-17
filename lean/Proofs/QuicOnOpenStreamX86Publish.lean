import Proofs.QuicOnOpenStreamX86ActionExit
import Proofs.QuicOnOpenStreamTail

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 790000

def publishLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 151, 5, [(.read,localAt p 48,8)]⟩,
   ⟨p.entry + 156, 3, []⟩,
   ⟨p.entry + 159, 4, [(.read,frameBase p,8)]⟩,
   ⟨p.entry + 163, 4, [(.read,p.event+16,8)]⟩,
   ⟨p.entry + 167, 4, [(.write,recordBase p x+24,8)]⟩,
   ⟨p.entry + 171, 4, [(.read,p.event+24,8)]⟩,
   ⟨p.entry + 175, 4, [(.write,recordBase p x+32,8)]⟩,
   ⟨p.entry + 179, 2, []⟩]

theorem publish_scope (e : Loaded load a) (room : 24+a.x.count+40 ≤ a.x.capacity) :
    Scoped os.profile a.b (publishLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  have cell := (temp_position e (d := 48) (by decide) (by decide)).1
  obtain ⟨h1,a1⟩ := eventCell e.geometry 16 (by decide) (by decide)
  obtain ⟨h2,a2⟩ := eventCell e.geometry 24 (by decide) (by decide)
  obtain ⟨out1,b1,_⟩ := recordCell e.geometry e.input room 24 (by decide) (by decide)
  obtain ⟨out2,b2,_⟩ := recordCell e.geometry e.input room 32 (by decide) (by decide)
  have first : Cell os.profile a.b (frameBase a.b) := by
    have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
    rw [zero]
    exact (temp_position e (by decide) (by decide)).1
  refine Scoped.cons (e.geometry.observed (d := 151) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 159) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr first.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 163) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl h1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 167) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl out1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 171) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl h2))) ?_
  refine Scoped.cons (e.geometry.observed (d := 175) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl out2))) ?_
  refine Scoped.cons (e.geometry.observed (d := 179) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (no : a.x.opened = none) (k : Publish a s) :
    ∃ t, Runs a (publishLog a.b a.x) s t ∧ Finishing a t := by
  have c := k.held
  have room := k.room
  have cell := (temp_position e (d := 48) (by decide) (by decide)).1
  obtain ⟨h1,a1⟩ := eventCell e.geometry 16 (by decide) (by decide)
  obtain ⟨h2,a2⟩ := eventCell e.geometry 24 (by decide) (by decide)
  obtain ⟨out1,b1,_⟩ := recordCell e.geometry e.input room 24 (by decide) (by decide)
  obtain ⟨out2,b2,_⟩ := recordCell e.geometry e.input room 32 (by decide) (by decide)
  have first : Cell os.profile a.b (frameBase a.b) := by
    have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
    rw [zero]
    exact (temp_position e (by decide) (by decide)).1
  have fit0 : (frameBase a.b+48).toNat+8 ≤ 2^64 := cell.fit
  have fit1 : (a.b.event+16).toNat+8 ≤ 2^64 := subvalid e.geometry.event h1
  have fit2 : (a.b.event+24).toNat+8 ≤ 2^64 := subvalid e.geometry.event h2
  have out := k.data.output room
  have loc : a.b.output os.profile = frameBase a.b + 48 := by
    unfold Buffers.output Buffers.appendArg;rw [BitVec.add_assoc];cases os <;> rfl
  rw [loc] at out
  have p39 := c.atPC (off := 151) k.pc
  let u40 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+48)}, rip := s.rip+5}
  have r39 := site39 e p39
  have p40 : At a u40 156 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 : Cpu := {u40 with regs := {u40.regs with rax := u40.regs.rax+u40.regs.rbp}, flags := Flags.add .q u40.regs.rax u40.regs.rbp u40.flags, rip := u40.rip+3}
  have r40 := site40 e p40
  have p41 : At a u41 159 := by
    refine ⟨?_,c.live,c.frame⟩
    change u40.rip + 3 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let u42 : Cpu := {u41 with regs := {u41.regs with rcx := u41.mem.readSize .q (u41.regs.rsp+0)}, rip := u41.rip+4}
  have r41 := site41 e p41
  have p42 : At a u42 163 := by
    refine ⟨?_,c.live,c.frame⟩
    change u41.rip + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl

  have offset : u40.regs.rax = BitVec.ofNat 64 (24+a.x.count) := by
    change s.mem.readSize .q (s.regs.rsp+48) = _
    rw [c.sp,read_word _ _ fit0];exact out
  have base : u41.regs.rax = recordBase a.b a.x := by
    change u40.regs.rax + u40.regs.rbp = _
    rw [offset,BitVec.add_comm];exact congrArg (· + _) c.actions
  have event : u42.regs.rcx = a.b.event := by
    change u41.mem.readSize .q (u41.regs.rsp+0) = _
    have sp : u41.regs.rsp = frameBase a.b := c.sp
    rw [sp,show frameBase a.b + 0 = frameBase a.b by bv_omega,read_word _ _ first.fit];exact c.event
  have ev1 : u42.regs.rcx = a.b.event := event
  let u43 : Cpu := {u42 with regs := {u42.regs with rdx := u42.mem.readSize .q (u42.regs.rcx+16)}, rip := u42.rip+4}
  have r42 := site42 e p42
  have p43 : At a u43 167 := by
    refine ⟨?_,c.live,c.frame⟩
    change u42.rip + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have data1 : u43.regs.rdx = a.x.handle := by
    change u42.mem.readSize .q (u42.regs.rcx+16) = _
    rw [ev1,read_word _ _ fit1]
    exact k.data.eventWord e.geometry (n := bytes s.mem) (fun _ _ => rfl) 16 (by decide)
  have base1 : u43.regs.rax = recordBase a.b a.x := base
  let u44 : Cpu := {u43 with mem := u43.mem.writeSize .q (u43.regs.rax+24) u43.regs.rdx, rip := u43.rip+4}
  have r43 := site43 e p43
  obtain ⟨f1,m1⟩ := store_at e p43.frame (t := u44) (w := a.x.handle)
    (v := recordBase a.b a.x+24) (.inl out1) (by rw [← base1,← data1] <;> rfl)
  have p44 : At a u44 171 := by
    refine ⟨?_,c.live,by unfold Framed; change MemoryFrame _ _ u44.mem;exact f1⟩
    change u43.rip + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have ev2 : u44.regs.rcx = a.b.event := event
  let u45 : Cpu := {u44 with regs := {u44.regs with rdx := u44.mem.readSize .q (u44.regs.rcx+24)}, rip := u44.rip+4}
  have r44 := site44 e p44
  have p45 : At a u45 175 := by
    refine ⟨?_,c.live,by unfold Framed; change MemoryFrame _ _ u44.mem;exact f1⟩
    change u44.rip + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have data2 : u45.regs.rdx = (BitVec.ofNat 64 a.x.tag) := by
    change u44.mem.readSize .q (u44.regs.rcx+24) = _
    rw [ev2,read_word _ _ fit2]
    exact k.data.eventWord e.geometry (list_store out1 m1) 24 (by decide)
  have base2 : u45.regs.rax = recordBase a.b a.x := base
  let u46 : Cpu := {u45 with mem := u45.mem.writeSize .q (u45.regs.rax+32) u45.regs.rdx, rip := u45.rip+4}
  have r45 := site45 e p45
  obtain ⟨f2,m2⟩ := store_at e p45.frame (t := u46) (w := (BitVec.ofNat 64 a.x.tag))
    (v := recordBase a.b a.x+32) (.inl out2) (by rw [← base2,← data2] <;> rfl)
  have p46 : At a u46 179 := by
    refine ⟨?_,c.live,f2⟩
    change u45.rip + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op31c0 u46
  have r46 := site46 e p46
  have p47 : At a u47 181 := by
    refine ⟨?_,c.live,f2⟩
    change u46.rip + 2 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have pair := m2.trans (congrArg (fun b => written b (recordBase a.b a.x+32)
    (BitVec.ofNat 64 a.x.tag)) m1)
  obtain ⟨keep,status,state,actions⟩ := published k.data e.geometry e.input no room pair
  have spill : Spill (saveBase a.b) (saved a) (bytes u47.mem) := by
    intro i hi
    exact (keep.stack e.geometry (save_cell e i hi)).trans (c.spill i hi)
  refine ⟨u47,?_,⟨f2,fun _ _ => rfl,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,(keep.stack e.geometry first).trans c.event⟩,p47.pc, status.symm,state,actions⟩
  have run := (((((((r39.append r40).append r41).append r42).append r43).append r44).append r45).append r46)
  simp only [observe,List.cons_append,List.nil_append,p39.pc,p40.pc,p41.pc,p42.pc,p43.pc,p44.pc,p45.pc,p46.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  have sp : u41.regs.rsp = frameBase a.b := c.sp
  simp [ev1,ev2,base1,base2,c.sp,sp] at run
  exact run

end Quic.OnOpenStream.X86_64
