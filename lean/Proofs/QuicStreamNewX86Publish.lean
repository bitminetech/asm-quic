import Proofs.QuicStreamNewX86Prior

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def relativeLog (p : Buffers) : List Event :=
  [⟨p.entry + 208, 3, []⟩,
   ⟨p.entry + 211, 3, []⟩]

theorem relative_index (e : Loaded load a) (k : Building a i 9 s 208) :
    ∃ t, Runs a (relativeLog (buffers a) ++ indexEvents (buffers a)) s t ∧
      Control a (staged true a.input.layout (original a) (request a) i) t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 241 ∧
      t.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 i ∧
      t.regs.rbx = ptr (buffers a) a.input.layout.base.conn := by
  let c := k.control
  have p48 := c.atPC (off := 208) k.pc
  let u49 : Cpu := {s with regs := {s.regs with rax := s.regs.r13}, rip := s.rip+3}
  have r48 := site48 e p48
  have p49 : At a u49 211 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 : Cpu := {u49 with regs := {u49.regs with rax := u49.regs.rax-u49.regs.r15}, flags := Flags.sub .q u49.regs.rax u49.regs.r15 u49.flags, rip := u49.rip+3}
  have r49 := site49 e p49
  have p50 : At a u50 214 := by
    refine ⟨?_,c.live,c.frame⟩
    change u49.rip + 3 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have val : u50.regs.rax = BitVec.ofNat 64 (a.input.layout.base.slot i) := by
    change s.regs.r13 - s.regs.r15 = _
    rw [k.slot,c.state,ptr]
    bv_omega
  have ctl : Control a (staged true a.input.layout (original a) (request a) i) u50 :=
    ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state⟩
  have path : Runs a (relativeLog (buffers a)) s u50 := by
    have h := (r48.append r49)
    simp only [observe,List.cons_append,List.nil_append,p48.pc,p49.pc] at h
    exact h
  obtain ⟨t,r,rest⟩ := lookup_index e ctl p50.pc val
    k.conn (ready_index true (p := buffers a) a.input i) k.ok
  exact ⟨t,path.append r,rest⟩

def publishLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 241, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 246, 7, [(.write, ptr p l.base.conn + 2184, 8)]⟩]

theorem publish (e : Loaded load a) (c : Control a (staged true a.input.layout (original a) (request a) i) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 241)
    (got : s.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 i)
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn) (ok : i < a.input.layout.count) :
    ∃ t, Runs a (publishLog (buffers a) a.input.layout) s t ∧
      Control a (install a.input.layout (original a) (request a) i) t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 253 := by
  have p55 := c.atPC (off := 241) pc
  have fit := (Resources.room (p := buffers a) a.input).connection
  have fitW : a.input.layout.base.conn + 2184 + 8 ≤ (buffers a).extent := by omega
  have bound : i < 2^64 := by
    have : a.input.layout.count ≤ 1048576 := a.input.input.bounds.streamBound
    omega
  have loc : s.regs.rsp + 40 = outputCell (buffers a) := congrArg (· + 40) c.sp
  let u56 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}
  have r55 := site55 e p55
  have p56 : At a u56 246 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have dst : u56.regs.rbx + 2184 = ptr (buffers a) (a.input.layout.base.conn + 2184) := by
    have eq : u56.regs.rbx = ptr (buffers a) a.input.layout.base.conn := conn
    rw [eq]
    exact ptr_add _ _ 2184
  have grant : inside (buffers a).stateRegion (u56.regs.rbx + 2184) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u56.regs.rax = BitVec.ofNat 64 (i) := by
    change s.mem.readSize .q (s.regs.rsp + 40) = _
    rw [loc,got]
  let u57 : Cpu := {u56 with mem := u56.mem.writeSize .q (u56.regs.rbx+2184) u56.regs.rax, rip := u56.rip+7}
  have r56 := site56 e p56
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u57) (w := u56.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u57) fitW bound mem
  have p57 : At a u57 253 := by
    refine ⟨?_,c.live,f⟩
    change u56.rip + 7 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have path := (r55.append r56)
  have storeAddr : u56.regs.rbx = ptr (buffers a) a.input.layout.base.conn := conn
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p55.pc,p56.pc,storeAddr,loc] at path
  rw [← published true (p := buffers a) a.input.input.bounds]
  exact ⟨u57,path,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p57.pc⟩

end Quic.StreamNew.X86_64
