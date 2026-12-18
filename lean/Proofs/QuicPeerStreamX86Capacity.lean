import Proofs.QuicPeerStreamX86Resumed

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i : Nat}

theorem capacity_pc (e : Loaded load a) : canonical (a.b.entry + 210) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 210) (by change 210 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

def statusLog (p : Buffers) : List Event :=
  [⟨p.entry + 170, 3, []⟩,
   ⟨p.entry + 173, 2, []⟩]

theorem created (e : Loaded load a) (c : Resumed a i s)
    (status : s.regs.rax = 0) :
    ∃ t, Runs a (statusLog (buffers a)) s t ∧ Control a (bytes s.mem) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 175 ∧ t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧
      t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧ t.regs.r14 = BitVec.ofNat 64 i ∧
      t.regs.rax = 0 := by
  have p46 := c.atPC (off := 170) c.pc
  let u47 := op4885c0 s
  have r46 := site46 e p46
  have p47 : At a u47 173 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have r47 := site47 e p47
  have test : Cc.ne.eval u47.flags = false := by
    change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = _
    rw [status]; rfl
  let u := {u47 with rip := (buffers a).entry + BitVec.ofNat 64 175}
  have eq : op7523 u47 = u := by
    unfold op7523 u
    rw [test,p47.pc]
    simp only [Bool.false_eq_true,if_false,BitVec.add_assoc]
    rfl
  rw [eq] at r47
  have run := r46.append r47
  simp only [observe,p46.pc,p47.pc,List.cons_append,List.nil_append] at run
  exact ⟨u,run,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,c.bit,c.limit,c.current,status⟩

theorem full (e : Loaded load a) (c : Resumed a i s)
    (status : s.regs.rax = 1) :
    ∃ t, Runs a (statusLog (buffers a)) s t ∧ Control a (bytes s.mem) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 210 ∧ t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧
      t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧ t.regs.r14 = BitVec.ofNat 64 i ∧
      t.regs.rax = 1 := by
  have p46 := c.atPC (off := 170) c.pc
  let u47 := op4885c0 s
  have r46 := site46 e p46
  have p47 : At a u47 173 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have r47 := site47 e p47
  have test : Cc.ne.eval u47.flags = true := by
    change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = _
    rw [status]; rfl
  let u := {u47 with rip := (buffers a).entry + BitVec.ofNat 64 210}
  have eq : op7523 u47 = u := by
    unfold op7523 u
    rw [test,p47.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 173 + 2 + 35 = a.b.entry + 210 := by
      unfold buffers; bv_omega
    simp only [if_true,dst,Cpu.setRipChecked,capacity_pc e]
    rfl
  rw [eq] at r47
  have run := r46.append r47
  simp only [observe,p46.pc,p47.pc,List.cons_append,List.nil_append] at run
  exact ⟨u,run,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,c.bit,c.limit,c.current,status⟩

def exhaustedLog (p : Buffers) : List Event :=
  [⟨p.entry + 210, 5, []⟩,
   ⟨p.entry + 215, 2, []⟩]

theorem exhausted (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 210) :
    ∃ t, Runs a (exhaustedLog (buffers a)) s t ∧ Publish a m t 1 0 := by
  have p55 := c.atPC (off := 210) pc
  let u56 := opb801000000 s
  have r55 := site55 e p55
  have p56 : At a u56 215 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have r56 := site56 e p56
  have run := r55.append r56
  let v := op31c9 u56
  refine ⟨v,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩,c.output,?_,rfl,rfl⟩
  · simp only [observe,p55.pc,p56.pc,List.cons_append,List.nil_append] at run; exact run
  · change u56.rip + 2 = _
    rw [p56.pc,BitVec.add_assoc]; rfl

end Quic.PeerStream.X86_64
