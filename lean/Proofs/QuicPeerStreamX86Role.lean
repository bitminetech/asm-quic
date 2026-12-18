import Proofs.QuicPeerStreamX86Compare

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

theorem peer_pc (e : Loaded load a) : canonical (a.b.entry + 119) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 119) (by change 119 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

def roleLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 78, 2, []⟩,
   ⟨p.entry + 80, 3, []⟩,
   ⟨p.entry + 83, 4, []⟩,
   ⟨p.entry + 87, 3, []⟩,
   ⟨p.entry + 90, 4, [(.read,connPtr r + 16,8)]⟩,
   ⟨p.entry + 94, 2, []⟩]

theorem role (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 78)
    (status : s.regs.rax = 0) (id : s.regs.rbp = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (roleLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16) then 119 else 96) ∧
      t.regs.rax = 0 ∧
      t.regs.rcx = 0 ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧
      t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 16) (BitVec.ofNat 64 (param a.input 16)) :=
    c.view.paramField e.geometry a.input (d := 16) (by decide) (by decide)
  have p23 := c.atPC (off := 78) pc
  let u24 := op31c9 s
  have r23 := site23 e p23
  have p24 : At a u24 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := op4989ec u24
  have r24 := site24 e p24
  have p25 : At a u25 83 := by
    refine ⟨?_,c.live,c.frame⟩
    change u24.rip + 3 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op49c1ec02 u25
  have r25 := site25 e p25
  have p26 : At a u26 87 := by
    refine ⟨?_,c.live,c.frame⟩
    change u25.rip + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 := op83e501 u26
  have r26 := site26 e p26
  have p27 : At a u27 90 := by
    refine ⟨?_,c.live,c.frame⟩
    change u26.rip + 3 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op483b6b10 u27
  have r27 := site27 e p27
  have p28 : At a u28 94 := by
    refine ⟨?_,c.live,c.frame⟩
    change u27.rip + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have r28 := site28 e p28
  have addr : u27.regs.rbx = connPtr a.input := c.conn
  have read : u27.mem.readSize .q (u27.regs.rbx + 16) = BitVec.ofNat 64 (param a.input 16) := by
    change s.mem.readSize .q (u27.regs.rbx + 16) = _
    rw [addr,read_word _ _ cell.fit,cell.read]
  have init : u27.regs.rbp = BitVec.ofNat 64 (initiator a.input) := by
    change (s.regs.rbp &&& 4294967295#64 &&& 1#64) &&& 4294967295#64 = _
    rw [BitVec.and_assoc,BitVec.and_assoc]
    change s.regs.rbp &&& 1 = _
    rw [id]; exact initiator_eq a.input
  have ord : u28.regs.r12 = BitVec.ofNat 64 (ordinal a.input) := by
    change s.regs.rbp >>> 2 = _
    rw [id,ordinal_eq]
  have bit : Cc.ne.eval u28.flags = decide (BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16)) := by
    change Cc.ne.eval (Flags.sub .q u27.regs.rbp (u27.mem.readSize .q (u27.regs.rbx+16)) u27.flags) = _
    rw [compare_ne,init,read]
  have path := (((((r23.append r24).append r25).append r26).append r27).append r28)
  let dest := if BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16) then 119 else 96
  let t := {u28 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,rfl,init,ord⟩
  have eq : op7517 u28 = t := by
    unfold op7517 t dest
    rw [bit,p28.pc]
    simp only [decide_eq_true_eq]
    by_cases h : BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16)
    · have dst : (buffers a).entry + BitVec.ofNat 64 94 + 2 + 23 =
          a.b.entry + 119 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,peer_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p23.pc,p24.pc,p25.pc,p26.pc,p27.pc,p28.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,addr] at path
  exact path

end Quic.PeerStream.X86_64
