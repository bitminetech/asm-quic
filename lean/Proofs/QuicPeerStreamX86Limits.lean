import Proofs.QuicPeerStreamX86Role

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

def localCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 96, 7, [(.read,connPtr r + 2152,8)]⟩,
   ⟨p.entry + 103, 2, []⟩]

theorem localCheck {limit : Address} (given : BitVec.ofNat 64 (param a.input 2152) = limit) (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 96)
    (status : s.regs.rax = 0) (null : s.regs.rcx = 0)
    (id : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)) (ord : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)) :
    ∃ t, Runs a (localCheckLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 (ordinal a.input) < limit then 217 else 105) ∧
      t.regs.rax = 0 ∧
      t.regs.rcx = 0 ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧
      t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 2152) (BitVec.ofNat 64 (param a.input 2152)) :=
    c.view.paramField e.geometry a.input (d := 2152) (by decide) (by decide)
  rw [given] at cell
  have ptr : s.regs.rbx = connPtr a.input := c.conn
  have p29 := c.atPC (off := 96) pc
  let u30 := op4c3ba368080000 s
  have r29 := site29 e p29
  have p30 : At a u30 103 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have r30 := site30 e p30
  have read : s.mem.readSize .q (s.regs.rbx + 2152) = limit := by
    change s.mem.readSize .q (s.regs.rbx + 2152) = _
    rw [ptr,read_word s.mem _ cell.fit,cell.read]
  have bit : Cc.b.eval u30.flags = decide (BitVec.ofNat 64 (ordinal a.input) < limit) := by
    change Cc.b.eval (Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx + 2152)) s.flags) = _
    rw [Quic.RxLimits.X86_64.cmp_b,ord,read]
  have path := (r29.append r30)
  let dest := if BitVec.ofNat 64 (ordinal a.input) < limit then 217 else 105
  let t := {u30 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,null,id,ord⟩
  have eq : op7270 u30 = t := by
    unfold op7270 t dest
    rw [bit,p30.pc]
    simp only [decide_eq_true_eq]
    by_cases h : BitVec.ofNat 64 (ordinal a.input) < limit
    · have dst : (buffers a).entry + BitVec.ofNat 64 103 + 2 + 112 =
          a.b.entry + 217 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,publish_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p29.pc,p30.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,ptr] at path
  exact path

def limitCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 119, 7, [(.read,connPtr r + 2168,8)]⟩,
   ⟨p.entry + 126, 2, []⟩]

theorem limitCheck {limit : Address} (given : BitVec.ofNat 64 (param a.input 2168) = limit) (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 119)
    (status : s.regs.rax = 0) (null : s.regs.rcx = 0)
    (id : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)) (ord : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)) :
    ∃ t, Runs a (limitCheckLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if limit ≤ BitVec.ofNat 64 (ordinal a.input) then 112 else 128) ∧
      t.regs.rax = 0 ∧
      t.regs.rcx = 0 ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧
      t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 2168) (BitVec.ofNat 64 (param a.input 2168)) :=
    c.view.paramField e.geometry a.input (d := 2168) (by decide) (by decide)
  rw [given] at cell
  have ptr : s.regs.rbx = connPtr a.input := c.conn
  have p35 := c.atPC (off := 119) pc
  let u36 := op4c3ba378080000 s
  have r35 := site35 e p35
  have p36 : At a u36 126 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have r36 := site36 e p36
  have read : s.mem.readSize .q (s.regs.rbx + 2168) = limit := by
    change s.mem.readSize .q (s.regs.rbx + 2168) = _
    rw [ptr,read_word s.mem _ cell.fit,cell.read]
  have bit : Cc.ae.eval u36.flags = decide (limit ≤ BitVec.ofNat 64 (ordinal a.input)) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx + 2168)) s.flags) = _
    rw [Quic.RxLimits.X86_64.cmp_ae,ord,read]
  have path := (r35.append r36)
  let dest := if limit ≤ BitVec.ofNat 64 (ordinal a.input) then 112 else 128
  let t := {u36 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,null,id,ord⟩
  have eq : op73f0 u36 = t := by
    unfold op73f0 t dest
    rw [bit,p36.pc]
    simp only [decide_eq_true_eq]
    by_cases h : limit ≤ BitVec.ofNat 64 (ordinal a.input)
    · have dst : (buffers a).entry + BitVec.ofNat 64 126 + 2 + (-16) =
          a.b.entry + 112 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,reject_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p35.pc,p36.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,ptr] at path
  exact path

def openCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 128, 7, [(.read,connPtr r + 2160,8)]⟩,
   ⟨p.entry + 135, 3, []⟩,
   ⟨p.entry + 138, 2, []⟩]

theorem openCheck {limit : Address} (given : BitVec.ofNat 64 (param a.input 2160) = limit) (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 128)
    (status : s.regs.rax = 0) (null : s.regs.rcx = 0)
    (id : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)) (ord : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)) :
    ∃ t, Runs a (openCheckLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 (ordinal a.input) < limit then 217 else 140) ∧
      t.regs.rax = 0 ∧
      t.regs.rcx = 0 ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧
      t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧
      t.regs.r14 = limit := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 2160) (BitVec.ofNat 64 (param a.input 2160)) :=
    c.view.paramField e.geometry a.input (d := 2160) (by decide) (by decide)
  rw [given] at cell
  have ptr : s.regs.rbx = connPtr a.input := c.conn
  have p37 := c.atPC (off := 128) pc
  let u38 := op4c8bb370080000 s
  have r37 := site37 e p37
  have p38 : At a u38 135 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 := op4d39f4 u38
  have r38 := site38 e p38
  have p39 : At a u39 138 := by
    refine ⟨?_,c.live,c.frame⟩
    change u38.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have r39 := site39 e p39
  have read : u38.regs.r14 = limit := by
    change s.mem.readSize .q (s.regs.rbx + 2160) = _
    rw [ptr,read_word s.mem _ cell.fit,cell.read]
  have bit : Cc.b.eval u39.flags = decide (BitVec.ofNat 64 (ordinal a.input) < limit) := by
    change Cc.b.eval (Flags.sub .q s.regs.r12 (u38.regs.r14) s.flags) = _
    rw [Quic.RxLimits.X86_64.cmp_b,ord,read]
  have path := ((r37.append r38).append r39)
  let dest := if BitVec.ofNat 64 (ordinal a.input) < limit then 217 else 140
  let t := {u39 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,null,id,ord,read⟩
  have eq : op724d u39 = t := by
    unfold op724d t dest
    rw [bit,p39.pc]
    simp only [decide_eq_true_eq]
    by_cases h : BitVec.ofNat 64 (ordinal a.input) < limit
    · have dst : (buffers a).entry + BitVec.ofNat 64 138 + 2 + 77 =
          a.b.entry + 217 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,publish_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p37.pc,p38.pc,p39.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,ptr] at path
  exact path


end Quic.PeerStream.X86_64
