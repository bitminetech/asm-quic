import Proofs.QuicPeerStreamRISCV64Role

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def localCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 100, 4, [(.read,connPtr r + 2152,8)]⟩,
   ⟨p.entry + 102, 4, []⟩]

theorem localCheck (e : Loaded load a) (c : Shifted a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 100))
    (status : HasWord s 10 (0)) (null : HasWord s 13 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) (ord : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))) :
    ∃ t, Runs a (localCheckLog (buffers a) a.input) s t ∧ Shifted a (original a) t ∧
      bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if BitVec.ofNat 64 (ordinal a.input) < BitVec.ofNat 64 (param a.input 2152) then 186 else 106)) ∧
      HasWord t 10 (0) ∧
      HasWord t 13 (0) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧
      HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) := by
  have cell : Field a.b (bytes a s) (connPtr a.input + 2152) (BitVec.ofNat 64 (param a.input 2152)) :=
    c.view.paramField e.geometry a.input (d := 2152) (by decide) (by decide)
  have p38 := c.atPC e (off := 100) pc
  have addr : reg s .x9 = connPtr a.input + 2040 := by
    have h : s.regs.get? .x9 = some (connPtr a.input + 2040) := c.conn
    simp [reg,h]
  have eq : connPtr a.input + 2040 + 112 = connPtr a.input + 2152 := by bv_omega
  have r38 := one_load8 e p38 (by decide) (src := 9) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.conn 112 rfl (connPtr a.input + 2152) eq
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inl cell.insideState)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r38
  rw [mappedWord (a := a) (s := s) cell.fit rfl,cell.read] at r38
  let u39 := regStep load.actualEntry 100 s 14 (BitVec.ofNat 64 (param a.input 2152))
  have p39 : At (a := a) load u39 102 := r38.2
  have v39 : HasWord u39 14 (BitVec.ofNat 64 (param a.input 2152)) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p39 (by decide) (lhs := 19) (rhs := 14) (target := 186)
    (84) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (ord.regKeep (by decide)) v39 rfl
    (pc_relative _ _ rfl) (by decide)
  have cmp : (BitVec.ofNat 64 (ordinal a.input)).toNat < (BitVec.ofNat 64 (param a.input 2152)).toNat ↔ BitVec.ofNat 64 (ordinal a.input) < BitVec.ofNat 64 (param a.input 2152) := Iff.rfl
  by_cases h : BitVec.ofNat 64 (ordinal a.input) < BitVec.ofNat 64 (param a.input 2152)
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,cmp,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 102 u39 (address load.actualEntry 186)
    have atV : At (a := a) load v 186 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.output.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.conn.regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      jump_keeps (status.regKeep (by decide)) (by decide) (by decide),jump_keeps (null.regKeep (by decide)) (by decide) (by decide),jump_keeps (id.regKeep (by decide)) (by decide) (by decide),jump_keeps (ord.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := r38.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr,eq] at run
      unfold localCheckLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,cmp,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 102 u39
    have atV : At (a := a) load v 106 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.output.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.conn.regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      skip_keeps (status.regKeep (by decide)) (by decide) (by decide),skip_keeps (null.regKeep (by decide)) (by decide) (by decide),skip_keeps (id.regKeep (by decide)) (by decide) (by decide),skip_keeps (ord.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := r38.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr,eq] at run
      unfold localCheckLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

def limitCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 114, 2, [(.read,connPtr r + 2168,8)]⟩,
   ⟨p.entry + 116, 4, []⟩]

theorem limitCheck (e : Loaded load a) (c : Shifted a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 114))
    (status : HasWord s 10 (0)) (null : HasWord s 13 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) (ord : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))) :
    ∃ t, Runs a (limitCheckLog (buffers a) a.input) s t ∧ Shifted a (original a) t ∧
      bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if BitVec.ofNat 64 (param a.input 2168) ≤ BitVec.ofNat 64 (ordinal a.input) then 110 else 120)) ∧
      HasWord t 10 (0) ∧
      HasWord t 13 (0) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧
      HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) := by
  have cell : Field a.b (bytes a s) (connPtr a.input + 2168) (BitVec.ofNat 64 (param a.input 2168)) :=
    c.view.paramField e.geometry a.input (d := 2168) (by decide) (by decide)
  have p44 := c.atPC e (off := 114) pc
  have addr : reg s .x9 = connPtr a.input + 2040 := by
    have h : s.regs.get? .x9 = some (connPtr a.input + 2040) := c.conn
    simp [reg,h]
  have eq : connPtr a.input + 2040 + 128 = connPtr a.input + 2168 := by bv_omega
  have r44 := one_load8 e p44 (by decide) (src := 9) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.conn 128 rfl (connPtr a.input + 2168) eq
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inl cell.insideState)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r44
  rw [mappedWord (a := a) (s := s) cell.fit rfl,cell.read] at r44
  let u45 := regStep load.actualEntry 114 s 14 (BitVec.ofNat 64 (param a.input 2168))
  have p45 : At (a := a) load u45 116 := r44.2
  have v45 : HasWord u45 14 (BitVec.ofNat 64 (param a.input 2168)) := word_set (validReg _ (by decide)) _
  have br := one_branch e p45 (by decide) (lhs := 19) (rhs := 14) (target := 110)
    .ge (-6) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (ord.regKeep (by decide)) v45 rfl
    (pc_relative _ _ rfl) (by decide)
  have cmp : (BitVec.ofNat 64 (param a.input 2168)).toNat ≤ (BitVec.ofNat 64 (ordinal a.input)).toNat ↔ BitVec.ofNat 64 (param a.input 2168) ≤ BitVec.ofNat 64 (ordinal a.input) := Iff.rfl
  by_cases h : BitVec.ofNat 64 (param a.input 2168) ≤ BitVec.ofNat 64 (ordinal a.input)
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,cmp,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 116 u45 (address load.actualEntry 110)
    have atV : At (a := a) load v 110 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.output.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.conn.regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      jump_keeps (status.regKeep (by decide)) (by decide) (by decide),jump_keeps (null.regKeep (by decide)) (by decide) (by decide),jump_keeps (id.regKeep (by decide)) (by decide) (by decide),jump_keeps (ord.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := r44.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr,eq] at run
      unfold limitCheckLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,cmp,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 116 u45
    have atV : At (a := a) load v 120 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.output.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.conn.regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      skip_keeps (status.regKeep (by decide)) (by decide) (by decide),skip_keeps (null.regKeep (by decide)) (by decide) (by decide),skip_keeps (id.regKeep (by decide)) (by decide) (by decide),skip_keeps (ord.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := r44.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr,eq] at run
      unfold limitCheckLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

def openCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 120, 4, [(.read,connPtr r + 2160,8)]⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem openCheck (e : Loaded load a) (c : Shifted a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 120))
    (status : HasWord s 10 (0)) (null : HasWord s 13 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) (ord : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))) :
    ∃ t, Runs a (openCheckLog (buffers a) a.input) s t ∧ Shifted a (original a) t ∧
      bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if BitVec.ofNat 64 (ordinal a.input) < BitVec.ofNat 64 (param a.input 2160) then 186 else 128)) ∧
      HasWord t 10 (0) ∧
      HasWord t 13 (0) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧
      HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧
      HasWord t 20 (BitVec.ofNat 64 (param a.input 2160)) := by
  have cell : Field a.b (bytes a s) (connPtr a.input + 2160) (BitVec.ofNat 64 (param a.input 2160)) :=
    c.view.paramField e.geometry a.input (d := 2160) (by decide) (by decide)
  have p46 := c.atPC e (off := 120) pc
  have addr : reg s .x9 = connPtr a.input + 2040 := by
    have h : s.regs.get? .x9 = some (connPtr a.input + 2040) := c.conn
    simp [reg,h]
  have eq : connPtr a.input + 2040 + 120 = connPtr a.input + 2160 := by bv_omega
  have r46 := one_load8 e p46 (by decide) (src := 9) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.conn 120 rfl (connPtr a.input + 2160) eq
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inl cell.insideState)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r46
  rw [mappedWord (a := a) (s := s) cell.fit rfl,cell.read] at r46
  let u47 := regStep load.actualEntry 120 s 20 (BitVec.ofNat 64 (param a.input 2160))
  have p47 : At (a := a) load u47 124 := r46.2
  have v47 : HasWord u47 20 (BitVec.ofNat 64 (param a.input 2160)) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p47 (by decide) (lhs := 19) (rhs := 20) (target := 186)
    (62) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (ord.regKeep (by decide)) v47 rfl
    (pc_relative _ _ rfl) (by decide)
  have cmp : (BitVec.ofNat 64 (ordinal a.input)).toNat < (BitVec.ofNat 64 (param a.input 2160)).toNat ↔ BitVec.ofNat 64 (ordinal a.input) < BitVec.ofNat 64 (param a.input 2160) := Iff.rfl
  by_cases h : BitVec.ofNat 64 (ordinal a.input) < BitVec.ofNat 64 (param a.input 2160)
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,cmp,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 124 u47 (address load.actualEntry 186)
    have atV : At (a := a) load v 186 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.output.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.conn.regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      jump_keeps (status.regKeep (by decide)) (by decide) (by decide),jump_keeps (null.regKeep (by decide)) (by decide) (by decide),jump_keeps (id.regKeep (by decide)) (by decide) (by decide),jump_keeps (ord.regKeep (by decide)) (by decide) (by decide),jump_keeps v47 (by decide) (by decide)⟩
    · have run := r46.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr,eq] at run
      unfold openCheckLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,cmp,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 124 u47
    have atV : At (a := a) load v 128 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.output.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.conn.regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      skip_keeps (status.regKeep (by decide)) (by decide) (by decide),skip_keeps (null.regKeep (by decide)) (by decide) (by decide),skip_keeps (id.regKeep (by decide)) (by decide) (by decide),skip_keeps (ord.regKeep (by decide)) (by decide) (by decide),skip_keeps v47 (by decide) (by decide)⟩
    · have run := r46.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr,eq] at run
      unfold openCheckLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc


end Quic.PeerStream.RISCV64
