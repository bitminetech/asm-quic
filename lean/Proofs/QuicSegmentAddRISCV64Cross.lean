import Proofs.QuicSegmentAddRISCV64ReadNode


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x-y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x-y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


def callStep (base : Address) (off : Nat) (dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call (e : Loaded load a) {i : Nat} (h : At (a := a) load s i)
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt i)) =
      .JAL (delta, r 1)) (dest : Address)
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = dest)
    (align : dest.toNat % 4 = 0) :
    let t := callStep load.actualEntry i dest s
    Runs a [observe (address load.actualEntry i) i s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (address (buffers a).entry (i+4)) := by
  let st := stage load.actualEntry i s
  have f := h.frame.trans (stage_frame a load.actualEntry i s)
  have pc : st.regs.get? .PC = some (address load.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address load.actualEntry (i+4)) := by
    unfold st stage
    rw [read_put,address,address,width,BitVec.add_assoc,BitVec.ofNat_add]
  have aligned : Sail.BitVec.access dest 0 = 0#1 := halfword_aligned_of_toNat _ (by omega)
  rw [e.entry] at target
  change address load.actualEntry i + sign_extend (m := 64) delta = dest at target
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.controls _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨ran,read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
  rw [e.entry]
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem HasWord.callKeep {k i : Nat} {v dest base : Address}
    (h : HasWord s k v) (diff : xreg k ≠ .x1) : HasWord (callStep base i dest s) k v := by
  have p : xreg k ≠ .PC := by unfold xreg; split <;> decide
  have n : xreg k ≠ .nextPC := by unfold xreg; split <;> decide
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test,callStep,stage,read_put_other _ _ _ _ p,read_put_other _ _ _ _ n,
    read_put_other _ _ _ _ diff] using h



variable {pos anchor node edge : Nat} {m : Bytes}

theorem sourceStep (q : Request) (a : Address) (low : q.start ≤ pos) (le : pos ≤ edge) :
    a + BitVec.ofNat 64 (q.source pos) + (BitVec.ofNat 64 edge - BitVec.ofNat 64 pos) =
    a + BitVec.ofNat 64 (q.source edge) := by
  have eq : q.source edge + pos = q.source pos + edge := by unfold Request.source;omega
  have h := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add,BitVec.ofNat_add] at h
  bv_omega

def crossLog (b : Buffers) : List Event :=
  [⟨b.entry + 98,4,[]⟩,
   ⟨b.entry + 102,2,[]⟩,
   ⟨b.entry + 104,4,[]⟩]

theorem crossScope (e : Loaded load a) :
    Scoped .linuxRV a.b (crossLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 98) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 102) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem cross (e : Loaded load a) (c : Inspect a s m pos anchor node 98)
    (low : a.x.request.start ≤ pos) (le : pos ≤ edge)
    (high : HasWord s 7 (BitVec.ofNat 64 edge)) :
    ∃ t, Runs a (crossLog a.b) s t ∧ Iteration a t 106 m edge anchor ∧
      HasWord t 5 (a.b.state + BitVec.ofNat 64 (node)) := by
  have it := c.link.iter
  have h := it.active
  have p33 : At (a := a) load s 98 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs33 : HasWord s 7 (BitVec.ofNat 64 edge) := high
  have rhs33 : HasWord s 19 (BitVec.ofNat 64 pos) := it.position
  obtain ⟨r33,p34⟩ := one_sub e p33 (by decide) (lhs := 7) (rhs := 19) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs33 rhs33 rfl
  let u34 := regStep load.actualEntry 98 s 28 (BitVec.ofNat 64 edge - BitVec.ofNat 64 pos)
  change At (a := a) load u34 102 at p34
  have lhs34 : HasWord u34 20 (a.b.data + BitVec.ofNat 64 (a.x.request.source pos)) := (it.source).regKeep (by decide)
  have rhs34 : HasWord u34 28 ((BitVec.ofNat 64 edge - BitVec.ofNat 64 pos)) := word_set (n := 28) (validReg _ (by decide)) _
  obtain ⟨r34,p35⟩ := one_add e p34 (by decide) (lhs := 20) (rhs := 28) (dst := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs34 rhs34 rfl
  let u35 := regStep load.actualEntry 102 u34 20 (a.b.data + BitVec.ofNat 64 (a.x.request.source pos) + (BitVec.ofNat 64 edge - BitVec.ofNat 64 pos))
  change At (a := a) load u35 104 at p35
  have rhs35 : HasWord u35 7 (BitVec.ofNat 64 edge) := ((high).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r35,p36⟩ := one_add e p35 (by decide) (lhs := 0) (rhs := 7) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs35 rfl
  rw [show (0 : Address) + (BitVec.ofNat 64 edge) = BitVec.ofNat 64 edge from BitVec.zero_add _] at r35 p36
  let u36 := regStep load.actualEntry 104 u35 19 (BitVec.ofNat 64 edge)
  change At (a := a) load u36 106 at p36
  have run := r33.append (r34.append (r35))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨u36,?_,⟨⟨?_,h.frame.mem p36.frame rfl,?_,h.bank,?_⟩,?_,?_,word_set (n := 19) (validReg _ (by decide)) _,?_,?_,it.arena⟩,?_⟩
  · unfold crossLog
    rw [e.entry];exact run
  · rw [e.entry];exact p36.pc
  · exact (((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((it.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((it.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · rw [← sourceStep _ _ low le]
    exact (word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)
  · exact (((it.link).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.addr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

def followLog (b : Buffers) : List Event :=
  [⟨b.entry + 106,2,[]⟩,
   ⟨b.entry + 108,4,[]⟩]

theorem followScope (e : Loaded load a) :
    Scoped .linuxRV a.b (followLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 106) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem follow (e : Loaded load a) (it : Iteration a s 106 m pos anchor)
    (addr : HasWord s 5 (a.b.state + BitVec.ofNat 64 (node))) :
    ∃ t, Runs a (followLog a.b) s t ∧ Iteration a t 60 m pos node := by
  have h := it.active
  have p36 : At (a := a) load s 106 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs36 : HasWord s 5 (a.b.state + BitVec.ofNat 64 (node)) := addr
  obtain ⟨r36,p37⟩ := one_add e p36 (by decide) (lhs := 0) (rhs := 5) (dst := 22)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs36 rfl
  rw [show (0 : Address) + (a.b.state + BitVec.ofNat 64 (node)) = a.b.state + BitVec.ofNat 64 (node) from BitVec.zero_add _] at r36 p37
  let u37 := regStep load.actualEntry 106 s 22 (a.b.state + BitVec.ofNat 64 (node))
  change At (a := a) load u37 108 at p37
  obtain ⟨r37,next⟩ := one_jal e p37 (by decide) (dest := 60)
    (-48) rfl (pc_relative _ _ rfl) (by decide)
  have run := r36.append (r37)
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨jumpStep load.actualEntry 108 u37 (address load.actualEntry 60),?_,⟨?_,h.frame.mem next.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩
  · unfold followLog
    rw [e.entry];exact run
  · rw [e.entry];exact next.pc
  · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((it.state).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((it.limit).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((it.position).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((it.source).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (word_set (n := 22) (validReg _ (by decide)) _) (by decide) (by decide)

end Quic.SegmentAdd.RISCV64
