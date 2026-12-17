import Proofs.QuicStreamNewRISCV64Prior

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def relativeLog (p : Buffers) : List Event :=
  [⟨p.entry + 170, 4, []⟩]

theorem relative_index (e : Loaded load a) (k : Building a i 9 s 170) :
    ∃ t, Runs a (relativeLog (buffers a) ++ indexEvents (buffers a)) s t ∧
      Control a (staged false a.input.layout (original a) (request a) i) t ∧ t.regs.get? .PC = some (address (buffers a).entry 188) ∧
      mappedBytes (mapping a t) (outputCell (buffers a)) 8 = BitVec.ofNat 64 i ∧
      HasWord t 9 (ptr (buffers a) a.input.layout.base.conn) := by
  let c := k.control
  have p60 := c.atPC e (off := 170) k.pc
  have r60 := one_sub e p60 (by decide) (lhs := 20) (rhs := 25) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ k.slot c.state rfl
  dsimp only at r60
  rw [show ptr (buffers a) (a.input.layout.base.slot i) - (buffers a).state = BitVec.ofNat 64 (a.input.layout.base.slot i) by unfold ptr; bv_omega] at r60
  let u61 := regStep load.actualEntry 170 s 5 (BitVec.ofNat 64 (a.input.layout.base.slot i))
  have p61 : At (a := a) load u61 174 := r60.2
  have val : HasWord u61 5 (BitVec.ofNat 64 (a.input.layout.base.slot i)) := word_set (validReg _ (by decide)) _
  have ctl : Control a (staged false a.input.layout (original a) (request a) i) u61 :=
    ⟨c.frame.mem p61.frame rfl,c.view,c.spill,c.sp.regKeep (by decide),c.state.regKeep (by decide)⟩
  have path : Runs a (relativeLog (buffers a)) s u61 := by
    have h := r60.1
    simp only [observe,e.width] at h
    rw [relativeLog,e.entry]
    exact h
  obtain ⟨t,r,rest⟩ := lookup_index e ctl (by rw [e.entry]; exact p61.pc) val
    (k.conn.regKeep (by decide)) (ready_index false (p := buffers a) a.input i) k.ok
  exact ⟨t,path.append r,rest⟩

def publishLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 188, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 190, 4, []⟩,
   ⟨p.entry + 194, 4, [(.write, ptr p l.base.conn + 2184, 8)]⟩]

theorem publish (e : Loaded load a) (c : Control a (staged false a.input.layout (original a) (request a) i) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 188))
    (got : mappedBytes (mapping a s) (outputCell (buffers a)) 8 = BitVec.ofNat 64 i)
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)) (ok : i < a.input.layout.count) :
    ∃ t, Runs a (publishLog (buffers a) a.input.layout) s t ∧
      Control a (install a.input.layout (original a) (request a) i) t ∧ t.regs.get? .PC = some (address (buffers a).entry 198) := by
  have p66 := c.atPC e (off := 188) pc
  have fit := (Resources.room (p := buffers a) a.input).connection
  have fitW : a.input.layout.base.conn + 2184 + 8 ≤ (buffers a).extent := by omega
  have bound : i < 2^64 := by
    have : a.input.layout.count ≤ 1048576 := a.input.input.bounds.streamBound
    omega
  have out := outputCell_fit e
  have r66 := one_load8 e p66 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r66
  rw [got] at r66
  let u67 := regStep load.actualEntry 188 s 10 (BitVec.ofNat 64 i)
  have p67 : At (a := a) load u67 190 := r66.2
  have v67 : HasWord u67 10 (BitVec.ofNat 64 i) := word_set (validReg _ (by decide)) _
  have own : HasWord u67 9 (ptr (buffers a) a.input.layout.base.conn) := conn.regKeep (by decide)
  have r67 := one_addi e p67 (by decide) (src := 9) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ own 2047 rfl
  let u68 := regStep load.actualEntry 190 u67 31 (ptr (buffers a) a.input.layout.base.conn + 2047)
  have p68 : At (a := a) load u68 194 := r67.2
  have base : HasWord u68 31 (ptr (buffers a) a.input.layout.base.conn + 2047) := word_set (validReg _ (by decide)) _
  have dst : ptr (buffers a) a.input.layout.base.conn + 2047 + 137 = ptr (buffers a) (a.input.layout.base.conn+2184) := by
    rw [BitVec.add_assoc]; exact ptr_add _ _ 2184
  have ea : ptr (buffers a) a.input.layout.base.conn + 2047 + 137 = ptr (buffers a) a.input.layout.base.conn + 2184 := by
    rw [BitVec.add_assoc]; rfl
  have scope : canWrite (buffers a) (ptr (buffers a) (a.input.layout.base.conn+2184)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := connAligned a; omega),.inl (e.geometry.state fitW (by decide))⟩
  have r68 := one_store8 e p68 (by decide) (base := 31) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 i) _
    base (v67.regKeep (by decide)) 137 rfl dst scope scope.2.1
  let u69 := storeStep load.actualEntry 194 u68 (a.physical (ptr (buffers a) (a.input.layout.base.conn+2184)))
    8 ((BitVec.ofNat 64 i).setWidth (8*8))
  have p69 : At (a := a) load u69 198 := r68.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u68) p68.frame rfl) (t := u69) p69.frame scope
    (off := 194) (w := BitVec.ofNat 64 i) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := u69) fitW bound mem
  have path := ((r66.1.append r67.1).append r68.1)
  simp only [observe,e.width,reg2 c.sp,reg31 base,ea,List.cons_append,List.nil_append] at path
  refine ⟨u69,?_,?_,by rw [e.entry]; exact p69.pc⟩
  · rw [publishLog,e.entry]; exact path
  · rw [← published false (p := buffers a) a.input.input.bounds]
    exact ⟨f,view,spill,((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep,((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep⟩

end Quic.StreamNew.RISCV64
