import Proofs.QuicOnStreamWriteRISCV64Attach

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def publishLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 186, 4, [(.write,streamPtr p x + 80,8)]⟩,
   ⟨p.entry + 190, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 194, 2, []⟩,
   ⟨p.entry + 196, 4, [(.write,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 200, 4, []⟩]

theorem publish_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped .linuxRV a.b (publishLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.tail.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.total.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 194) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.total.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (linkedArena a) s) (live : Active a s) (off : HasWord s 19 (BitVec.ofNat 64 a.x.chunk))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 186)) :
    ∃ t, Runs a (publishLog a.b a.x) s t ∧ Control a (queuedArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 216) := by
  have p62 := c.atPC e (off := 186) pc
  have ok : canWrite a.b (streamPtr a.b a.x + 80) 8 :=
    ⟨.inr (.inr rfl),q.tail.aligned,.inl q.tail.hit⟩
  have r62 := one_store8 e p62 (by decide) (base := 18) (src := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ live.ptr off 80 rfl
    rfl ok q.tail.aligned
  let u63 := storeStep load.actualEntry 186 s (a.physical (streamPtr a.b a.x + 80)) 8
    ((BitVec.ofNat 64 a.x.chunk).setWidth 64)
  have p63 : At (a := a) load u63 190 := r62.2
  obtain ⟨f62,m62⟩ := store_at e c.frame p63.frame ok (t := u63)
    (w := BitVec.ofNat 64 a.x.chunk) (off := 186) rfl
  obtain ⟨firstView,same⟩ := q.tail.store e.geometry (orig := original a)
    (r := a.x.linked) c.view q.small m62
  have read := q.total.read e.geometry (orig := original a) (r := withTail a.x) firstView
  rw [q.tailTotal] at read
  have ptr : HasWord u63 18 (streamPtr a.b a.x) := live.ptr.storeKeep
  have hit := q.total.hit
  have align := q.total.aligned
  have fit := q.total.fit e.geometry
  have r63 := one_load8 e p63 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 96 rfl (streamPtr a.b a.x + 96) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r63
  rw [mappedWord (a := a) (s := u63) fit (show bytes a u63 = bytes a u63 from rfl),read] at r63
  let u64 := regStep load.actualEntry 190 u63 5 (BitVec.ofNat 64 a.x.written)
  have p64 : At (a := a) load u64 194 := r63.2
  have v64 : HasWord u64 5 (BitVec.ofNat 64 a.x.written) := word_set (validReg _ (by decide)) _
  have r64 := one_add e p64 (by decide) (lhs := 5) (rhs := 22) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v64 (live.count.storeKeep.regKeep (by decide)) rfl
  let u65 := regStep load.actualEntry 194 u64 5 (BitVec.ofNat 64 a.x.written + BitVec.ofNat 64 a.x.count)
  have p65 : At (a := a) load u65 196 := r64.2
  have v65 : HasWord u65 5 (BitVec.ofNat 64 a.x.written + BitVec.ofNat 64 a.x.count) := word_set (validReg _ (by decide)) _
  have value : HasWord u65 5 (BitVec.ofNat 64 (a.x.written + a.x.count)) := by
    rw [BitVec.ofNat_add];exact v65
  have ptr2 : HasWord u65 18 (streamPtr a.b a.x) := ((ptr.regKeep (by decide)).regKeep (by decide))
  have ok2 : canWrite a.b (streamPtr a.b a.x + 96) 8 :=
    ⟨.inr (.inr rfl),q.total.aligned,.inl q.total.hit⟩
  have r65 := one_store8 e p65 (by decide) (base := 18) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr2 value 96 rfl
    rfl ok2 q.total.aligned
  let u66 := storeStep load.actualEntry 196 u65 (a.physical (streamPtr a.b a.x + 96)) 8
    ((BitVec.ofNat 64 (a.x.written + a.x.count)).setWidth 64)
  have p66 : At (a := a) load u66 200 := r65.2
  obtain ⟨f65,m65⟩ := store_at e (f62.mem p65.frame rfl) p66.frame ok2 (t := u66)
    (w := BitVec.ofNat 64 (a.x.written + a.x.count)) (off := 196) rfl
  have r66 := one_jal e p66 (dest := 216) (by decide) 16 rfl
    (pc_relative _ _ rfl) (by decide)
  let u67 := jumpStep load.actualEntry 200 u66 (address load.actualEntry 216)
  have p67 : At (a := a) load u67 216 := r66.2
  obtain ⟨view,after⟩ := q.total.store e.geometry firstView
    q.written m65
  have spill := carry_stack e _ c (t := u67) (same.trans after)
  refine ⟨u67,?_,⟨f65.mem p67.frame rfl,view,spill,
    jump_keeps (((c.sp.storeKeep.regKeep (by decide)).regKeep (by decide)).storeKeep) (by decide) (by decide),jump_keeps (((c.state.storeKeep.regKeep (by decide)).regKeep (by decide)).storeKeep) (by decide) (by decide),jump_keeps (((c.event.storeKeep.regKeep (by decide)).regKeep (by decide)).storeKeep) (by decide) (by decide)⟩,
    by rw [e.entry];exact p67.pc⟩
  have run := ((((r62.1.append r63.1).append r64.1).append r65.1).append r66.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,reg18 live.ptr,reg18 ptr,reg18 ptr2] at run
  rw [publishLog,e.entry];exact run

end Quic.OnStreamWrite.RISCV64
