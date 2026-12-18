import Proofs.QuicOnStreamWriteRISCV64Tail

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

def linkedArena (a : Invocation) := placed a.b (original a) a.x.linked
def queuedArena (a : Invocation) := placed a.b (original a) a.x.queued

def attachLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 174, 4, [(.write,streamPtr p x + 72,8)]⟩,
   ⟨p.entry + 178, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 182, 4, [(.write,streamPtr p x + 88,8)]⟩]

theorem attach_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped .linuxRV a.b (attachLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.head.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.total.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 182) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.base.hit))) ?_
  exact Scoped.empty

theorem attach (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : HasWord s 19 (BitVec.ofNat 64 a.x.chunk))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 174)) (empty : a.x.tail = 0) :
    ∃ t, Runs a (attachLog a.b a.x) s t ∧ Control a (linkedArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 186) ∧ Active a t ∧ HasWord t 19 (BitVec.ofNat 64 a.x.chunk) := by
  have p59 := c.atPC e (off := 174) pc
  have ok : canWrite a.b (streamPtr a.b a.x + 72) 8 :=
    ⟨.inr (.inr rfl),q.head.aligned,.inl q.head.hit⟩
  have r59 := one_store8 e p59 (by decide) (base := 18) (src := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ live.ptr off 72 rfl
    rfl ok q.head.aligned
  let u60 := storeStep load.actualEntry 174 s (a.physical (streamPtr a.b a.x + 72)) 8
    ((BitVec.ofNat 64 a.x.chunk).setWidth 64)
  have p60 : At (a := a) load u60 178 := r59.2
  obtain ⟨f59,m59⟩ := store_at e c.frame p60.frame ok (t := u60)
    (w := BitVec.ofNat 64 a.x.chunk) (off := 174) rfl
  obtain ⟨firstView,same⟩ := q.head.store e.geometry (orig := original a)
    (r := a.x.copied) c.view q.small m59
  have read := q.total.read e.geometry (orig := original a) (r := withHead a.x) firstView
  rw [q.headTotal] at read
  have ptr : HasWord u60 18 (streamPtr a.b a.x) := live.ptr.storeKeep
  have hit := q.total.hit
  have align := q.total.aligned
  have fit := q.total.fit e.geometry
  have r60 := one_load8 e p60 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 96 rfl (streamPtr a.b a.x + 96) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r60
  rw [mappedWord (a := a) (s := u60) fit (show bytes a u60 = bytes a u60 from rfl),read] at r60
  let u61 := regStep load.actualEntry 178 u60 5 (BitVec.ofNat 64 a.x.written)
  have p61 : At (a := a) load u61 182 := r60.2
  have v61 : HasWord u61 5 (BitVec.ofNat 64 a.x.written) := word_set (validReg _ (by decide)) _
  have value : HasWord u61 5 (BitVec.ofNat 64 (a.x.written)) := by
    exact v61
  have ptr2 : HasWord u61 18 (streamPtr a.b a.x) := (ptr.regKeep (by decide))
  have ok2 : canWrite a.b (streamPtr a.b a.x + 88) 8 :=
    ⟨.inr (.inr rfl),q.base.aligned,.inl q.base.hit⟩
  have r61 := one_store8 e p61 (by decide) (base := 18) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr2 value 88 rfl
    rfl ok2 q.base.aligned
  let u62 := storeStep load.actualEntry 182 u61 (a.physical (streamPtr a.b a.x + 88)) 8
    ((BitVec.ofNat 64 (a.x.written)).setWidth 64)
  have p62 : At (a := a) load u62 186 := r61.2
  obtain ⟨f61,m61⟩ := store_at e (f59.mem p61.frame rfl) p62.frame ok2 (t := u62)
    (w := BitVec.ofNat 64 (a.x.written)) (off := 182) rfl
  obtain ⟨view,after⟩ := q.base.store e.geometry firstView
    (w := a.x.written) (by have := q.written;omega) m61
  have spill := carry_stack e _ c (t := u62) (same.trans after)
  have linked : View a.b (bytes a u62) (linkedArena a) := by
    rw [linkedArena,Input.linked,if_pos empty]; exact view
  refine ⟨u62,?_,⟨f61,linked,spill,
    (c.sp.storeKeep.regKeep (by decide)).storeKeep,(c.state.storeKeep.regKeep (by decide)).storeKeep,(c.event.storeKeep.regKeep (by decide)).storeKeep⟩,
    by rw [e.entry];exact p62.pc,⟨ptr2.storeKeep,(live.count.storeKeep.regKeep (by decide)).storeKeep⟩,(off.storeKeep.regKeep (by decide)).storeKeep⟩
  have run := ((r59.1.append r60.1).append r61.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,reg18 live.ptr,reg18 ptr,reg18 ptr2] at run
  rw [attachLog,e.entry];exact run

end Quic.OnStreamWrite.RISCV64
