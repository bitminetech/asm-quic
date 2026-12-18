import Proofs.QuicOnStreamFrameRISCV64Packed

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def packLog (p : Buffers) : List Event :=
  [⟨p.entry + 138, 4, []⟩,
   ⟨p.entry + 142, 4, [(.read, p.request + 32, 8)]⟩,
   ⟨p.entry + 146, 2, []⟩,
   ⟨p.entry + 148, 4, [(.write, frameBase p + 112, 8)]⟩,
   ⟨p.entry + 150, 2, [(.write, frameBase p + 120, 8)]⟩,
   ⟨p.entry + 152, 4, [(.write, frameBase p + 128, 8)]⟩,
   ⟨p.entry + 154, 2, [(.write, frameBase p + 136, 8)]⟩]

theorem pack (e : Loaded load a) (k : Clipped a s 138)
    (slot : wordAt (bytes a s) (a.b.output+8) = selected a.input)
    :
    ∃ t, Runs a (packLog a.b) s t ∧ PackedState a (bytes a s) t := by
  have c := k.base
  have g := e.geometry
  have req := requestCell g 32 (by decide) (by decide)
  have p47 := c.atPC e k.pc
  have a0 := (argLocal g (d := 0) (by decide) (by decide)).1
  have pos0 : frameBase (buffers a) + 112 = arg a.b .linuxRV 0 := by
    rw [argPos]
    rfl
  have a8 := (argLocal g (d := 8) (by decide) (by decide)).1
  have pos8 : frameBase (buffers a) + 120 = arg a.b .linuxRV 8 := by
    rw [argPos]
    rfl
  have a16 := (argLocal g (d := 16) (by decide) (by decide)).1
  have pos16 : frameBase (buffers a) + 128 = arg a.b .linuxRV 16 := by
    rw [argPos]
    rfl
  have a24 := (argLocal g (d := 24) (by decide) (by decide)).1
  have pos24 : frameBase (buffers a) + 136 = arg a.b .linuxRV 24 := by
    rw [argPos]
    rfl
  obtain ⟨r47,p48⟩ := one_sub e p47 (by decide) (lhs := 5) (rhs := 21) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ k.current k.offset rfl
  let u48 := regStep load.actualEntry 138 s 6 (cursor a.input - first a.input)
  change At (a := a) load u48 142 at p48

  have x48 : HasWord u48 18 a.b.request := k.inputAddr.regKeep (by decide)
  have val48 : mappedBytes (mapping a u48) (a.b.request+32) 8 = skipWord a.input :=
    (mappedWord req.fit (show bytes a s = _ from rfl)).trans (skipRead a.input g (Framed.requestSame e c.frame))
  obtain ⟨r48,p49⟩ := one_load8 e p48 (by decide) (src := 18) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x48 32 rfl _
    (show a.b.request+sign_extend (m := 64) (32#12) = a.b.request+32 from rfl)
    ⟨by decide,req.align,.inl req.hit⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val48] at r48 p49
  let u49 := regStep load.actualEntry 142 u48 7 (skipWord a.input)
  change At (a := a) load u49 146 at p49
  have lhs49 : HasWord u49 6 (cursor a.input - first a.input) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs49 : HasWord u49 7 (skipWord a.input) := word_set (n := 7) (validReg _ (by decide)) _
  obtain ⟨r49,p50⟩ := one_add e p49 (by decide) (lhs := 6) (rhs := 7) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs49 rhs49 rfl
  let u50 := regStep load.actualEntry 146 u49 6 (cursor a.input - first a.input + skipWord a.input)
  change At (a := a) load u50 148 at p50

  have sh : HasWord u50 6 (shift a.input) := by
    rw [shift,BitVec.add_comm]
    exact word_set (validReg _ (by decide)) _
  have sp50 : HasWord u50 2 (frameBase (buffers a)) := (((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have f50 := c.frame.mem p50.frame rfl
  have src50 : HasWord u50 23 (selected a.input) := ((((k.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have can50 : canWrite a.b (arg a.b .linuxRV 0) 8 :=
    ⟨by decide,a0.cell.aligned,.inr (.inr a0.cell.write)⟩
  obtain ⟨r50,p51⟩ := one_store8 e p50 (by decide) (base := 2) (src := 23)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp50 src50 112 rfl pos0 can50 a0.cell.aligned
  let u51 := storeStep load.actualEntry 148 u50 (a.physical (arg a.b .linuxRV 0)) 8 (selected a.input)
  change At (a := a) load u51 150 at p51
  have sp51 : HasWord u51 2 (frameBase (buffers a)) := sp50.storeKeep
  obtain ⟨f51,m0⟩ := store_at e f50 p51.frame can50 (off := 148) (w := selected a.input) rfl
  have src51 : HasWord u51 5 (cursor a.input) := ((((k.current).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep
  have can51 : canWrite a.b (arg a.b .linuxRV 8) 8 :=
    ⟨by decide,a8.cell.aligned,.inr (.inr a8.cell.write)⟩
  obtain ⟨r51,p52⟩ := one_store8 e p51 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp51 src51 120 rfl pos8 can51 a8.cell.aligned
  let u52 := storeStep load.actualEntry 150 u51 (a.physical (arg a.b .linuxRV 8)) 8 (cursor a.input)
  change At (a := a) load u52 152 at p52
  have sp52 : HasWord u52 2 (frameBase (buffers a)) := sp51.storeKeep
  obtain ⟨f52,m8⟩ := store_at e f51 p52.frame can51 (off := 150) (w := cursor a.input) rfl
  have src52 : HasWord u52 22 (stop a.input) := ((((k.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep
  have can52 : canWrite a.b (arg a.b .linuxRV 16) 8 :=
    ⟨by decide,a16.cell.aligned,.inr (.inr a16.cell.write)⟩
  obtain ⟨r52,p53⟩ := one_store8 e p52 (by decide) (base := 2) (src := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp52 src52 128 rfl pos16 can52 a16.cell.aligned
  let u53 := storeStep load.actualEntry 152 u52 (a.physical (arg a.b .linuxRV 16)) 8 (stop a.input)
  change At (a := a) load u53 154 at p53
  have sp53 : HasWord u53 2 (frameBase (buffers a)) := sp52.storeKeep
  obtain ⟨f53,m16⟩ := store_at e f52 p53.frame can52 (off := 152) (w := stop a.input) rfl
  have src53 : HasWord u53 6 (shift a.input) := sh.storeKeep.storeKeep.storeKeep
  have can53 : canWrite a.b (arg a.b .linuxRV 24) 8 :=
    ⟨by decide,a24.cell.aligned,.inr (.inr a24.cell.write)⟩
  obtain ⟨r53,p54⟩ := one_store8 e p53 (by decide) (base := 2) (src := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp53 src53 136 rfl pos24 can53 a24.cell.aligned
  let u54 := storeStep load.actualEntry 154 u53 (a.physical (arg a.b .linuxRV 24)) 8 (shift a.input)
  change At (a := a) load u54 156 at p54
  have sp54 : HasWord u54 2 (frameBase (buffers a)) := sp53.storeKeep
  obtain ⟨f54,m24⟩ := store_at e f53 p54.frame can53 (off := 154) (w := shift a.input) rfl

  have eq : bytes a u54 = putFour .linuxRV a.input (bytes a s) := by rw [m24,m16,m8,m0]; rfl
  obtain ⟨spill,view,ans⟩ := savedFour g a.input (spillApart e) c.spill
  rw [← eq] at spill view ans
  refine ⟨u54,?_,⟨⟨f54,view,spill,sp54⟩,?_,
    ((((k.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.payload).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.inputAddr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.offset).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,
    ((((k.ptr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep.storeKeep.storeKeep,ans.trans slot,?_⟩⟩
  · have path := r47.append (r48.append (r49.append (r50.append (r51.append (r52.append (r53))))))
    simp only [observe,e.width,reg18 x48,reg2 sp50,reg2 sp51,reg2 sp52,reg2 sp53,List.cons_append,List.nil_append] at path
    unfold packLog
    rw [e.located.entry]
    exact path
  · rw [e.entry]; exact p54.pc
  · rw [eq]; exact packedFour g _ _

end Quic.OnStreamFrame.RISCV64
