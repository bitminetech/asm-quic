import Proofs.QuicFrameStreamRISCV64Active

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 42, 2, [(.write, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 46, 2, []⟩,
   ⟨p.entry + 48, 4, []⟩]

theorem beginFields (e : Loaded load a) (k : Unpacked a s) (p18 : At (a := a) load s 42) :
    ∃ t, Runs a (beginLog (buffers a)) s t ∧
      Reading a [BitVec.ofNat 64 a.input.q.conn] 8 a.input.q.first t ∧ At (a := a) load t 50 := by
  have c := k.base
  have cell := e.geometry.args_fit 0 (by decide) (by decide)
  let dest := (buffers a).args .linuxRV + BitVec.ofNat 64 0
  let val := BitVec.ofNat 64 a.input.q.conn
  have pos : frameBase (buffers a) + 80 = dest := by
    unfold dest
    rw [args_eq]
    exact (BitVec.add_zero _).symm
  have ok : canWrite a.b dest 8 := ⟨by decide,cell.aligned,.inr (.inr cell.write)⟩
  let u19 := storeStep load.actualEntry 42 s (a.physical dest) 8 (val.setWidth (8*8))
  obtain ⟨r18,p19⟩ := one_store8 e p18 (by decide) (base := 2) (src := 7) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ dest c.sp k.conn 80 rfl pos ok cell.aligned
  obtain ⟨frame,mem⟩ := store_at e c.frame p19.frame ok (off := 42) (w := val) rfl
  change At (a := a) load u19 44 at p19
  have view : View a.b (bytes a u19) (original a) := by
    rw [mem]
    exact c.view.stack e.geometry cell.read _
  have words : Records .linuxRV a.b (bytes a u19) [val] := by
    rw [mem]
    exact (Records.empty _ _ _).push e.geometry _ (by decide) rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes a u19) := by
    rw [mem]
    exact spill_keep e c.spill (d := 0) (by decide) _
  have rhs19 : HasWord u19 18 (a.b.packet) := k.packet.storeKeep
  obtain ⟨r19,p20⟩ := one_add e p19 (by decide) (lhs := 0) (rhs := 18) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs19 rfl
  rw [show (0 : Address) + (a.b.packet) = a.b.packet from BitVec.zero_add _] at r19 p20
  let u20 := regStep load.actualEntry 44 u19 10 (a.b.packet)
  change At (a := a) load u20 46 at p20
  have lhs20 : HasWord u20 2 (frameBase (buffers a)) := (c.sp.storeKeep).regKeep (by decide)
  obtain ⟨r20,p21⟩ := one_addi e p20 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs20 88 rfl
  let u21 := regStep load.actualEntry 46 u20 12 (frameBase (buffers a) + 88)
  change At (a := a) load u21 48 at p21
  obtain ⟨r21,p22⟩ := one_addi e p21 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u22 := regStep load.actualEntry 48 u21 6 8
  change At (a := a) load u22 50 at p22
  have run := r18.append (r19.append (r20.append r21))
  simp only [observe,e.width,e.entry,reg2 c.sp,List.nil_append,List.cons_append] at run
  have ptr : HasWord u22 12 ((buffers a).args .linuxRV + BitVec.ofNat 64 (8*[val].length)) := by
    rw [args_eq,BitVec.add_assoc]
    exact (word_set (n := 12) (validReg _ (by decide)) _).regKeep (by decide)
  refine ⟨u22,?_,⟨⟨⟨frame.mem p22.frame rfl,view,spill,(((c.sp.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,words,
    (((k.state.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((k.packet.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((k.output.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((k.kind.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((k.stop.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide),
    ptr,word_set (validReg _ (by decide)) _,k.init.store.write.write.write⟩,
    (((k.first.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,p22⟩
  simpa only [beginLog,e.entry] using run

end Quic.FrameStream.RISCV64
