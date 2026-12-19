import Proofs.QuicFrameStreamRISCV64Field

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

def saveLog (p : Buffers) (n : Nat) : List Event :=
  [⟨p.entry + 120, 4, [(.write, p.args .linuxRV + BitVec.ofNat 64 (8*n), 8)]⟩,
   ⟨p.entry + 122, 2, []⟩]

theorem saveField (e : Loaded load a) {xs : List Address} {k v : Address} {i : Nat}
    (q : Produced a xs k i v s) (pc : At (a := a) load s 120) (room : xs.length < 6) :
    ∃ t, Runs a (saveLog (buffers a) xs.length) s t ∧
      Reading a (xs ++ [v]) k i t ∧ At (a := a) load t 124 := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  have cell := e.geometry.args_fit (8*xs.length) (by omega) (by omega)
  let dest := (buffers a).args .linuxRV + BitVec.ofNat 64 (8*xs.length)
  have inc : dest + 8 = (buffers a).args .linuxRV + BitVec.ofNat 64 (8*(xs ++ [v]).length) := by
    unfold dest
    simp only [List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one,
      BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have ok : canWrite a.b dest 8 := ⟨by decide,cell.aligned,.inr (.inr cell.write)⟩
  let u := storeStep load.actualEntry 120 s (a.physical dest) 8 (v.setWidth 64)
  obtain ⟨r43,p44⟩ := one_store8 e pc (by decide) (base := 12) (src := 15) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ dest h.ptr q.result 0 rfl (BitVec.add_zero _) ok cell.aligned
  obtain ⟨frame,mem⟩ := store_at e c.frame p44.frame ok (off := 120) (w := v) rfl
  change At (a := a) load u 122 at p44
  obtain ⟨r44,p45⟩ := one_addi e p44 (by decide) (src := 12) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.ptr.storeKeep 8 rfl
  have ptr : reg s .x12 = dest := by
    have a12 : s.regs.get? .x12 = some dest := h.ptr
    simp [reg,a12]
  have run := r43.append r44
  have view : View a.b (bytes a u) (original a) := by
    rw [mem]; exact c.view.stack e.geometry cell.read _
  have words : Records .linuxRV a.b (bytes a u) (xs ++ [v]) := by
    rw [mem]; exact h.words.push e.geometry v room rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes a u) := by
    rw [mem]; exact spill_keep e c.spill (d := 8*xs.length) (by omega) _
  refine ⟨_,?_,⟨⟨⟨frame.mem p45.frame rfl,view,spill,(c.sp.storeKeep).regKeep (by decide)⟩,words,
    (h.state.storeKeep).regKeep (by decide),
    (h.packet.storeKeep).regKeep (by decide),
    (h.output.storeKeep).regKeep (by decide),
    (h.kind.storeKeep).regKeep (by decide),
    (h.stop.storeKeep).regKeep (by decide),
    (h.src.storeKeep).regKeep (by decide),
    ?_,
    (h.mask.storeKeep).regKeep (by decide),
    h.init.store.write⟩,(z.cursor.storeKeep).regKeep (by decide)⟩,p45⟩
  · simpa only [observe,saveLog,e.entry,e.width,ptr,List.cons_append,List.nil_append] using run
  · rw [← inc]; exact word_set (validReg _ (by decide)) _

end Quic.FrameStream.RISCV64
