import Proofs.QuicFrameStreamArguments
import Proofs.QuicFrameStreamRISCV64Front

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


def countWords (q : Request) (h : Header) :=
  partialWords q h ++ [BitVec.ofNat 64 h.count]

structure Counted (a : Invocation) (h : Header) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) (countWords a.input.q h)
  answer : decoded a.input = some h
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  kind : HasWord s 20 (BitVec.ofNat 64 a.input.q.kind)
  cursor : HasWord s 5 (BitVec.ofNat 64 h.cursor)
  length : HasWord s 28 (BitVec.ofNat 64 h.count)
  init : Initialized s

def countLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 2, [(.write, frameBase p + 104, 8)]⟩]

theorem writeCount (e : Loaded load a) {h : Header} (d : Chosen a h s) (p : At (a := a) load s 154) :
    ∃ t, Runs a (countLog (buffers a)) s t ∧ Counted a h t ∧ At (a := a) load t 156 := by
  have c := d.base
  have cell := e.geometry.args_fit 24 (by decide) (by decide)
  let dest := (buffers a).args .linuxRV + BitVec.ofNat 64 24
  let val := BitVec.ofNat 64 h.count
  have pos : frameBase (buffers a) + 104 = dest := by
    unfold dest
    rw [args_eq,BitVec.add_assoc]
    rfl
  have ok : canWrite a.b dest 8 := ⟨by decide,cell.aligned,.inr (.inr cell.write)⟩
  let u := storeStep load.actualEntry 154 s (a.physical dest) 8 (val.setWidth 64)
  obtain ⟨run,pu⟩ := one_store8 e p (by decide) (base := 2) (src := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ dest c.sp d.length 104 rfl pos ok cell.aligned
  obtain ⟨frame,mem⟩ := store_at e c.frame pu.frame ok (off := 154) (w := val) rfl
  have view : View a.b (bytes a u) (original a) := by
    rw [mem]; exact c.view.stack e.geometry cell.read _
  have words : Records .linuxRV a.b (bytes a u) (countWords a.input.q h) := by
    rw [mem]; exact d.words.push e.geometry val (by simp [partialWords]) rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes a u) := by
    rw [mem]; exact spill_keep e c.spill (d := 24) (by decide) val
  refine ⟨u,?_,⟨⟨frame,view,spill,c.sp.storeKeep⟩,words,d.answer,
    d.state.storeKeep,d.packet.storeKeep,d.output.storeKeep,d.kind.storeKeep,d.cursor.storeKeep,d.length.storeKeep,d.init.store⟩,pu⟩
  simpa [observe,countLog,e.entry,e.width,reg2 c.sp] using run

end Quic.FrameStream.RISCV64
