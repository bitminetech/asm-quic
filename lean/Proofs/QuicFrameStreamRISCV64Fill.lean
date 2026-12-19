import Proofs.QuicFrameStreamRISCV64Split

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


structure Filled (a : Invocation) (h : Header) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) (argsWords a.input.q h)
  answer : decoded a.input = some h
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  cursor : HasWord s 5 (BitVec.ofNat 64 h.cursor)
  next : HasWord s 21 (BitVec.ofNat 64 h.next)
  init : Initialized s

def fillLog (p : Buffers) : List Event :=
  [⟨p.entry + 168, 4, [(.write, frameBase p + 112, 8)]⟩,
   ⟨p.entry + 170, 2, [(.write, frameBase p + 120, 8)]⟩]

theorem fill (e : Loaded load a) {h : Header} (d : Split a h s) (p : At (a := a) load s 168) :
    ∃ t, Runs a (fillLog (buffers a)) s t ∧ Filled a h t ∧ At (a := a) load t 172 := by
  have c := d.base
  let x := (buffers a).args .linuxRV + BitVec.ofNat 64 32
  let y := (buffers a).args .linuxRV + BitVec.ofNat 64 40
  let n := BitVec.ofNat 64 h.skip
  let b := BitVec.ofNat 64 h.size.fin
  have sx := e.geometry.args_fit 32 (by decide) (by decide)
  have sy := e.geometry.args_fit 40 (by decide) (by decide)
  have px : frameBase (buffers a) + 112 = x := by unfold x;rw [args_eq,BitVec.add_assoc]; rfl
  have py : frameBase (buffers a) + 120 = y := by unfold y;rw [args_eq,BitVec.add_assoc]; rfl
  have wx : canWrite a.b x 8 := ⟨by decide,sx.aligned,.inr (.inr sx.write)⟩
  have wy : canWrite a.b y 8 := ⟨by decide,sy.aligned,.inr (.inr sy.write)⟩
  let u := storeStep load.actualEntry 168 s (a.physical x) 8 (n.setWidth 64)
  let t := storeStep load.actualEntry 170 u (a.physical y) 8 (b.setWidth 64)
  obtain ⟨r58,pu⟩ := one_store8 e p (by decide) (base := 2) (src := 7) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ x c.sp d.skip 112 rfl px wx sx.aligned
  obtain ⟨f1,m1⟩ := store_at e c.frame pu.frame wx (off := 168) (w := n) rfl
  change At (a := a) load u 170 at pu
  have sp : HasWord u 2 (frameBase (buffers a)) := c.sp.storeKeep
  obtain ⟨r59,pt⟩ := one_store8 e pu (by decide) (base := 2) (src := 28) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ y sp d.fin.storeKeep 120 rfl py wy sy.aligned
  obtain ⟨frame,m2⟩ := store_at e f1 pt.frame wy (off := 170) (w := b) rfl
  have run := r58.append r59
  have view : View a.b (bytes a t) (original a) := by
    rw [m2,m1]; exact (c.view.stack e.geometry sx.read _).stack e.geometry sy.read _
  have ws : Records .linuxRV a.b (bytes a t) (argsWords a.input.q h) := by
    rw [m2,m1]
    have prev := d.words.push e.geometry n (v := x) (by simp [countWords,partialWords]) rfl
    exact prev.push e.geometry b (v := y) (by simp [countWords,partialWords]) rfl
  have savedRegs : Spill (saveBase a.b) (saved a) (bytes a t) := by
    rw [m2,m1]
    exact spill_keep e (spill_keep e c.spill (d := 32) (by decide) n) (d := 40) (by decide) b
  refine ⟨t,?_,⟨⟨frame,view,savedRegs,sp.storeKeep⟩,ws,d.answer,
    d.state.storeKeep.storeKeep,d.packet.storeKeep.storeKeep,d.output.storeKeep.storeKeep,d.cursor.storeKeep.storeKeep,d.next.storeKeep.storeKeep,d.init.store.store⟩,pt⟩
  simpa only [observe,fillLog,e.entry,e.width,reg2 sp,reg2 c.sp,List.cons_append,List.nil_append] using run

end Quic.FrameStream.RISCV64
