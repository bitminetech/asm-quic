import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Writes

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

structure Committing (a : Invocation) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (s : RAMMachine) : Prop where
  base : Epilogue a m s
  conn : HasWord s 9 (slotBase a.b)
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  prior : HasWord s 15 (BitVec.ofNat 64 (max d.floor h.prior))
  queued : HasWord s 12 (BitVec.ofNat 64 queued)
  init : Initialized s

theorem Planned.committing {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) : Committing a h d id m s :=
  ⟨q.base,q.conn,q.output,q.next,q.prior,q.queued,q.init⟩

structure Outcome (a : Invocation) (m : Bytes) (next : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a m s
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 next)
  init : Initialized s

structure Reply (a : Invocation) (m : Bytes) (next error : Nat) (s : RAMMachine) : Prop where
  state : Outcome a m next s
  error : HasWord s 17 (BitVec.ofNat 64 error)

def saveFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 444, 4, [(.write, slotBase p + 216, 8)]⟩,
   ⟨p.entry + 446, 2, [(.write, slotBase p + 224, 8)]⟩]

theorem saveFloor (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Committing a h d id m s) (p141 : At (a := a) load s 444) :
    ∃ t, Runs a (saveFloorLog a.b) s t ∧ Outcome a (saveDecision a.b m (max d.floor h.prior) id) (h.cursor+1+h.size+16) t ∧ At (a := a) load t 448 := by
  have c := q.base
  have b141 : HasWord s 9 (slotBase a.b) := q.conn
  have see141 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := b141
    simp [reg,val]
  have cell141_0 : LimitCell a.b.arena (slotBase a.b + 216) := by
    exact e.geometry.slot_cell 216 (by decide) (by decide)
  have ok141 : canWrite a.b (slotBase a.b + 216) 8 := ⟨by decide,cell141_0.align,.inr (.inl cell141_0.hit)⟩
  have val141 : HasWord s 15 (BitVec.ofNat 64 (max d.floor h.prior)) := q.prior
  let u142 := storeStep load.actualEntry 444 s (a.physical (slotBase a.b + 216)) 8 ((BitVec.ofNat 64 (max d.floor h.prior)).setWidth 64)
  obtain ⟨r141,p142⟩ := one_store8 e p141 (by decide) (base := 9) (src := 15) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 216) b141 val141 216 rfl (by rfl) ok141 cell141_0.align
  change At (a := a) load u142 446 at p142
  have c142 : Epilogue a (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) u142 :=
    c.store e (.inl cell141_0.hit) cell141_0.align (off := 444) _ p142.frame
  have b142 : HasWord u142 9 (slotBase a.b) := q.conn.storeKeep
  have see142 : reg u142 .x9 = slotBase a.b := by
    have val : u142.regs.get? .x9 = some (slotBase a.b) := b142
    simp [reg,val]
  have cell142_0 : LimitCell a.b.arena (slotBase a.b + 224) := by
    exact e.geometry.slot_cell 224 (by decide) (by decide)
  have ok142 : canWrite a.b (slotBase a.b + 224) 8 := ⟨by decide,cell142_0.align,.inr (.inl cell142_0.hit)⟩
  have val142 : HasWord u142 12 (BitVec.ofNat 64 id) := q.queued.storeKeep
  let u143 := storeStep load.actualEntry 446 u142 (a.physical (slotBase a.b + 224)) 8 ((BitVec.ofNat 64 id).setWidth 64)
  obtain ⟨r142,p143⟩ := one_store8 e p142 (by decide) (base := 9) (src := 12) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 224) b142 val142 224 rfl (by rfl) ok142 cell142_0.align
  change At (a := a) load u143 448 at p143
  have c143 : Epilogue a (written (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) (slotBase a.b + 224) (BitVec.ofNat 64 id)) u143 :=
    c142.store e (.inl cell142_0.hit) cell142_0.align (off := 446) _ p143.frame
  have run := r141.append (r142)
  refine ⟨u143,?_,⟨c143,q.output.storeKeep.storeKeep,q.next.storeKeep.storeKeep,q.init.store.store⟩,p143⟩
  simpa only [observe,saveFloorLog,List.cons_append,List.nil_append,e.entry,e.width,see141,see142] using run

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 458, 4, [(.write, p.output, 8)]⟩,
   ⟨p.entry + 462, 4, [(.write, p.output + 8, 8)]⟩]

theorem publish (e : Loaded load a) {m : Bytes} {next error : Nat}
    (q : Reply a m next error s) (p148 : At (a := a) load s 458) :
    ∃ t, Runs a (publishLog a.b) s t ∧ Epilogue a (report a.b m error next) t ∧ At (a := a) load t 466 := by
  have c := q.state.base
  have b148 : HasWord s 19 (a.b.output) := q.state.output
  have see148 : reg s .x19 = a.b.output := by
    have val : s.regs.get? .x19 = some (a.b.output) := b148
    simp [reg,val]
  have cell148_0 : LimitCell a.b.answer a.b.output := by
    simpa using outputCell e.geometry 0 (by decide) (by decide)
  have ok148 : canWrite a.b a.b.output 8 := ⟨by decide,cell148_0.align,.inl cell148_0.hit⟩
  have val148 : HasWord s 17 (BitVec.ofNat 64 error) := q.error
  let u149 := storeStep load.actualEntry 458 s (a.physical a.b.output) 8 ((BitVec.ofNat 64 error).setWidth 64)
  obtain ⟨r148,p149⟩ := one_store8 e p148 (by decide) (base := 19) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ a.b.output b148 val148 0 rfl (by exact BitVec.add_zero _) ok148 cell148_0.align
  change At (a := a) load u149 462 at p149
  have c149 : Epilogue a (written (m) a.b.output (BitVec.ofNat 64 error)) u149 :=
    c.store e (.inr cell148_0.hit) cell148_0.align (off := 458) _ p149.frame
  have b149 : HasWord u149 19 (a.b.output) := q.state.output.storeKeep
  have see149 : reg u149 .x19 = a.b.output := by
    have val : u149.regs.get? .x19 = some (a.b.output) := b149
    simp [reg,val]
  have cell149_0 : LimitCell a.b.answer (a.b.output + 8) := by
    exact outputCell e.geometry 8 (by decide) (by decide)
  have ok149 : canWrite a.b (a.b.output + 8) 8 := ⟨by decide,cell149_0.align,.inl cell149_0.hit⟩
  have val149 : HasWord u149 11 (BitVec.ofNat 64 next) := q.state.next.storeKeep
  let u150 := storeStep load.actualEntry 462 u149 (a.physical (a.b.output + 8)) 8 ((BitVec.ofNat 64 next).setWidth 64)
  obtain ⟨r149,p150⟩ := one_store8 e p149 (by decide) (base := 19) (src := 11) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.output + 8) b149 val149 8 rfl (by rfl) ok149 cell149_0.align
  change At (a := a) load u150 466 at p150
  have c150 : Epilogue a (written (written (m) a.b.output (BitVec.ofNat 64 error)) (a.b.output + 8) (BitVec.ofNat 64 next)) u150 :=
    c149.store e (.inr cell149_0.hit) cell149_0.align (off := 462) _ p150.frame
  have run := r148.append (r149)
  refine ⟨u150,?_,c150,p150⟩
  simpa only [observe,publishLog,List.cons_append,List.nil_append,e.entry,e.width,see148,see149] using run

end Quic.FrameNewCid.RISCV64
