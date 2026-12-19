import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64WriteByte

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
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

theorem Initialized.storeByte {base addr : Address} {off : Nat} {v : BitVec (8*1)}
    (h : Initialized s) : Initialized (storeStep base off s addr 1 v) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; contradiction
  have np : j ≠ .nextPC := by rintro rfl; contradiction
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ np]
  exact h j hj

structure Moving (a : Invocation) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (src dst n i : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a m s
  conn : HasWord s 9 (slotBase a.b)
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  prior : HasWord s 15 (BitVec.ofNat 64 (max d.floor h.prior))
  queued : HasWord s 12 (BitVec.ofNat 64 queued)
  src : HasWord s 18 (relativeAddress a.b.packet src)
  dst : HasWord s 10 (slotByte a.b dst)
  len : HasWord s 13 (BitVec.ofNat 64 n)
  cursor : HasWord s 5 (BitVec.ofNat 64 i)
  init : Initialized s

variable {h : Prefix} {d : Controls} {id src dst n i : Nat} {m : Bytes}

theorem Moving.committing (q : Moving a h d id m src dst n i s) :
    Committing a h d id m s :=
  ⟨q.base,q.conn,q.output,q.next,q.prior,q.queued,q.init⟩

def idByteLog (p : Buffers) (src dst i : Nat) : List Event :=
  [⟨p.entry + 390, 4, []⟩,
   ⟨p.entry + 394, 4, [(.read, relativeAddress p.packet (src + i), 1)]⟩,
   ⟨p.entry + 398, 4, []⟩,
   ⟨p.entry + 402, 4, [(.write, slotByte p (dst + i), 1)]⟩]

theorem idByte (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src + i < a.b.stop) (output : dst + i < 2520)
    (q : Moving a h d id m src dst n i s) (p125 : At (a := a) load s 390) :
    ∃ t, Runs a (idByteLog a.b src dst i) s t ∧
      Moving a h d id (edit m (slotByte a.b (dst + i))
        (original a (relativeAddress a.b.packet (src + i)).toNat)) src dst n i t ∧
      At (a := a) load t 406 := by
  have c := q.base
  let ptr := relativeAddress a.b.packet (src + i)
  let dest := slotByte a.b (dst + i)
  generalize hx : original a (relativeAddress a.b.packet (src + i)).toNat = x
  have hit : a.b.arena.Contains dest := slot_hit e.geometry output
  have read := octet_scope e (i := src + i) input
  have val := read_copy e (i := src + i) input c pkt
  obtain ⟨r125,p126⟩ := one_add e p125 (by decide) (lhs := 18) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (q.src) (q.cursor) rfl
  have loc125 : relativeAddress a.b.packet src + BitVec.ofNat 64 i = ptr := by
    simp only [ptr,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc125] at r125 p126
  let u126 := regStep load.actualEntry 390 s 7 (ptr)
  change At (a := a) load u126 394 at p126
  have w125 : HasWord u126 7 (ptr) := word_set (validReg _ (by decide)) _
  have see125 : reg u126 .x7 = ptr := by
    have row : u126.regs.get? .x7 = some ptr := w125
    simp [reg,row]
  have value : mappedBytes (mapping a u126) ptr 1 = x.toBitVec := by rw [← hx]; exact val
  obtain ⟨r126,p127⟩ := one_load1 e p126 (by decide) (src := 7) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ w125 0 rfl ptr (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r126 p127
  let u127 := regStep load.actualEntry 394 u126 17 (x.toBitVec.zeroExtend 64)
  change At (a := a) load u127 398 at p127
  have w126 : HasWord u127 17 (x.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  obtain ⟨r127,p128⟩ := one_add e p127 (by decide) (lhs := 10) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((q.dst.regKeep (by decide)).regKeep (by decide)) ((q.cursor.regKeep (by decide)).regKeep (by decide)) rfl
  have loc127 : slotByte a.b dst + BitVec.ofNat 64 i = dest := by
    simp only [dest,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc127] at r127 p128
  let u128 := regStep load.actualEntry 398 u127 7 (dest)
  change At (a := a) load u128 402 at p128
  have w127 : HasWord u128 7 (dest) := word_set (validReg _ (by decide)) _
  have see127 : reg u128 .x7 = dest := by
    have row : u128.regs.get? .x7 = some dest := w127
    simp [reg,row]
  obtain ⟨r128,p129⟩ := one_store1 e p128 (by decide) (base := 7) (src := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ dest w127 (w126.regKeep (by decide)) 0 rfl (BitVec.add_zero _)
    (bytePermit a dest hit) (Nat.mod_one _)
  have trim : (x.toBitVec.zeroExtend 64).setWidth (8*1) = x.toBitVec := by simp
  rw [trim] at r128 p129
  let u129 := storeStep load.actualEntry 402 u128 (a.physical dest) 1 x.toBitVec
  change At (a := a) load u129 406 at p129
  have before : Epilogue a m u128 := ⟨c.frame.mem p128.frame rfl,c.view,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩
  have after : Epilogue a (edit m dest x) u129 :=
    before.byte e hit (off := 402) x p129.frame
  have run := r125.append (r126.append (r127.append (r128)))
  refine ⟨u129,?_,⟨after,((((q.conn).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.next).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.prior).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.queued).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.len).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.cursor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,q.init.write.write.write.storeByte⟩,p129⟩
  simpa only [observe,idByteLog,List.cons_append,List.nil_append,e.entry,e.width,see125,see127] using run

def tokenByteLog (p : Buffers) (src dst i : Nat) : List Event :=
  [⟨p.entry + 422, 4, []⟩,
   ⟨p.entry + 426, 4, [(.read, relativeAddress p.packet (src + i), 1)]⟩,
   ⟨p.entry + 430, 4, []⟩,
   ⟨p.entry + 434, 4, [(.write, slotByte p (dst + i), 1)]⟩]

theorem tokenByte (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src + i < a.b.stop) (output : dst + i < 2520)
    (q : Moving a h d id m src dst n i s) (p135 : At (a := a) load s 422) :
    ∃ t, Runs a (tokenByteLog a.b src dst i) s t ∧
      Moving a h d id (edit m (slotByte a.b (dst + i))
        (original a (relativeAddress a.b.packet (src + i)).toNat)) src dst n i t ∧
      At (a := a) load t 438 := by
  have c := q.base
  let ptr := relativeAddress a.b.packet (src + i)
  let dest := slotByte a.b (dst + i)
  generalize hx : original a (relativeAddress a.b.packet (src + i)).toNat = x
  have hit : a.b.arena.Contains dest := slot_hit e.geometry output
  have read := octet_scope e (i := src + i) input
  have val := read_copy e (i := src + i) input c pkt
  obtain ⟨r135,p136⟩ := one_add e p135 (by decide) (lhs := 18) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (q.src) (q.cursor) rfl
  have loc135 : relativeAddress a.b.packet src + BitVec.ofNat 64 i = ptr := by
    simp only [ptr,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc135] at r135 p136
  let u136 := regStep load.actualEntry 422 s 7 (ptr)
  change At (a := a) load u136 426 at p136
  have w135 : HasWord u136 7 (ptr) := word_set (validReg _ (by decide)) _
  have see135 : reg u136 .x7 = ptr := by
    have row : u136.regs.get? .x7 = some ptr := w135
    simp [reg,row]
  have value : mappedBytes (mapping a u136) ptr 1 = x.toBitVec := by rw [← hx]; exact val
  obtain ⟨r136,p137⟩ := one_load1 e p136 (by decide) (src := 7) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ w135 0 rfl ptr (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r136 p137
  let u137 := regStep load.actualEntry 426 u136 17 (x.toBitVec.zeroExtend 64)
  change At (a := a) load u137 430 at p137
  have w136 : HasWord u137 17 (x.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  obtain ⟨r137,p138⟩ := one_add e p137 (by decide) (lhs := 10) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((q.dst.regKeep (by decide)).regKeep (by decide)) ((q.cursor.regKeep (by decide)).regKeep (by decide)) rfl
  have loc137 : slotByte a.b dst + BitVec.ofNat 64 i = dest := by
    simp only [dest,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc137] at r137 p138
  let u138 := regStep load.actualEntry 430 u137 7 (dest)
  change At (a := a) load u138 434 at p138
  have w137 : HasWord u138 7 (dest) := word_set (validReg _ (by decide)) _
  have see137 : reg u138 .x7 = dest := by
    have row : u138.regs.get? .x7 = some dest := w137
    simp [reg,row]
  obtain ⟨r138,p139⟩ := one_store1 e p138 (by decide) (base := 7) (src := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ dest w137 (w136.regKeep (by decide)) 0 rfl (BitVec.add_zero _)
    (bytePermit a dest hit) (Nat.mod_one _)
  have trim : (x.toBitVec.zeroExtend 64).setWidth (8*1) = x.toBitVec := by simp
  rw [trim] at r138 p139
  let u139 := storeStep load.actualEntry 434 u138 (a.physical dest) 1 x.toBitVec
  change At (a := a) load u139 438 at p139
  have before : Epilogue a m u138 := ⟨c.frame.mem p138.frame rfl,c.view,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩
  have after : Epilogue a (edit m dest x) u139 :=
    before.byte e hit (off := 434) x p139.frame
  have run := r135.append (r136.append (r137.append (r138)))
  refine ⟨u139,?_,⟨after,((((q.conn).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.next).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.prior).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.queued).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.len).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.cursor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,q.init.write.write.write.storeByte⟩,p139⟩
  simpa only [observe,tokenByteLog,List.cons_append,List.nil_append,e.entry,e.width,see135,see137] using run

end Quic.FrameNewCid.RISCV64
