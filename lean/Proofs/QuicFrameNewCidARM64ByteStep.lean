import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64WriteByte

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

structure Moving (a : Invocation os) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (src dst n i : Nat) (s : State) : Prop where
  base : Epilogue a m s
  conn : reg s 19 = slotBase a.b
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  prior : reg s 6 = BitVec.ofNat 64 (max d.floor h.prior)
  queued : reg s 2 = BitVec.ofNat 64 queued
  src : reg s 20 = relativeAddress a.b.packet src
  dst : reg s 8 = slotByte a.b dst
  len : reg s 3 = BitVec.ofNat 64 n
  cursor : reg s 9 = BitVec.ofNat 64 i

variable {h : Prefix} {d : Controls} {id src dst n i : Nat} {m : Bytes}

theorem Moving.committing (q : Moving a h d id m src dst n i s) :
    Committing a h d id m s :=
  ⟨q.base,q.conn,q.output,q.next,q.prior,q.queued⟩

def idByteLog (p : Buffers) (src dst i : Nat) : List Event :=
  [⟨p.entry + 504, 4, [(.read, relativeAddress p.packet (src + i), 1)]⟩,
   ⟨p.entry + 508, 4, [(.write, slotByte p (dst + i), 1)]⟩]

theorem idByte (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src + i < a.b.stop) (output : dst + i < 2520)
    (q : Moving a h d id m src dst n i s) (p126 : At a s 504) :
    ∃ t, Runs a (idByteLog a.b src dst i) s t ∧
      Moving a h d id (edit m (slotByte a.b (dst + i))
        (original a (relativeAddress a.b.packet (src + i)).toNat)) src dst n i t ∧
      At a t 512 := by
  have c := q.base
  let ptr := relativeAddress a.b.packet (src + i)
  let dest := slotByte a.b (dst + i)
  let x := original a ptr.toNat
  have hit : a.b.arena.Contains dest := slot_hit e.geometry output
  have read := octet_scope e (i := src + i) input
  have val := read_copy e (i := src + i) input c pkt
  have fromAddr : reg s 20 + reg s 9 = ptr := by
    simp only [q.src,q.cursor,ptr,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  have rd : s.mem.canRead (reg s 20 + reg s 9) 1 = true := by rw [fromAddr]; exact c.frame.packet e _ read
  let u127 := op38696a87 s
  have r126 := site126 e p126 rd
  have p127 : At a u127 508 := by
    refine ⟨?_,p126.live,p126.frame⟩
    change s.pc + 4 = _
    rw [p126.pc,BitVec.add_assoc]
    rfl
  have toAddr : reg u127 8 + reg u127 9 = dest := by
    change reg s 8 + reg s 9 = _
    simp only [q.dst,q.cursor,dest,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
  have wr : u127.mem.canWrite (reg u127 8 + reg u127 9) 1 = true := by
    rw [toAddr]
    exact (MemoryFrame.writeable p127.frame _ _).trans (e.arenaWrite _ _ ⟨hit.1,hit.2⟩)
  let u128 := op38296907 u127
  have r127 := site127 e p127 wr
  have stored : u128.mem = (storeByte s dest x).mem := by
    change s.mem.write8 (reg u127 8 + reg u127 9) (((s.mem.read8 (reg s 20 + reg s 9)).setWidth 64).setWidth 8) =
      s.mem.write8 dest x.toBitVec
    rw [toAddr,fromAddr]
    have data : s.mem.read8 ptr = x.toBitVec := val
    simp [data]
  have byte := c.byte e hit x
  have after : Epilogue a (edit m dest x) u128 := by
    refine ⟨?_,?_,?_,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
    · unfold Framed; rw [stored]; exact byte.frame
    · rw [stored]; exact byte.view
    · rw [stored]; exact byte.spill
  have p128 : At a u128 512 := by
    refine after.atPC ?_
    change u127.pc + 4 = _
    rw [p127.pc,BitVec.add_assoc]
    rfl
  have run := r126.append (r127)
  refine ⟨u128,?_,⟨after,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,q.cursor⟩,p128⟩
  simpa only [observe,idByteLog,List.cons_append,List.nil_append,fromAddr,toAddr] using run

def tokenByteLog (p : Buffers) (src dst i : Nat) : List Event :=
  [⟨p.entry + 540, 4, [(.read, relativeAddress p.packet (src + i), 1)]⟩,
   ⟨p.entry + 544, 4, [(.write, slotByte p (dst + i), 1)]⟩]

theorem tokenByte (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src + i < a.b.stop) (output : dst + i < 2520)
    (q : Moving a h d id m src dst n i s) (p135 : At a s 540) :
    ∃ t, Runs a (tokenByteLog a.b src dst i) s t ∧
      Moving a h d id (edit m (slotByte a.b (dst + i))
        (original a (relativeAddress a.b.packet (src + i)).toNat)) src dst n i t ∧
      At a t 548 := by
  have c := q.base
  let ptr := relativeAddress a.b.packet (src + i)
  let dest := slotByte a.b (dst + i)
  let x := original a ptr.toNat
  have hit : a.b.arena.Contains dest := slot_hit e.geometry output
  have read := octet_scope e (i := src + i) input
  have val := read_copy e (i := src + i) input c pkt
  have fromAddr : reg s 20 + reg s 9 = ptr := by
    simp only [q.src,q.cursor,ptr,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  have rd : s.mem.canRead (reg s 20 + reg s 9) 1 = true := by rw [fromAddr]; exact c.frame.packet e _ read
  let u136 := op38696a87 s
  have r135 := site135 e p135 rd
  have p136 : At a u136 544 := by
    refine ⟨?_,p135.live,p135.frame⟩
    change s.pc + 4 = _
    rw [p135.pc,BitVec.add_assoc]
    rfl
  have toAddr : reg u136 8 + reg u136 9 = dest := by
    change reg s 8 + reg s 9 = _
    simp only [q.dst,q.cursor,dest,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
  have wr : u136.mem.canWrite (reg u136 8 + reg u136 9) 1 = true := by
    rw [toAddr]
    exact (MemoryFrame.writeable p136.frame _ _).trans (e.arenaWrite _ _ ⟨hit.1,hit.2⟩)
  let u137 := op38296907 u136
  have r136 := site136 e p136 wr
  have stored : u137.mem = (storeByte s dest x).mem := by
    change s.mem.write8 (reg u136 8 + reg u136 9) (((s.mem.read8 (reg s 20 + reg s 9)).setWidth 64).setWidth 8) =
      s.mem.write8 dest x.toBitVec
    rw [toAddr,fromAddr]
    have data : s.mem.read8 ptr = x.toBitVec := val
    simp [data]
  have byte := c.byte e hit x
  have after : Epilogue a (edit m dest x) u137 := by
    refine ⟨?_,?_,?_,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
    · unfold Framed; rw [stored]; exact byte.frame
    · rw [stored]; exact byte.view
    · rw [stored]; exact byte.spill
  have p137 : At a u137 548 := by
    refine after.atPC ?_
    change u136.pc + 4 = _
    rw [p136.pc,BitVec.add_assoc]
    rfl
  have run := r135.append (r136)
  refine ⟨u137,?_,⟨after,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,q.cursor⟩,p137⟩
  simpa only [observe,tokenByteLog,List.cons_append,List.nil_append,fromAddr,toAddr] using run

end Quic.FrameNewCid.ARM64
