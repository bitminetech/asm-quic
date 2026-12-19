import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86WriteByte

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

structure Moving (a : Invocation os) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (src dst n i : Nat) (s : Cpu) : Prop where
  base : Epilogue a m s
  conn : s.regs.rbx = slotBase a.b
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  prior : s.regs.r9 = BitVec.ofNat 64 (max d.floor h.prior)
  queued : s.regs.rdx = BitVec.ofNat 64 queued
  src : s.regs.rbp = relativeAddress a.b.packet src
  dst : s.regs.rdi = slotByte a.b dst
  len : s.regs.rcx = BitVec.ofNat 64 n
  cursor : s.regs.r10 = BitVec.ofNat 64 i

variable {h : Prefix} {d : Controls} {id src dst n i : Nat} {m : Bytes}

theorem Moving.committing (q : Moving a h d id m src dst n i s) :
    Committing a h d id m s :=
  ⟨q.base,q.conn,q.output,q.next,q.prior,q.queued⟩

def idByteLog (p : Buffers) (src dst i : Nat) : List Event :=
  [⟨p.entry + 569, 6, [(.read, relativeAddress p.packet (src + i), 1)]⟩,
   ⟨p.entry + 575, 4, [(.write, slotByte p (dst + i), 1)]⟩]

theorem idByte (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src + i < a.b.stop) (output : dst + i < 2520)
    (q : Moving a h d id m src dst n i s) (p139 : At a s 569) :
    ∃ t, Runs a (idByteLog a.b src dst i) s t ∧
      Moving a h d id (edit m (slotByte a.b (dst + i))
        (original a (relativeAddress a.b.packet (src + i)).toNat)) src dst n i t ∧
      At a t 579 := by
  have c := q.base
  let ptr := relativeAddress a.b.packet (src + i)
  let dest := slotByte a.b (dst + i)
  let x := original a ptr.toNat
  have hit : a.b.arena.Contains dest := slot_hit e.geometry output
  have read := octet_scope e (i := src + i) input
  have val := read_copy e (i := src + i) input c pkt
  have fromAddr : s.regs.rbp + s.regs.r10 = ptr := by
    simp only [q.src,q.cursor,ptr,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  let u140 := op420fb6441500 s
  have r139 := site139 e p139
  have p140 : At a u140 575 := by
    refine ⟨?_,p139.live,p139.frame⟩
    change s.rip + 6 = _
    rw [p139.pc,BitVec.add_assoc]
    rfl
  have toAddr : u140.regs.rdi + u140.regs.r10 = dest := by
    change s.regs.rdi + s.regs.r10 = _
    simp only [q.dst,q.cursor,dest,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
  let u141 := op42880417 u140
  have r140 := site140 e p140
  have stored : u141.mem = (storeByte s dest x).mem := by
    change s.mem.writeSize .b (u140.regs.rdi + u140.regs.r10)
      (Value.trunc .b (Value.trunc .b (s.mem.readSize .b (s.regs.rbp + s.regs.r10)))) =
      s.mem.writeSize .b dest (x.toBitVec.setWidth 64)
    rw [toAddr,fromAddr]
    have data : s.mem.read ptr = x.toBitVec := val
    simp [Mem.readSize,Mem.readN,Value.trunc,Size.mask,data]
    have trim : ∀ b : BitVec 8, (b.setWidth 64 &&& 255#64) = b.setWidth 64 := by decide +kernel
    rw [trim,trim]
  have byte := c.byte e hit x
  have after : Epilogue a (edit m dest x) u141 := by
    refine ⟨?_,?_,?_,c.live,c.ambient,c.r14,c.r15,c.sp⟩
    · unfold Framed; rw [stored]; exact byte.frame
    · rw [stored]; exact byte.view
    · rw [stored]; exact byte.spill
  have p141 : At a u141 579 := by
    refine after.atPC ?_
    change u140.rip + 4 = _
    rw [p140.pc,BitVec.add_assoc]
    rfl
  have run := r139.append (r140)
  refine ⟨u141,?_,⟨after,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,q.cursor⟩,p141⟩
  simpa [observe,idByteLog,List.cons_append,List.nil_append,p139.pc,p140.pc,fromAddr,toAddr,Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes] using run

def tokenByteLog (p : Buffers) (src dst i : Nat) : List Event :=
  [⟨p.entry + 608, 6, [(.read, relativeAddress p.packet (src + i), 1)]⟩,
   ⟨p.entry + 614, 4, [(.write, slotByte p (dst + i), 1)]⟩]

theorem tokenByte (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src + i < a.b.stop) (output : dst + i < 2520)
    (q : Moving a h d id m src dst n i s) (p148 : At a s 608) :
    ∃ t, Runs a (tokenByteLog a.b src dst i) s t ∧
      Moving a h d id (edit m (slotByte a.b (dst + i))
        (original a (relativeAddress a.b.packet (src + i)).toNat)) src dst n i t ∧
      At a t 618 := by
  have c := q.base
  let ptr := relativeAddress a.b.packet (src + i)
  let dest := slotByte a.b (dst + i)
  let x := original a ptr.toNat
  have hit : a.b.arena.Contains dest := slot_hit e.geometry output
  have read := octet_scope e (i := src + i) input
  have val := read_copy e (i := src + i) input c pkt
  have fromAddr : s.regs.rbp + s.regs.r10 = ptr := by
    simp only [q.src,q.cursor,ptr,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  let u149 := op420fb6441500 s
  have r148 := site148 e p148
  have p149 : At a u149 614 := by
    refine ⟨?_,p148.live,p148.frame⟩
    change s.rip + 6 = _
    rw [p148.pc,BitVec.add_assoc]
    rfl
  have toAddr : u149.regs.rdi + u149.regs.r10 = dest := by
    change s.regs.rdi + s.regs.r10 = _
    simp only [q.dst,q.cursor,dest,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
  let u150 := op42880417 u149
  have r149 := site149 e p149
  have stored : u150.mem = (storeByte s dest x).mem := by
    change s.mem.writeSize .b (u149.regs.rdi + u149.regs.r10)
      (Value.trunc .b (Value.trunc .b (s.mem.readSize .b (s.regs.rbp + s.regs.r10)))) =
      s.mem.writeSize .b dest (x.toBitVec.setWidth 64)
    rw [toAddr,fromAddr]
    have data : s.mem.read ptr = x.toBitVec := val
    simp [Mem.readSize,Mem.readN,Value.trunc,Size.mask,data]
    have trim : ∀ b : BitVec 8, (b.setWidth 64 &&& 255#64) = b.setWidth 64 := by decide +kernel
    rw [trim,trim]
  have byte := c.byte e hit x
  have after : Epilogue a (edit m dest x) u150 := by
    refine ⟨?_,?_,?_,c.live,c.ambient,c.r14,c.r15,c.sp⟩
    · unfold Framed; rw [stored]; exact byte.frame
    · rw [stored]; exact byte.view
    · rw [stored]; exact byte.spill
  have p150 : At a u150 618 := by
    refine after.atPC ?_
    change u149.rip + 4 = _
    rw [p149.pc,BitVec.add_assoc]
    rfl
  have run := r148.append (r149)
  refine ⟨u150,?_,⟨after,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,q.cursor⟩,p150⟩
  simpa [observe,tokenByteLog,List.cons_append,List.nil_append,p148.pc,p149.pc,fromAddr,toAddr,Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes] using run

end Quic.FrameNewCid.X86_64
