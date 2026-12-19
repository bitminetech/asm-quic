import Proofs.QuicAckFrameX86Byte

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint.encodeList)

variable {off i : Nat}

structure Moving (a : Invocation os) (k : Fin 6) (v : Varint)
    (off : Nat) (s t : Cpu) (i : Nat) : Prop where
  pc : At a t (putBegin k + (63))
  data : Copying os.profile a.b (bytes s.mem) (bytes t.mem) off v i
  dst : t.regs.rdi = dest a.b (off + i)
  src : t.regs.rsi = source os.profile a.b i
  limit : t.regs.rcx = BitVec.ofNat 64 ((Varint.encodeList v).length - i)
  forward : t.flags.df = false
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j

def walkStep (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 63),2,[(.read,source p b i,1),(.write,dest b (off + i),1)]⟩]

def walkLog (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) : Nat → List Event
  | 0 => [⟨b.entry + BitVec.ofNat 64 (putBegin k + 63),2,[]⟩]
  | n+1 => walkStep p b k off i ++ walkLog p b k off (i+1) n


structure Copied (a : Invocation os) (k : Fin 6) (v : Varint)
    (off : Nat) (s t : Cpu) : Prop where
  pc : At a t (putBegin k + 65)
  data : Copying os.profile a.b (bytes s.mem) (bytes t.mem) off v (Varint.encodeList v).length
  dst : t.regs.rdi = dest a.b (off+(Varint.encodeList v).length)
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j


theorem move (e : Loaded l a) (h : Moving a k v off s t i)
    (hi : i < (Varint.encodeList v).length) :
    ∃ u, Runs a (walkStep os.profile a.b k off i) t u ∧ Moving a k v off s u (i+1) := by
  have le := length_le v
  have nz : t.regs.rcx ≠ 0 := by
    rw [h.limit]
    intro eq
    have q := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat] at q
    omega
  let u := { t with
      regs := { t.regs with rcx := t.regs.rcx - 1, rsi := t.regs.rsi + 1, rdi := t.regs.rdi + 1 }
      mem := t.mem.write t.regs.rdi (t.mem.read t.regs.rsi) }
  have step := runREP e h.pc (t := u) (repeatStep t h.pc.live h.forward nz)
  have fit : off + i < 1184 := by have := h.data.fit;omega
  have hx : a.b.arena.Contains t.regs.rdi := h.dst.symm ▸ e.geometry.packetByte fit
  have write : ByteWrite (bytes t.mem) (bytes u.mem) (dest a.b (off + i))
      (bytes t.mem (source os.profile a.b i).toNat) := by
    have read : bytes t.mem t.regs.rsi.toNat = UInt8.ofBitVec (t.mem.read t.regs.rsi) :=
      Quic.StreamAdvance.X86_64.bytes_address _ _
    rw [← h.dst,← h.src,read]
    exact byteWrite t.mem _ _
  refine ⟨u,?_,⟨h.pc.pc,h.pc.live,h.pc.frame.extend (byteFrame _ hx _)⟩,
    h.data.step e.geometry hi write,?_,?_,?_,h.forward,h.sp,h.ambient,?_⟩
  · simpa only [observe,moveByte,if_neg nz,h.pc.pc,h.src,h.dst,walkStep,buffers] using step
  · change t.regs.rdi + 1 = _
    rw [h.dst]
    exact dest_add a.b (off + i) 1
  · change t.regs.rsi + 1 = _
    rw [h.src,source_add]
  · change t.regs.rcx - 1 = _
    have hd : (Varint.encodeList v).length - i = (Varint.encodeList v).length-(i+1)+1 := by omega
    rw [h.limit,hd,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)
  · intro j hj
    apply Eq.trans _ (h.kept j hj)
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem finishMove (h : Moving a k v off s t (Varint.encodeList v).length) (e : Loaded l a) :
    ∃ u, Runs a (walkLog os.profile a.b k off (Varint.encodeList v).length 0) t u ∧
      Copied a k v off s u := by
  have zero : t.regs.rcx = 0 := by rw [h.limit,Nat.sub_self];rfl
  have run := runREP e h.pc (emptyStep _ h.pc.live zero)
  refine ⟨{t with rip := t.rip + 2},?_,⟨?_,h.pc.live,h.pc.frame⟩,h.data,h.dst,h.sp,h.ambient,h.kept⟩
  · simpa only [observe,moveByte,if_pos zero,h.pc.pc,walkLog,buffers] using run
  · change t.rip + BitVec.ofNat 64 2 = _
    rw [h.pc.pc,BitVec.add_assoc,← BitVec.ofNat_add]

end Quic.AckFrame.X86_64
