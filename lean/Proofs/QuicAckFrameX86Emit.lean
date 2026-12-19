import Proofs.QuicAckFrameX86CopyScope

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
variable {off : Nat}

noncomputable def emitLog (p : Profile) (b : Buffers) (k : Fin 6) (v : Varint) (off : Nat) :
    List (Observation CallLog) :=
  transferLog p b k v ++
    (copyLog p b k off (Varint.encodeList v).length ++ finishLog b k).map Observation.step

structure Emitted {os : OS} (a : Invocation os)
    (k : Fin 6) (v : Varint) (off : Nat) (s t : Cpu) : Prop where
  position : At a t (putBegin k + 68)
  packet : Quic.AckFrame.Registered.packet a.b (bytes s.mem) (bytes t.mem) off (Varint.encodeList v)
  keeps : Keeps os.profile a.b (bytes s.mem) (bytes t.mem)
  sp : t.regs.rsp = a.b.fp os.profile
  next : t.regs.rax = (dest a.b (off+(Varint.encodeList v).length))
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j

theorem emit (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.regs.rsp = a.b.fp os.profile) (val : s.regs.rsi = number v) (addr : s.regs.rdi = (dest a.b off))
    (df : s.flags.df = false) (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (emitLog os.profile a.b k v off) s t ∧
      Emitted a k v off s t := by
  obtain ⟨u,head,h⟩ := transfer e z p sp val addr
  have forward : u.flags.df = false := (congrArg Prod.fst h.ambient).trans df
  obtain ⟨w,r,c⟩ := copy e h forward fit
  obtain ⟨t,last,atEnd,dst,stack,data,ambient,kept⟩ := finish e c
  have run := r.append last
  have scope := (copyScope e k (length_le v) fit).append (finishScope e k)
  have full := Route.append head (Route.block run scope)
  have empty := packet.empty (i := off) (by omega) h.packet
  have pkt := empty.append data.done
  refine ⟨t,full,atEnd,pkt,
    h.keeps.trans (data.stack.keeps e.geometry),stack,dst,ambient.trans h.ambient,
    fun j hj => (kept j hj).trans (h.kept j hj)⟩

end Quic.AckFrame.X86_64
