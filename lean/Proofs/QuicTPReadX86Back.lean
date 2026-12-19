import Proofs.QuicTPReadX86Execute
import Proofs.QuicTPReadReply

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : Cpu} {k : ReadKind}

structure Back (a : Invocation os) (k : ReadKind) (origin t : Cpu)
    (cur last : Address) (wire : Wire) : Prop where
  pc : t.rip = resume k a.b
  frame : Framed a t
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  status : t.regs.rax = decodedStatus wire
  kept : Retained origin t
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient origin
  reply : Reply os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire

theorem writeReply (e : Loaded l a) (f : Framed a s)
    (mem : t.mem = decodedMemory wire s.mem (fun w v =>
      (s.mem.writeSize .q (arg os.profile a.b 16) w).writeSize .q (arg os.profile a.b 24) v)) :
    Framed a t ∧ bytes t.mem = replyBytes os.profile a.b (bytes s.mem) wire := by
  unfold replyBytes decodedMemory at *
  cases eq : (EthLib.Networking.Quic.Varint.decodeList wire).toOption <;> rw [eq] at mem
  · change t.mem = s.mem at mem
    unfold Framed
    rw [mem]
    exact ⟨f,rfl⟩
  · rename_i pair
    obtain ⟨n,ys⟩ := pair
    let w := BitVec.ofNat 64 (Quic.TPRead.width wire)
    let v := BitVec.ofNat 64 n.val
    let mid := {s with mem := s.mem.writeSize .q (arg os.profile a.b 16) w}
    obtain ⟨f1,first⟩ := store_at (t := mid) (w := w) e f (e.geometry.argWrite (i := 16) (by decide)) rfl
    obtain ⟨f2,second⟩ := store_at (t := t) (w := v) e f1 (e.geometry.argWrite (i := 24) (by decide)) mem
    refine ⟨f2,?_⟩
    rw [second,first]

theorem Arrived.back (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (ret : Quic.Vget.X86_64.NormalReturn s t)
    (memory : t.mem = Quic.Vget.X86_64.referenceMemory s) :
    Back a k origin t cur last wire := by
  obtain ⟨status,mem⟩ := h.result ret memory
  obtain ⟨f,reply⟩ := writeReply (wire := wire) e h.frame mem
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    have eq := ret.2.2.1
    simp only [Quic.Vget.X86_64.ambient,Prod.mk.injEq] at eq
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩
  refine ⟨ret.1.trans h.returning,f,ret.2.1,?_,status,?_,ambient.trans h.ambient,h.args.reply e.geometry reply⟩
  · rw [ret.2.2.2]
    change s.regs.rsp + 8 = _
    rw [h.sp,Buffers.stackBase,Buffers.fp]
    cases os <;> change a.b.sp - 256 + 8 = a.b.sp - 248 <;> bv_omega
  · intro j hj
    rw [← h.kept j hj,ret.2.2.2]
    simp at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPRead.X86_64
