import Proofs.QuicOnClientHelloX86OctetArrival

namespace Quic.OnClientHello.X86_64.Octet
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

variable {origin : Cpu} {cur : Address} {hi : UInt8} {k : ByteField} {n : Nat}

structure Back (a : Invocation os) (k : ByteField) (origin t : Cpu) (cur : Address) (n : Nat) : Prop where
  pc : t.rip = resume k a.b
  frame : Framed a t
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  status : t.regs.rax = 0
  kept : ∀ i : GPR, i ≠ .rax → i ≠ .rcx → i ≠ .rsp → i ≠ .rdi → i ≠ .rsi → i ≠ .rdx →
    t.regs.get i = origin.regs.get i
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient origin
  reply : ByteReply os.profile a.b (bytes origin.mem) (bytes t.mem) cur n

theorem Arrived.execute (h : Arrived a k origin s cur hi)
    (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (direction : origin.flags.df = false) (value : Rd8.reference 1 hi = some n) :
    ∃ t, Route engine os.profile a.b (Quic.OnClientHello.X86_64.decodedChildren a (decodedChildren a rest))
      [.nested .rd8 (.inr (.inl (wordLog os.profile a.b)))] s t ∧ Back a k origin t cur n := by
  have df : s.flags.df = false := (congrArg Prod.fst h.ambient).trans direction
  have cert := certifyByte e z k h.frame h.pc h.live df h.sp h.arg h.cap h.out h.len h.returning
  obtain ⟨t,route,done,ret,mem⟩ := executeByte e rest k cert h.arg h.cap h.out h.sp h.len h.returning
  have data (v : Address) (u : UInt8) (eq : bytes s.mem v.toNat = u) :
      s.mem.read v = u.toBitVec := by
    rw [← eq,show bytes s.mem v.toNat = UInt8.ofBitVec (s.mem.read v) from
      Quic.StreamAdvance.X86_64.bytes_address _ _]
  have store : t.mem = s.mem.writeSize .q (slot os.profile a.b 16) (BitVec.ofNat 64 n) := by
    rw [mem,Quic.Rd8.X86_64.referenceMemory,h.arg,h.out]
    exact byteResult h.len (data _ _ h.args.first) value _ _
  obtain ⟨f,edited⟩ := store_at e h.frame (t := t) (e.geometry.slotWord (i := 16) (by omega)) store
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    have eq := ret.2.2.2
    simp only [Rd8.X86_64.ambient,Prod.mk.injEq] at eq
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩
  refine ⟨t,route,done,f,ret.2.2.1,?_,?_,?_,ambient.trans h.ambient,h.args.reply e.geometry edited⟩
  · rw [ret.2.1]
    change s.regs.rsp + 8 = _
    rw [h.sp,BitVec.sub_add_cancel]
  · rw [ret.2.1]
    change Rd8.statusWord (Rd8.X86_64.available s) = _
    rw [h.len];rfl
  · intro i a0 a1 a2 a3 a4 a5
    rw [ret.2.1,← h.kept i a0 a2 a3 a4 a5]
    cases i <;> first | rfl | contradiction

end Quic.OnClientHello.X86_64.Octet
