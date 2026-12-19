import Proofs.QuicTPWriteX86Integer

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

structure Carry (a : Invocation os) (t : Cpu) : Prop where
  config : t.regs.r12 = a.b.config
  connection : t.regs.rbx = a.b.connection
  answer : t.regs.r13 = a.b.answer
  r14 : t.regs.r14 = a.initial.regs.r14
  r15 : t.regs.r15 = a.initial.regs.r15
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem Carry.next (h : Carry a s)
    (ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s)
    (keep : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j) :
    Carry a t :=
  ⟨(keep .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.config,
   (keep .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans h.connection,
   (keep .r13 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.answer,
   (keep .r14 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.r14,
   (keep .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.r15,ambient.trans h.ambient⟩

structure Cursor {os : OS} (a : Invocation os) (m : Bytes) (xs : List UInt8) (i : Nat) (t : Cpu) : Prop where
  pc : At a t i
  data : Appended os.profile a.b m (bytes t.mem) 0 xs
  carry : Carry a t
  dst : t.regs.rdi = dest a.b xs.length
  sp : t.regs.rsp = a.b.fp os.profile

theorem Cursor.run (h : Cursor a m xs (putBegin k) s)
    (e : Loaded l a) (z : Environment a)
    (id : s.regs.rsi = BitVec.ofNat 64 key.val) (val : s.regs.rdx = BitVec.ofNat 64 v.val)
    (fit : xs.length + (TPInt.encode key v).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) es s t ∧ IntegerTrace a k key v xs.length es ∧
      Cursor a m (xs ++ TPInt.encode key v) (moveBase (integerIndex k) + 2) t := by
  obtain ⟨t,es,run,r,c⟩ := integer (key := key) (v := v) e z h.pc h.sp id val h.dst
    ((congrArg Prod.fst h.carry.ambient).trans e.direction) h.data.room fit
  have data := c.data
  rw [← Nat.zero_add xs.length] at data
  refine ⟨t,es,run,r,c.pc,h.data.append data,h.carry.next c.ambient c.kept,?_,c.sp⟩
  rw [List.length_append]
  exact c.dst

end Quic.TPWrite.X86_64
