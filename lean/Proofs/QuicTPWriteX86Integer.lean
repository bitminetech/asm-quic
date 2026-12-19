import Proofs.QuicTPWriteAppend
import Proofs.QuicTPWriteX86SendScope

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

structure Advanced {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (off : Nat) (s t : Cpu) : Prop where
  pc : At a t (moveBase (integerIndex k) + 2)
  data : Appended os.profile a.b (bytes s.mem) (bytes t.mem) off (TPInt.encode key v)
  dst : t.regs.rdi = dest a.b (off+(TPInt.encode key v).length)
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j

theorem integer (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.regs.rsp = a.b.fp os.profile)
    (id : s.regs.rsi = BitVec.ofNat 64 key.val) (val : s.regs.rdx = BitVec.ofNat 64 v.val)
    (cursor : s.regs.rdi = dest a.b off) (df : s.flags.df = false)
    (room : wordAt (bytes s.mem) (field os.profile a.b 16) = 17)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) es s t ∧ IntegerTrace a k key v off es ∧
      Advanced a k key v off s t := by
  obtain ⟨u,path,h⟩ := send (key := key) (v := v) e z p sp id val cursor df room
  obtain ⟨w,t,es,route,trace,back,c,out⟩ := h.ready.fieldRun e z h.memory.dest fit
  have run := Route.append (Route.block path (sendScope e k)) route
  refine ⟨t,_,run,⟨es,trace,rfl⟩,c.pc,h.memory.appended e.geometry back.result c.data out,
    c.dst,c.sp,c.ambient.trans (back.ambient.trans h.ambient),?_⟩
  intro j hj
  refine (c.kept j hj).trans (Eq.trans ?_ (h.kept j hj))
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact back.rbx
  · exact back.rbp
  · exact back.r12
  · exact back.r13
  · exact back.r14
  · exact back.r15

end Quic.TPWrite.X86_64
