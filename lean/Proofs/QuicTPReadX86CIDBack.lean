import Proofs.QuicTPReadX86CIDDirection
import Proofs.QuicCidIsX86_64Baseline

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



structure CIDBack (a : Invocation os) (t : Cpu) (off : Nat)
    (cur last : Address) (wire : Wire) (q : Pending) (yes : Bool) : Prop where
  loop : LoopAt a t off cur wire q
  finish : wordAt (bytes t.mem) (cell os.profile a.b 24) = last
  result : wordAt (bytes t.mem) (cell os.profile a.b 80) = if yes then 1 else 0

theorem CIDArrived.back (h : CIDArrived a s k cur last wire v q) (e : Loaded l a)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20)
    (pc : t.rip = cidResume k a.b) (live : t.ms = none) (sp : t.regs.rsp = s.regs.rsp + 8)
    (dir : t.flags.df = s.flags.df) (ambient : Quic.CidIs.X86_64.ambient t = Quic.CidIs.X86_64.ambient s)
    (mem : Quic.CidIs.X86_64.visibleMemory s t) :
    CIDBack a t (cidOffset k+5) cur last wire q (matchesID (k.expected (peerContext a)) v) := by
  let result : Address := if matchesID (k.expected (peerContext a)) v then 1 else 0
  have g := e.geometry
  obtain ⟨count,size,value⟩ := h.operands e allowed small
  rw [Quic.CidIs.X86_64.visibleMemory,count,size,h.ptr,h.record,h.output,value] at mem
  obtain ⟨f,store⟩ := store_at (s := s) (t := t) (w := result) e h.frame (.inr g.cidOutput) mem
  rw [show resultOffset os.profile = 80 by cases os <;> rfl] at store
  obtain ⟨after,answer⟩ := h.mem.spill g (d := 80) (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have stack : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,Buffers.stackBase,Buffers.fp,writable,BitVec.ofNat_add,← BitVec.sub_sub,
      show os.profile.stack = 8 by cases os <;> decide]
    exact BitVec.sub_add_cancel _ _
  have other : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s :=
    by
      have eq := congrArg (fun x : Cpu => (x.fsBase,x.gsBase,x.xmm,x.mxcsr,x.mmx)) ambient
      unfold Quic.HeapFree.X86_64.ambient
      rw [dir]
      exact congrArg (Prod.mk s.flags.df) eq
  have finish : wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
    have one := g.cellPos (d := 24) (by cases os <;> decide)
    have two := g.cellPos (d := 80) (by cases os <;> decide)
    rw [store,Quic.StreamFree.Registered.wordPreserved _ _ _ _ (.inr (by omega)),h.finish]
  exact ⟨⟨f,live,pc,stack,(congrArg (fun x : Cpu => x.regs.rbx) ambient).trans h.conn,
    (congrArg (fun x : Cpu => x.regs.r12) ambient).trans h.cursor,
    (congrArg (fun x : Cpu => x.regs.r13) ambient).trans h.stop,
    (congrArg (fun x : Cpu => x.regs.rbp) ambient).trans h.stage,
    dir.trans h.df,other.trans h.ambient,after⟩,finish,answer⟩

end Quic.TPRead.X86_64
