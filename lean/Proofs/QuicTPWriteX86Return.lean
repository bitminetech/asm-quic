import Proofs.QuicTPWriteServed
import Proofs.QuicTPWriteX86Unique
import Proofs.QuicTPWriteX86Bytes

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


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : Varint}

open EthLib.Networking.Quic (Varint.encodeList)

structure Back {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (s t : Cpu) : Prop where
  framed : Framed a t
  result : Served os.profile a.b (bytes s.mem) (bytes t.mem) key v

  pc : t.rip = continuation (a.calls k)
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  zero : t.regs.rax = 0
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15

theorem byteAtAddress (m : Mem) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read x) :=
  Quic.StreamAdvance.X86_64.bytes_address m x

theorem Prepared.back (h : Prepared a k key v s) (e : Loaded l a)
    {c : TPInt.X86_64.RegisteredTarget.Call (profile os)} {log : CallLog} (d : Certificate a k s c)
    (w : TPInt.Registered.Witness (TPInt.X86_64.RegisteredTarget.model (profile os)) c t log) :
    Back a k key v s t := by
  have g := e.geometry
  obtain ⟨id,val,cap⟩ := h.contents d
  obtain ⟨status,pub⟩ := encoded w key v id val cap
  have bound : (TPInt.encode key v).length ≤ 17 := by
    have same := TPInt.Registered.wireEncode (TPInt.X86_64.RegisteredTarget.inputs c)
    rw [show (⟨(TPInt.X86_64.RegisteredTarget.inputs c).id.toNat,(TPInt.X86_64.RegisteredTarget.inputs c).idValid⟩ : Varint) = key from Fin.ext id,
      show (⟨(TPInt.X86_64.RegisteredTarget.inputs c).value.toNat,(TPInt.X86_64.RegisteredTarget.inputs c).valueValid⟩ : Varint) = v from Fin.ext val] at same
    rw [same]
    exact (TPInt.Registered.wireSpec _).1.2
  have abi := w.abi
  have outV := subvalid g.scratch g.outFit
  have sizeFit : (field os.profile a.b 32).toNat + 8 ≤ 2^64 := by
    simp only [Region.Valid] at outV
    omega
  have ctx : Access.context t = Access.context s := by
    have same := Access.path w.first.1
    change Access.context t = Access.context c.s at same
    rw [d.initial] at same
    exact same
  change some t.regs.rax = some 0 at status
  dsimp only [TPInt.X86_64.RegisteredTarget.model,TPInt.X86_64.RegisteredTarget.frame] at abi pub
  rw [d.initial,h.out,h.lower e] at pub
  rw [d.initial,h.link] at abi
  obtain ⟨other,size,wire⟩ := pub
  obtain ⟨pc,sp,live,df,bx,bp,r12,r13,r14,r15⟩ := abi
  have outside (q : Address) (no : ¬ IntegerArea os.profile a.b q) :
      t.mem.read q = s.mem.read q := by
    have safe := g.unchanged no (n := 160) (by cases os <;> decide)
    exact other q safe.1 (fun i hi => safe.2 i (by omega))
  have framed : Framed a t := h.framed.extend
    (fun q no => outside q (fun hit => no (.inr (.inr (g.loanFit hit)))))
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    change (t.flags.df,Access.context t) = (s.flags.df,Access.context s)
    rw [df,h.df,ctx]
  rw [h.sp,Buffers.childSP,show os.profile.stack = 8 by cases os <;> rfl] at sp
  refine ⟨framed,⟨?_,(read_word _ _ sizeFit).symm.trans size,?_⟩,pc,live,?_,ambient,
    Option.some.inj status,bx,bp,r12,r13,r14,r15⟩
  · intro q nq
    rw [byteAtAddress,byteAtAddress,outside q nq]
  · intro j hj
    rw [← g.wireByte (by omega : j < 24),byteAtAddress]
    exact congrArg UInt8.ofBitVec (wire j hj)
  · exact sp.trans (BitVec.sub_add_cancel _ _)

theorem Prepared.invoke (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ t log, Route engine os.profile a.b (children a) [.nested .integer log] s t ∧
      Reports a k key v log ∧ Back a k key v s t := by
  obtain ⟨u,log,c,d,w,r,route⟩ := h.execute e z
  exact ⟨u,log,route,r,h.back e d w⟩

end Quic.TPWrite.X86_64
