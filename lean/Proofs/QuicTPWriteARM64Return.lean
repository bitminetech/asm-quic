import Proofs.QuicTPWriteServed
import Proofs.QuicTPWriteARM64Unique
import Proofs.QuicTPWriteARM64Bytes
import Proofs.QuicTPWriteARM64Vectors

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : Varint}

open EthLib.Networking.Quic (Varint.encodeList)

structure Back {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (s t : State) : Prop where
  framed : Framed a t
  result : Served os.profile a.b (bytes s.mem) (bytes t.mem) key v

  pc : t.pc = continuation (a.calls k)
  live : t.status = .Running
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  zero : t.readReg64 .x0 = 0
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat ≤ 30 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

theorem byteAtAddress (m : Memory) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read8 x) :=
  Quic.StreamAdvance.ARM64.bytes_address m x

theorem Prepared.back (h : Prepared a k key v s) (e : Loaded l a)
    {c : TPInt.ARM64.RegisteredTarget.Call (profile os)} {log : CallLog} (d : Certificate a k s c)
    (w : TPInt.Registered.Witness (TPInt.ARM64.RegisteredTarget.model (profile os)) c t log) :
    Back a k key v s t := by
  have g := e.geometry
  obtain ⟨id,val,cap⟩ := h.contents d
  obtain ⟨status,pub⟩ := encoded w key v id val cap
  have bound : (TPInt.encode key v).length ≤ 17 := by
    have same := TPInt.Registered.wireEncode (TPInt.ARM64.RegisteredTarget.inputs c)
    rw [show (⟨(TPInt.ARM64.RegisteredTarget.inputs c).id.toNat,(TPInt.ARM64.RegisteredTarget.inputs c).idValid⟩ : Varint) = key from Fin.ext id,
      show (⟨(TPInt.ARM64.RegisteredTarget.inputs c).value.toNat,(TPInt.ARM64.RegisteredTarget.inputs c).valueValid⟩ : Varint) = v from Fin.ext val] at same
    rw [same]
    exact (TPInt.Registered.wireSpec _).1.2
  have abi := w.abi
  have outV := subvalid g.scratch g.outFit
  have sizeFit : (field os.profile a.b 32).toNat + 8 ≤ 2^64 := by
    simp only [Region.Valid] at outV
    omega
  have regs : Frozen.Kept s t := by
    obtain ⟨_,a₀,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,run⟩ := w.execution
    have same := Frozen.preserves run
    rw [d.initial] at same
    exact same
  change some (TPInt.ARM64.ptr t 0) = some 0 at status
  dsimp only [TPInt.ARM64.RegisteredTarget.model] at abi pub
  rw [d.initial,h.out,h.lower e] at pub
  rw [d.initial,h.link] at abi
  obtain ⟨size,wire,other⟩ := pub
  have outside (q : Address) (no : ¬ IntegerArea os.profile a.b q) :
      t.mem.read8 q = s.mem.read8 q := by
    have safe := g.unchanged no (n := 176) (by cases os <;> decide)
    have cell := other q (fun ⟨i,hi,eq⟩ => safe.1 i hi eq)
      (fun ⟨i,hi,eq⟩ => safe.2 i (by omega) eq)
    simp only [Memory.read8,cell]
  have framed : Framed a t := h.framed.extend
    ⟨fun q no => outside q (fun hit => no (.inr (.inr (g.loanFit hit)))),regs.2.perm,regs.2.readable⟩
  refine ⟨framed,⟨?_,(read_word _ _ sizeFit).symm.trans size,?_⟩,
    abi.1,abi.2.1,abi.2.2.1,regs.1,Option.some.inj status,abi.2.2.2⟩
  · intro q nq
    rw [byteAtAddress,byteAtAddress,outside q nq]
  · intro j hj
    rw [← g.wireByte (by omega : j < 24),byteAtAddress]
    exact congrArg UInt8.ofBitVec (wire j hj)

theorem Prepared.invoke (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ t log, Route engine os.profile a.b (children a) [.nested .integer log] s t ∧
      Reports a k key v log ∧ Back a k key v s t := by
  obtain ⟨u,log,c,d,w,r,route⟩ := h.execute e z
  exact ⟨u,log,route,r,h.back e d w⟩

end Quic.TPWrite.ARM64
