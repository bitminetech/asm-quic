import Proofs.QuicRangesRemoveARM64Call
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64PutAdmit

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {t : Arm64.State} {k : Field}
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Arm64
structure PutBack {os : OS} (a : Invocation os) (k : Field) (fit : representable a.b.q) (s t : State) : Prop where
  framed : Framed a t
  result : Served os.profile a.b fit k (bytes s.mem) (bytes t.mem)

  pc : t.pc = continuation (a.calls (k.site os.profile))
  live : t.status = .Running
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  zero : t.readReg64 .x0 = 0
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j

theorem byteAtAddress (m : Memory) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read8 x) :=
  Quic.StreamAdvance.ARM64.bytes_address m x

theorem AtPut.back (h : AtPut a k s) (e : Loaded l a) (z : PutImage a)
    {log : PutLog} (ran : Vput.ARM64.final (a.b.child .varint) s = some (t,log)) :
    PutBack a k h.fit s t := by
  have entry := h.core e z
  rw [e.bound.child k] at entry
  have g := e.geometry
  obtain ⟨num,len⟩ := h.data e
  have result := Vput.ARM64.equal.referenceOutput _ _ entry _ _ ran
  rw [k.success _ h.fit num len entry.valueBound] at result
  dsimp only at result
  obtain ⟨zero,size,wire⟩ := result
  rw [h.out,read_word _ _ (subvalid g.scratch (subinside (k.outArea g) (includes (by decide))))] at size
  rw [h.out] at wire
  have frame := Vput.ARM64.equal.memoryBounds _ _ entry _ _ ran
  change ∀ addr, (∀ i < 8 + Vput.widthClass (Vput.ARM64.value s), addr ≠
    Vput.ARM64.output s + BitVec.ofNat 64 i) → t.mem.read8 addr =
      s.mem.read8 addr at frame
  rw [num,k.width _ h.fit,h.out] at frame
  have same : MemoryFrame (Region.mk (k.out os.profile a.b) 16).Contains s.mem t.mem := by

    have step := (Vput.ARM64.callerFrame entry ran).2
    refine ⟨fun x hx => frame _ (k.outAddress g x hx (k.small _ h.fit)),?_,?_⟩
    · intro x
      apply step (fun m => m.perm x = s.mem.perm x) rfl
      intro m p d eq
      exact (Quic.StreamAdvance.ARM64.perm_write8 m p x d).trans eq
    · intro x n ok
      apply step (fun m => m.canRead x n = true) ok
      intro m p d read
      exact Quic.RangesRemove.ARM64.readable_write8 m p x d n read

  have result : Served os.profile a.b h.fit k (bytes s.mem) (bytes t.mem) := by
    refine ⟨⟨size,?_⟩,?_⟩
    · intro i hi
      rw [byteAtAddress,wire i hi]
    · intro x hx
      rw [byteAtAddress,byteAtAddress,frame x (k.outAddress g x hx (k.small _ h.fit))]
  have framed : Framed a t := h.framed.extend (MemoryFrame.weaken same
    (fun _ hit => .inr (.inr (.inr (submem (k.outArea g) hit)))))

  obtain ⟨pc,sp,live,_,regs⟩ := Vput.ARM64.equal.callingConvention _ _ entry _ _ ran
  refine ⟨framed,result,pc.trans h.link,live,sp,(Vput.ARM64.callerFrame entry ran).1,zero,?_⟩
  intro j hj
  apply regs <;> bv_omega

theorem AtPut.invoke (h : AtPut a k s) (e : Loaded l a) (z : PutImage a)
    (ring : Load os.profile) (rest : Children Arm64.State) :
    let log := putLog os.profile a.b (continuation (a.calls (k.site os.profile))) k
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest))
      [.nested .varint (.inr (.inl log))] s t ∧ PutBack a k h.fit s t := by
  intro log
  obtain ⟨num,len⟩ := h.data e
  obtain ⟨u,route,ran⟩ := runPut e ring rest (j := k) (h.granted e z) (congrArg some h.pc)
    h.arg h.cap h.out h.link num len
  exact ⟨u,route,h.back e z ran⟩

end Quic.StreamFrame.ARM64
