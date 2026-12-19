import Proofs.QuicAckFrameServed
import Proofs.QuicRangesRemoveARM64Call
import Proofs.QuicAckFrameARM64Journal

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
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
    {k : Fin 6} {v : Varint}

open EthLib.Networking.Quic (Varint.encodeList)

structure Back {os : OS} (a : Invocation os) (k : Fin 6) (v : Varint) (s t : State) : Prop where
  framed : Framed a t
  result : Served os.profile a.b (bytes s.mem) (bytes t.mem) v

  pc : t.pc = continuation (a.calls k)
  live : t.status = .Running
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  zero : t.readReg64 .x0 = 0
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j

theorem byteAtAddress (m : Memory) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read8 x) :=
  Quic.StreamAdvance.ARM64.bytes_address m x

theorem Prepared.back (h : Prepared a k v s) (e : Loaded l a) (z : Environment a)
    {log : CallLog} (ran : Vput.ARM64.final (a.b.child .put) s = some (t,log)) :
    Back a k v s t := by
  have entry := h.core e z
  rw [e.bound.child k] at entry
  have g := e.geometry
  obtain ⟨num,len⟩ := h.data e
  have result := Vput.ARM64.equal.referenceOutput _ _ entry _ _ ran
  rw [put_success num len entry.valueBound] at result
  dsimp only at result
  obtain ⟨zero,size,wire⟩ := result
  rw [h.out,read_word _ _ g.outCell.fit] at size
  rw [h.out] at wire
  have frame := Vput.ARM64.equal.memoryBounds _ _ entry _ _ ran
  change ∀ addr, (∀ i < 8 + Vput.widthClass (Vput.ARM64.value s), addr ≠
    Vput.ARM64.output s + BitVec.ofNat 64 i) → t.mem.read8 addr =
      s.mem.read8 addr at frame
  rw [num,widthNumber,h.out] at frame
  have same : MemoryFrame (Region.mk (a.b.out os.profile) 16).Contains s.mem t.mem := by

    have step := (Vput.ARM64.callerFrame entry ran).2
    refine ⟨fun x hx => frame _ (g.outAddress x hx (length_le v)),?_,?_⟩
    · intro x
      apply step (fun m => m.perm x = s.mem.perm x) rfl
      intro m p d eq
      exact (Quic.StreamAdvance.ARM64.perm_write8 m p x d).trans eq
    · intro x n ok
      apply step (fun m => m.canRead x n = true) ok
      intro m p d read
      exact Quic.RangesRemove.ARM64.readable_write8 m p x d n read

  have result : Served os.profile a.b (bytes s.mem) (bytes t.mem) v := by
    refine ⟨?_,size,?_⟩
    · intro x hx
      rw [byteAtAddress,byteAtAddress,frame x (g.outAddress x hx (length_le v))]
    · intro i hi
      rw [← g.wireByte (Nat.lt_of_lt_of_le hi (length_le v)),
        byteAtAddress,wire i hi]
  have framed : Framed a t := h.framed.extend (MemoryFrame.weaken same
    (fun _ hit => .inr (.inr (submem g.outArea hit))))

  obtain ⟨pc,sp,live,_,regs⟩ := Vput.ARM64.equal.callingConvention _ _ entry _ _ ran
  refine ⟨framed,result,pc.trans h.link,live,sp,(Vput.ARM64.callerFrame entry ran).1,zero,?_⟩
  intro j hj
  apply regs <;> bv_omega

theorem Prepared.invoke (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    ∃ t, Route engine os.profile a.b (children a)
      [.nested .put (putLog os.profile a.b (continuation (a.calls k)) v)] s t ∧
      Back a k v s t := by
  obtain ⟨u,route,ran⟩ := h.execute e z
  exact ⟨u,route,h.back e z ran⟩

end Quic.AckFrame.ARM64
