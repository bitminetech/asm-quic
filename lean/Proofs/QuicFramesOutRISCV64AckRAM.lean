import Proofs.QuicFramesOutRISCV64AtAck
import Proofs.QuicAckFrameRISCV64Equal

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

abbrev ackGuest (a : Invocation) (z : AckImage a) (s : RAMMachine) :=
  ackInvocation a z.calls s (ackFootprint a)

abbrev ackArgs (a : Invocation) :=
  ackBuffers .linuxRV a.b (a.b.entry+170)

theorem AtAck.lift (h : AtAck a s) (z : AckImage a) {u : RAMMachine}
    (f : AckFrame.RISCV64.PlatformFrame (ackGuest a z s) u) : PlatformFrame a u :=
  ⟨fun j hj => (h.frame.regs j hj).trans (f.regs j hj),
    fun i hi => (h.frame.ram i hi).trans (f.ram i (.inl hi)),
    fun i hi => f.retains i (h.frame.retains i hi)⟩

theorem AtAck.liftEnv (h : AtAck a s) (z : AckImage a) {u : RAMMachine}
    (f : AckFrame.RISCV64.PlatformFrame (ackGuest a z s) u) :
    AckFrame.RISCV64.PlatformFrame (ackInvocation a z.calls a.initial a.footprint) u :=
  ⟨(h.lift z f).regs,(h.lift z f).ram,(h.lift z f).retains⟩

def AtAck.env (h : AtAck a s) (z : AckImage a) :
    AckFrame.RISCV64.Environment (ackGuest a z s) :=
  ⟨z.env.valid,z.env.answer,z.env.state,z.env.stack,z.env.separate,z.env.aligned,
    z.env.protectedBytes,z.env.physicalValid,z.env.reserve,z.env.contiguous,
    fun u f => z.env.stable u (h.liftEnv z f),
    fun u f => z.env.word u (h.liftEnv z f),
    fun u f => z.env.fetch u (h.liftEnv z f),
    fun u f => z.env.read u (h.liftEnv z f)⟩

theorem ackWrite (g : Geometry .linuxRV a.b) {v : Address}
    (ok : AckFrame.RISCV64.canWrite (ackArgs a) v n) :
    canWrite a.b v n := by
  refine ⟨?_,ok.2.1,g.ackWrites (r := a.b.entry+170) ok.2.2⟩
  rcases ok.1 with h|h|h <;> omega

theorem ackReserve (e : Loaded l a) (z : AckImage a) {v : Address}
    (ok : AckFrame.RISCV64.canWrite (ackArgs a) v n) {i : Nat} (hi : i < n) :
    ¬ ackFootprint a (a.physical (v+BitVec.ofNat 64 i)).toNat := by
  have grant := ackWrite (a := a) e.geometry ok
  rintro (outer|⟨x,input,same⟩)
  · exact e.writesApart v n grant i hi outer
  have eq := e.writeInjective v x n grant i hi (BitVec.toNat_inj.mp same.symm)
  subst x
  exact e.geometry.ackInputFixed (a.b.entry+170) input
    ((e.geometry.ackGeometry z.text (ackLocation a)).write_byte ok.2.2 hi)

theorem AtAck.wrapper (h : AtAck a s) (z : AckImage a) :
    readsImage (mappedRead a.physical s) (a.b.child .ack) (AckFrame.Registered.fetchImage .linuxRV) := by
  intro i hi
  have hit := Quic.StreamOut.Registered.regionByte z.text.valid hi
  have fixed := h.frame.ram _ (z.fixed _ hit)
  rw [← z.wrapper i hi]
  unfold mappedRead
  erw [fixed];rfl

theorem AtAck.present (h : AtAck a s) (e : Loaded l a) (j : Register)
    (mem : j ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24]) :
    (s.regs.get? j).isSome := by
  have larger : j ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact h.frame.present _ larger (e.registers _ larger)

end Quic.FramesOut.RISCV64
