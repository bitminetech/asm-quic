import Proofs.QuicConnFreeX86Dispatch
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

variable {out : Bytes} {j : Nat}

theorem spill_separate (e : Loaded load a) (i : Nat) (hi : i < (saved a).length)
    (k : Nat) (hk : k < 8) :
    StreamFree.Registered.untouched os.profile (streamArgs (buffers a))
      (saveBase (buffers a) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) := by
  have loc := Quic.HeapAlloc.Registered.offset_in e.geometry.stackValid (spill_scope e i hi) hk
  refine ⟨fun hit => e.geometry.stateApart _ List.mem_cons_self _ hit loc,?_⟩
  have sz := sizes os (buffers a)
  let p := buffers a
  have base : saveBase p = p.stackBase os.profile + BitVec.ofNat 64 208 := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  have length : StreamFree.Registered.stackWritable os.profile = 128 := by cases os <;> rfl
  have eq : (streamArgs p).stackBase os.profile = p.stackBase os.profile := by
    unfold StreamFree.Registered.Buffers.stackBase Buffers.stackBase
    rw [length, sz.stack]
    change p.sp - 128 - 128 = p.sp - 256
    bv_omega
  intro hit
  have lt : (saveBase p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat <
      ((streamArgs p).stackBase os.profile).toNat + StreamFree.Registered.stackWritable os.profile := hit.2
  change i < 6 at hi
  rw [length,eq,base,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at lt
  have addr : (p.stackBase os.profile + BitVec.ofNat 64 (208 + (8 * i+k))).toNat =
      (p.stackBase os.profile).toNat + (208 + (8 * i+k)) :=
    Quic.HeapAlloc.Registered.offset_nat (r := p.stackRead os.profile) e.geometry.stackValid (w := 1)
      (by change _ ≤ stackWritable os.profile + _; rw [sz.stack]; omega) (by decide)
  rw [addr] at lt
  omega

theorem ChildStart.resume (e : Loaded load a) (h : ChildStart a m s)
    {input : StreamFree.Registered.Resources (bytes s.mem) (childBuffers a s)}
    (done : Quic.StreamFree.X86_64.Done (invoked a s input) out t)
    (next : s.regs.r12 = BitVec.ofNat 64 j) :
    Control a out t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 310 ∧
    t.regs.r12 = BitVec.ofNat 64 j := by
  have eq : Quic.StreamFree.X86_64.buffers (invoked a s input) = streamArgs (buffers a) := h.args e
  have inc := includes (buffers a) os e.geometry
  have pc := done.pc
  have view := done.view
  rw [eq] at pc view
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    apply h.spill.keep
    intro i hi
    apply congrArg (BitVec.ofNat 64)
    apply StreamDropRx.readLE_agree
    intro k hk
    have away := spill_separate e i hi k hk
    rw [← eq] at away
    have kept := done.frame.outside _ away
    have bound : (saveBase (buffers a) + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2^64 :=
      subvalid e.geometry.stackValid (spill_scope e i hi)
    have addr : ∀ v : Address, v.toNat + 8 ≤ 2^64 →
        (v + BitVec.ofNat 64 k).toNat = v.toNat + k := by
      intro v hv; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    rw [addr _ bound] at kept
    exact kept
  have frame : Framed a t := by
    apply h.frame.extend
    apply MemoryFrame.weaken done.frame
    intro v hit
    unfold StreamFree.Registered.mutableAt at hit
    rw [eq] at hit
    exact hit.elim Or.inl (fun scope => .inr (submem inc.stackWrite scope))
  obtain ⟨_,sp,live,regs,ambient⟩ := done.abi
  have stack : t.regs.rsp = frameBase (buffers a) := by
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,h.stack]
    change (buffers a).sp - 128 + 8 = (buffers a).sp - 120
    bv_omega
  exact ⟨⟨frame,view,spill,live,ambient.trans h.ambient,stack,
    (regs .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.state,
    (regs .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans h.conn⟩,pc,
    (regs .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans next⟩

end Quic.ConnFree.X86_64
