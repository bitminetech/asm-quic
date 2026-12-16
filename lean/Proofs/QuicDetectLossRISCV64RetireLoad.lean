import Proofs.QuicRecordGoneRISCV64Memory
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossRISCV64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireCreate
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

theorem RetireStart.wrapper (h : RetireStart a s i item) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV) := by
  let p := buffers a
  have orig : readsImage (mappedRead a.physical a.initial) p.entry (fetchImage .linuxRV) := by
    rw [show p.entry = l.actualEntry from buffer_entry e];exact e.wrapperCode
  intro i hi
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code .linuxRV).size := hi
  have area : (p.code .linuxRV).Contains v :=
    offset_in e.geometry.codeValid
      (show inside (p.code .linuxRV) p.entry (fetchImage .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have fixed := h.fixed.2 _ (e.codeProtected _ area)
  change mappedRead a.physical s v = _
  rw [← orig i hi]
  change _ = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]

theorem RetireStart.retireImage (h : RetireStart a s i item) (z : RetireImage a d) :
    readsImage (mappedRead a.physical s) (d.load .retire).actualEntry
      (RecordGone.Registered.fetchImage .linuxRV) := by
  intro j hj
  let r := (retireBuffers (buffers a) d).code .linuxRV
  let pc := (d.load .retire).actualEntry + BitVec.ofNat 64 j
  have area : r.Contains pc :=
    offset_in z.installed.valid
      (show inside r r.base r.size from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  have fixed := h.fixed.2 _ (z.protectedCode _ area)
  change mappedRead a.physical s pc = _
  rw [← z.image j hj]
  change _ = mappedRead a.physical a.initial pc
  unfold mappedRead
  rw [fixed]

theorem RetireStart.registers (h : RetireStart a s i item) :
    ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  intro r member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show s.regs.get? .x2 = some (frame (buffers a)) from h.sp];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · rw [show s.regs.get? .x10 = some ((buffers a).state) from h.stateArg];rfl
  · rw [show s.regs.get? .x11 = some (workWord (buffers a) 0) from h.arg];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · rw [show s.regs.get? .x25 = some ((buffers a).state) from h.base];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)

theorem handler_aligned (e : Loaded l a) (k : Site) :
    (childEntry (buffers a) k).toNat % 4 = 0 := by
  have al := e.codeAligned
  unfold childEntry
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  have offset : k.target .linuxRV % 4 = 0 := by cases k <;> decide
  omega

theorem RetireContext.extend {b : RecordGone.RISCV64.Invocation} (ctx : RetireContext a d s b)
    (h : RetireStart a s i item) (fr : RecordGone.RISCV64.CallFrame b t) : CallFrame a t := by
  refine ⟨fun r out => (h.fixed.1 r out).trans ?_,(fun j mem => (h.fixed.2 j mem).trans ?_),h.fixed.retains.trans ?_⟩
  · rw [← ctx.initial]
    exact fr.1 _ out
  · rw [← ctx.initial]
    exact fr.2 _ (by rw [ctx.footprint];exact mem)
  · rw [← ctx.initial]; exact fr.retains

theorem RetireContext.read {b : RecordGone.RISCV64.Invocation} (ctx : RetireContext a d s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : RecordGone.RISCV64.canRead (RecordGone.RISCV64.buffers b) v n) : canRead (buffers a) v n := by
  rw [ctx.storage] at ok
  have loan := retireLoan e.geometry
  refine ⟨ok.1,ok.2.1,?_⟩
  rcases ok.2.2 with state|arg|st
  · exact .inl state
  · exact .inr (.inr (e.geometry.stack_read (loan.insideArg arg)))
  · exact .inr (.inr (e.geometry.stack_read (loan.insideStack st)))

theorem RetireContext.write {b : RecordGone.RISCV64.Invocation} (ctx : RetireContext a d s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : RecordGone.RISCV64.canWrite (RecordGone.RISCV64.buffers b) v n) : canWrite (buffers a) v n := by
  rw [ctx.storage] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.imp_right (fun st => (retireLoan e.geometry).insideWrite st)⟩

theorem RetireStart.loaded (h : RetireStart a s i item) (e : Loaded l a)
    (code : RetireImage a d)
    {b : RecordGone.RISCV64.Invocation} (ctx : RetireContext a d s b) :
    RecordGone.RISCV64.Loaded (d.load .retire) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := retireLoan g
  have geo := bound.retire_geometry g e.stackAligned code.installed
  have incoming := bound.retire_incoming g (h.wrapper e)
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial]
    change s.regs.get? .x1 = some (continuation (d.load .retire))
    rw [continuation_eq bound];exact h.link
  · rw [ctx.initial];exact h.registers
  · rw [ctx.storage,ctx.physical,ctx.initial];exact incoming
  · rw [ctx.storage];exact geo
  · rw [ctx.storage];exact g.child_align e.stackAligned
  · rw [destination bound];exact handler_aligned e _
  · change Sail.BitVec.access (continuation (d.load .retire)) 0 = 0#1
    rw [continuation_eq bound]
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · rw [ctx.initial,ctx.physical];exact h.retireImage code
  · rw [ctx.storage,ctx.footprint,ctx.physical];exact code.protectedCode
  · exact fun u f => e.live _ (ctx.extend h f)
  · exact fun u f => e.translation _ (ctx.extend h f)
  · intro u f
    unfold RecordGone.RISCV64.mapping
    rw [ctx.physical]
    exact code.fetch u (ctx.extend h f)
  · rw [ctx.physical]
    exact fun v q n ok => e.writeInjective v q n (ctx.write e ok)
  · rw [ctx.physical]
    exact fun v n ok => e.writeLinear v n (ctx.write e ok)
  · rw [ctx.physical,ctx.footprint]
    exact fun v n ok => e.writesApart v n (ctx.write e ok)
  · intro u f v n ok
    unfold RecordGone.RISCV64.mapping
    rw [ctx.physical]
    exact e.loads u (ctx.extend h f) v n (ctx.read e ok)
  · rw [ctx.physical]
    exact fun u f v n ok => e.stores u (ctx.extend h f) v n (ctx.write e ok)

end Quic.DetectLoss.Machine.RISCV64
