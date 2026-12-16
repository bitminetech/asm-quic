import Expected.QuicRefAckedRISCV64StreamEnv
import Proofs.QuicRefAckedRISCV64Pass
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}
variable {links : StreamAcked.Registered.Children (d.load .stream)}

theorem StreamStart.linked (h : StreamStart a s) (e : Loaded l a) :
    StreamAcked.Registered.callerBinding (d.load .stream) (streamBuffers d (buffers a)) (mappedRead a.physical s) := by
  apply (bound_calls e d).stream_linked e.geometry
  let p := buffers a
  have orig : readsImage (mappedRead a.physical a.initial) p.entry (image .linuxRV) := by
    rw [show p.entry = l.actualEntry from buffer_entry e];exact e.wrapperCode
  intro i hi
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code .linuxRV).size := hi
  have area : (p.code .linuxRV).Contains v :=
    offset_in e.geometry.codeValid
      (show inside (p.code .linuxRV) p.entry (image .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have fixed := h.fixed.2 _ (e.codeProtected _ area)
  change mappedRead a.physical s v = _
  rw [← orig i hi]
  change _ = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]

theorem StreamEnv.place (env : StreamEnv a d links) (hs : stableStack a s)
    {c : StreamAcked.Registered.Buffers} {off x : Nat}
    (args : c = streamBuffers d (buffers a)) (eq : off = x)
    (fit : x+352 ≤ (buffers a).extent) (al : x % 8 = 0) :
    ∃ eng : StreamAcked.Registered.Engines links c,
      Nonempty (StreamAcked.Registered.Recovery links c off) ∧ StreamImages a s c off eng := by
  subst c off
  exact env.installed s hs x fit al

private theorem request_slot (m : Bytes) (ref i : Nat) :
    (streamRequest m ref i).stream = i := rfl

theorem packet_room {a : Invocation} (live : answer a ≠ 0) :
    (packet a).stream + 352 ≤ (buffers a).extent ∧ (packet a).stream % 8 = 0 := by
  unfold packet
  rw [request_slot]
  obtain ⟨fit,_,align⟩ := a.input.live live
  exact ⟨fit,align⟩

theorem StreamStart.images (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0) :
    let c := streamArgs a d s
    let off := (StreamAcked.Registered.request (bytes a s) c).stream
    ∃ eng : StreamAcked.Registered.Engines links c,
      Nonempty (StreamAcked.Registered.Recovery links c off) ∧ StreamImages a s c off eng := by
  have stable : stableStack a s := ⟨h.fixed,h.stack⟩
  have eq := congrArg StreamAcked.Request.stream (h.transfer e d kind live).request
  exact env.place (x := (packet a).stream) stable (h.args e d) eq
    (packet_room live).1 (packet_room live).2

theorem StreamStart.registers (h : StreamStart a s) (e : Loaded l a) :
    ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
    (s.regs.get? r).isSome := by
  intro r member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have val : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
    rw [val];rfl
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · have val : s.regs.get? .x10 = some (buffers a).state := h.state
    rw [val];rfl
  · have val : s.regs.get? .x11 = some ((buffers a).arg .linuxRV) := h.request
    rw [val];rfl
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · exact h.scratch _ (by simp)
  · rw [← h.fixed.1 _ (by unfold volatileReg;decide)]
    exact e.registers _ (by simp)
  · rw [← h.fixed.1 _ (by unfold volatileReg;decide)]
    exact e.registers _ (by simp)
  · rw [← h.fixed.1 _ (by unfold volatileReg;decide)]
    exact e.registers _ (by simp)

theorem StreamStart.more (h : StreamStart a s)
    {i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)}
    (fr : StreamAcked.RISCV64.CallFrame (streamInvoke a d s i) t) : CallFrame a t :=
  ⟨fun r out => (h.fixed.1 r out).trans (fr.1 r out),
    (fun j hit => (h.fixed.2 j hit).trans (fr.2 j hit)),h.fixed.retains.trans fr.retains⟩

theorem StreamStart.wide (h : StreamStart a s)
    {i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)}
    (fr : StreamAcked.RISCV64.lossFrame (streamInvoke a d s i) t) : wideFrame a t := by
  refine ⟨fun r out keep => (h.fixed.1 r ?_).trans (fr.1 r out keep),
    (fun j hit => (h.fixed.2 j hit).trans (fr.2 j hit)),h.fixed.retains.trans fr.retains⟩
  intro member
  simp only [volatileReg,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact out (by unfold StreamLoss.RVBody.scratch;decide) | exact keep (by unfold StreamLoss.RVBody.saved;decide)

theorem StreamStart.read (h : StreamStart a s) (e : Loaded l a) {v : Address} {n : Nat}
    (ok : StreamAcked.RISCV64.canRead (streamArgs a d s) v n) : canRead (buffers a) v n := by
  rw [h.args e d] at ok
  refine ⟨?_,ok.2.1,?_⟩
  · rcases ok.1 with rfl|rfl|rfl <;> decide
  · rcases ok.2.2 with data|arg|st
    · exact .inl data
    · exact .inr (.inr (e.geometry.stack_read (e.geometry.arg_read arg)))
    · exact .inr (.inr (e.geometry.stack_read (e.geometry.child_read st)))

theorem StreamStart.write (h : StreamStart a s) (e : Loaded l a) {v : Address} {n : Nat}
    (ok : StreamAcked.RISCV64.canWrite (streamArgs a d s) v n) : canWrite (buffers a) v n := by
  rw [h.args e d] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.imp_right (fun st => e.geometry.child_write st)⟩

end Quic.RefAcked.RISCV64
