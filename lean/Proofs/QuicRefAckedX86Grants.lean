import Expected.QuicRefAckedX86StreamEnv
import Proofs.QuicRefAckedX86Pass
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}
variable {links : StreamAcked.Registered.Children (d.load .stream)}

theorem StreamStart.linked (h : StreamStart a s) (e : Loaded l a) :
    StreamAcked.Registered.callerBinding (d.load .stream) (streamBuffers d (buffers a)) s.mem.read := by
  apply (bound_calls e d).stream_linked e.geometry
  let p := buffers a
  apply h.writes.image
  · have same : image os.profile = x86Image := by cases os <;> rfl
    rw [same]
    simpa only [buffers,e.caller] using e.wrapperImage
  intro i hi
  exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)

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

theorem packet_room {a : Invocation os} (live : answer a ≠ 0) :
    (packet a).stream + 352 ≤ (buffers a).extent ∧ (packet a).stream % 8 = 0 := by
  unfold packet
  rw [request_slot]
  obtain ⟨fit,_,align⟩ := a.input.live live
  exact ⟨fit,align⟩

theorem StreamStart.images (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0) :
    let c := streamArgs a d s
    let off := (StreamAcked.Registered.request (bytes s.mem) c).stream
    ∃ eng : StreamAcked.Registered.Engines links c,
      Nonempty (StreamAcked.Registered.Recovery links c off) ∧ StreamImages a s c off eng := by
  have stable : stableStack a s := h.stack
  have eq := congrArg StreamAcked.Request.stream (h.transfer e d kind live).request
  exact env.place (x := (packet a).stream) stable (h.args e d) eq
    (packet_room live).1 (packet_room live).2

end Quic.RefAcked.X86_64
