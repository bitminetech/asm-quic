import Expected.QuicRefAckedX86Child
import Proofs.QuicRefAckedTransfer
import Proofs.QuicRefAckedX86StreamStart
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}

theorem StreamStart.args (h : StreamStart a s) (e : Loaded l a) (d : Children l) :
    streamArgs a d s = streamBuffers d (buffers a) := by
  have b := bound_calls e d
  unfold streamArgs streamBuffers
  rw [continuation_eq b]
  rw [h.state,h.request,h.link,h.sp]
  cases os <;> rfl

theorem get_word (g : Geometry os.profile p) (m : Mem) (i : Nat) (fit : i+8 ≤ 32) :
    RangesAdd.readWord (bytes m) ((p.arg os.profile).toNat+i) = getLocal p m i := by
  have nat := offset_nat g.arg_valid fit (by decide : 0 < 8)
  change (p.arg os.profile + BitVec.ofNat 64 i).toNat = (p.arg os.profile).toNat+i at nat
  have addr : localWord p i = p.arg os.profile + BitVec.ofNat 64 i := by
    rw [local_arg,localWord,localWord,slot,slot,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
  rw [getLocal,addr]
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,← Quic.HeapFree.X86_64.le64 _ _ (by
    rw [nat]
    have v : (p.arg os.profile).toNat+32 ≤ 2^64 := g.arg_valid
    omega),nat]

theorem StreamStart.transfer (h : StreamStart a s) (e : Loaded l a) (d : Children l)
    (kind : tag a = 2) (live : answer a ≠ 0) :
    Transfer a.input (packet a) (bytes s.mem) (streamArgs a d s) := by
  rw [h.args e d]
  refine ⟨rfl,?_,?_,?_⟩
  · exact keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)
  · let p := buffers a
    let m := bytes s.mem
    change StreamAcked.requestAt m (p.arg os.profile).toNat = packet a
    have w := get_word e.geometry s.mem
    unfold StreamAcked.requestAt m p
    rw [show ((buffers a).arg os.profile).toNat = ((buffers a).arg os.profile).toNat+0 from rfl,
      w 0 (by decide),w 8 (by decide),w 16 (by decide),w 24 (by decide),
      h.packed.stream,h.packed.start,h.packed.length,h.packed.fin]
    rfl
  · change action (arena a a.initial) (input a).toNat = _
    change lookup (arena a a.initial) (input a).toNat ≠ 0 at live
    unfold tag at kind
    simp only [action,kind,if_neg live]
    rfl

end Quic.RefAcked.X86_64
