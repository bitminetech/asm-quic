import Proofs.QuicRefLostTransfer
import Proofs.QuicRefLostX86StreamStart
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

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

theorem StreamStart.transfer (h : StreamStart a s) (e : Loaded l a)
    (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    Transfer os.profile a.input (packet a) (bytes s.mem) (answer a) := by
  refine ⟨live,rfl,?_,?_,rfl,?_⟩
  · exact keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)
  · change StreamLost.requestAt (bytes s.mem) ((buffers a).arg os.profile).toNat = packet a
    have w := get_word e.geometry s.mem
    unfold StreamLost.requestAt
    have zero := w 0 (by decide)
    rw [Nat.add_zero] at zero
    rw [zero,w 8 (by decide),w 16 (by decide),
      h.packed.start,h.packed.stop,h.packed.fin]
  · change action (arena a a.initial) (req a) = _
    rw [action_for kind,perform,if_neg (show RefAcked.lookup (arena a a.initial) (req a).ref.toNat ≠ 0 from live)]
    rfl

end Quic.RefLost.X86_64
