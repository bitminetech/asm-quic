import Proofs.QuicOnEEARM64BlockSites

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)

structure BlockAt (a : Invocation os) (s : Arm64.State) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) (a.b.start+2) xs
  conn : reg s 19 = a.b.connection
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  flags : reg s 23 = 0
  next : reg s 0 = (a.b.start+2)

def blockLog (p : Profile) (b : Buffers) (α : Type) :=
  (enterLog p b).map Observation.step ++ fieldLog .block p b b.start α

theorem blockHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (n,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (blockLog os.profile a.b rest.Log) a.initial t ∧ BlockAt a t xs 116 ∧
      reg t 1 = (BitVec.ofNat 64 n) := by
  have size := word_size field
  rw [incoming_size] at size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read field
  obtain ⟨s,init,h⟩ := enter e (decodedChildren a rest)
  rw [if_neg (Nat.not_lt.mpr size)] at h
  have input := whole e.geometry (bytes a.initial.mem)
  rw [wire] at input
  have live := input.preserved e.geometry (t := bytes s.mem) (fun v ok _ => h.slots.outside v ok)
  obtain ⟨t,run,r⟩ := readField .block e z rest h.exit.frame h.exit.live h.exit.sp
    h.exit.pc h.start live read
  have change := r.reply.changed
  refine ⟨_,init.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
    ?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.slots.outside v ok)
  · exact (r.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (r.kept 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.flags

end Quic.OnEE.ARM64
